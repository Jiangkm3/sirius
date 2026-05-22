//! Pre-compiled bytecode for fast gate expression evaluation.
//!
//! `evaluate_expression_at_point` walks the Expression tree recursively
//! via Box<Expression> dispatch — fine for one-off calls but a hot-path
//! bottleneck when called millions of times inside sumcheck.
//!
//! `CompiledGate` flattens the expression into a stack-machine bytecode
//! and evaluates by walking a contiguous slice of operations. No
//! recursion, no heap, friendlier to the branch predictor.

use crate::polynomial::expression::Expression;
use crate::ff::PrimeField;

/// A single operation in the compiled gate bytecode.
///
/// Stored in a contiguous Vec for cache locality.
#[derive(Clone, Debug)]
enum Op<F> {
    /// Push a constant onto the stack.
    PushConst(F),
    /// Push a witness column value: witness_at_point[idx].
    PushAdvice(usize),
    /// Push a selector value: selectors_at_point[idx].
    PushSelector(usize),
    /// Push a fixed column value: fixed_at_point[idx].
    PushFixed(usize),
    /// Push a challenge value: challenges[idx] (or u if idx == num_sps_challenges).
    PushChallenge(usize),
    /// Negate the top of the stack.
    Neg,
    /// Pop two values, push their sum.
    Add,
    /// Pop two values, push their product.
    Mul,
    /// Pop one value, push it scaled by a constant.
    Scale(F),
}

/// A pre-compiled gate expression that evaluates much faster than walking
/// `Expression` directly.
///
/// Hold this once per proof setup. Each call to `evaluate` is a tight loop
/// over `ops` with a small stack.
pub struct CompiledGate<F: PrimeField> {
    ops: Vec<Op<F>>,
    /// Stack depth needed (computed during compilation).
    stack_depth: usize,
    /// Reference info for sanity checks at evaluation.
    num_selectors: usize,
    num_fixed: usize,
    num_advice: usize,
}

impl<F: PrimeField> CompiledGate<F> {
    /// Compile an expression into bytecode.
    ///
    /// The expression's Query indices follow your codebase's convention:
    ///   - [0, num_selectors): selectors
    ///   - [num_selectors, +num_fixed): fixed
    ///   - [+num_advice): advice
    ///
    /// Rotations must all be 0 (multilinear has no shift).
    pub fn compile(
        expr: &Expression<F>,
        num_selectors: usize,
        num_fixed: usize,
        num_advice: usize,
    ) -> Self {
        let mut ops = Vec::with_capacity(32);
        let mut max_depth = 0;
        let mut cur_depth: i32 = 0;

        Self::emit(
            expr,
            &mut ops,
            &mut cur_depth,
            &mut max_depth,
            num_selectors,
            num_fixed,
            num_advice,
        );

        debug_assert_eq!(cur_depth, 1, "expression compilation left stack imbalanced");

        CompiledGate {
            ops,
            stack_depth: max_depth as usize,
            num_selectors,
            num_fixed,
            num_advice,
        }
    }

    /// Recursive compilation helper. Tracks stack depth for preallocation.
    fn emit(
        expr: &Expression<F>,
        ops: &mut Vec<Op<F>>,
        cur_depth: &mut i32,
        max_depth: &mut i32,
        num_selectors: usize,
        num_fixed: usize,
        num_advice: usize,
    ) {
        let push = |op: Op<F>, ops: &mut Vec<Op<F>>, cur: &mut i32, max: &mut i32| {
            ops.push(op);
            *cur += 1;
            if *cur > *max {
                *max = *cur;
            }
        };

        match expr {
            Expression::Constant(c) => {
                push(Op::PushConst(*c), ops, cur_depth, max_depth);
            }
            Expression::Polynomial(query) => {
                assert_eq!(query.rotation.0, 0, "non-zero rotation not supported");
                let idx = query.index;
                let op = if idx < num_selectors {
                    Op::PushSelector(idx)
                } else if idx < num_selectors + num_fixed {
                    Op::PushFixed(idx - num_selectors)
                } else if idx < num_selectors + num_fixed + num_advice {
                    Op::PushAdvice(idx - num_selectors - num_fixed)
                } else {
                    panic!("query index {} out of range (lookups not supported)", idx);
                };
                push(op, ops, cur_depth, max_depth);
            }
            Expression::Challenge(idx) => {
                push(Op::PushChallenge(*idx), ops, cur_depth, max_depth);
            }
            Expression::Negated(a) => {
                Self::emit(a, ops, cur_depth, max_depth, num_selectors, num_fixed, num_advice);
                ops.push(Op::Neg);
                // depth unchanged: pop 1, push 1.
            }
            Expression::Sum(a, b) => {
                Self::emit(a, ops, cur_depth, max_depth, num_selectors, num_fixed, num_advice);
                Self::emit(b, ops, cur_depth, max_depth, num_selectors, num_fixed, num_advice);
                ops.push(Op::Add);
                *cur_depth -= 1; // pop 2, push 1.
            }
            Expression::Product(a, b) => {
                Self::emit(a, ops, cur_depth, max_depth, num_selectors, num_fixed, num_advice);
                Self::emit(b, ops, cur_depth, max_depth, num_selectors, num_fixed, num_advice);
                ops.push(Op::Mul);
                *cur_depth -= 1;
            }
            Expression::Scaled(a, s) => {
                Self::emit(a, ops, cur_depth, max_depth, num_selectors, num_fixed, num_advice);
                ops.push(Op::Scale(*s));
                // depth unchanged.
            }
        }
    }

    /// Evaluate the gate at a point.
    ///
    /// `challenges`: SPS challenges. `u`: the homogenizing scalar; treated as
    /// challenge index == challenges.len() to match the `homogeneous()` convention.
    ///
    /// Returns the gate value (not yet subtracting E — caller does that).
    #[inline]
    pub fn evaluate(
        &self,
        witness: &[F],
        selectors: &[F],
        fixed: &[F],
        challenges: &[F],
        u: F,
    ) -> F {
        // Stack as a stack-allocated buffer if depth is small, else heap.
        // For typical gate degrees (3-7), stack depth is ~8-15. Use a small
        // fixed buffer.
        let mut stack: [F; 32] = [F::ZERO; 32];
        let mut sp: usize = 0;

        debug_assert!(self.stack_depth <= 32, "stack depth exceeds buffer (compile a larger one)");

        for op in &self.ops {
            match op {
                Op::PushConst(c) => {
                    stack[sp] = *c;
                    sp += 1;
                }
                Op::PushAdvice(idx) => {
                    stack[sp] = witness[*idx];
                    sp += 1;
                }
                Op::PushSelector(idx) => {
                    stack[sp] = selectors[*idx];
                    sp += 1;
                }
                Op::PushFixed(idx) => {
                    stack[sp] = fixed[*idx];
                    sp += 1;
                }
                Op::PushChallenge(idx) => {
                    stack[sp] = if *idx < challenges.len() {
                        challenges[*idx]
                    } else if *idx == challenges.len() {
                        u
                    } else {
                        panic!("challenge index out of range");
                    };
                    sp += 1;
                }
                Op::Neg => {
                    stack[sp - 1] = -stack[sp - 1];
                }
                Op::Add => {
                    let v = stack[sp - 1];
                    stack[sp - 2] = stack[sp - 2] + v;
                    sp -= 1;
                }
                Op::Mul => {
                    let v = stack[sp - 1];
                    stack[sp - 2] = stack[sp - 2] * v;
                    sp -= 1;
                }
                Op::Scale(s) => {
                    stack[sp - 1] = stack[sp - 1] * *s;
                }
            }
        }

        debug_assert_eq!(sp, 1, "stack imbalance after gate evaluation");
        stack[0]
    }
}