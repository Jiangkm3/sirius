//! Succinct decider for the secondary circuit.
//!
//! Phase 1: gate identity via sumcheck + IPA.
//! Phase 2: permutation via sumcheck + IPA (with cross-opening).
//!
//! Combined, these prove the full satisfiability of a relaxed Plonk trace
//! on the secondary, without revealing the witness.

pub mod batched_gate;
pub mod batched_permutation;
pub mod eval_expr;
pub mod gate;
pub mod msm_accumulator;
pub mod permutation;

pub use gate::{
    build_gate_identity_params, prove_secondary_gate_identity,
    verify_secondary_gate_identity, GateIdentityParams, GateInputs, SecondaryGateProof,
};

pub use permutation::{
    prove_secondary_permutation,
    verify_secondary_permutation, PermutationParams, SecondaryPermutationProof,
};