use halo2_proofs::arithmetic::{best_multiexp, CurveAffine, CurveExt};
use halo2_proofs::halo2curves::bn256::{G1Affine, Fr};
use halo2_proofs::halo2curves::group::Curve;
use criterion::{criterion_group, criterion_main, Criterion, BenchmarkId};
use rand::{rngs::OsRng, RngCore};

fn random_scalars(n: usize) -> Vec<Fr> {
    let mut rng = OsRng;
    (0..n).map(|_| Fr::from(rng.next_u64())).collect()
}

fn random_generators(n: usize) -> Vec<G1Affine> {
    use sha3::{digest::{ExtendableOutput, Update, XofReader}, Shake256};
    let mut reader = Shake256::default()
        .chain(b"msm-bench")
        .finalize_xof();
    let mut buf = [0u8; 64];
    (0..n).map(|_| {
        reader.read(&mut buf);
        <G1Affine as CurveAffine>::CurveExt::hash_to_curve("msm-bench")(&buf).to_affine()
    }).collect()
}

fn bench_msm(c: &mut Criterion) {
    let mut group = c.benchmark_group("best_multiexp");
    // Match your actual sizes.
    for &log_n in &[17usize, 20, 21, 22] {
        let n = 1 << log_n;
        let scalars = random_scalars(n);
        let gens = random_generators(n);
        
        group.bench_with_input(
            BenchmarkId::from_parameter(format!("2^{}", log_n)),
            &n,
            |b, _| b.iter(|| best_multiexp(&scalars, &gens)),
        );
    }
    group.finish();
}

criterion_group!(benches, bench_msm);
criterion_main!(benches);