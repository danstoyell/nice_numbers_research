//! Local benchmark harness for the public client's CPU join (wasabipesto/nice at 4c4432f,
//! v3.4.9-dev). Not part of the client. To run it, copy this file to
//! `common/examples/basebench.rs` in a checkout of that commit and run
//!   cargo run --release --example basebench -- <base> <field_size> <fields> <partitions_per_slice> <seed>
//! The runs in REPORT.md used
//!   basebench 62 100000000000000000 16 4 11
//!   basebench 60 10000000000000000 16 4 12
//!   basebench 58 1000000000000000 16 4 13
//! It times 3 slices of each random field (all if a field has 3 or fewer), 4 sampled
//! partitions per slice in the client's own sample order, scales to the field, and reports
//! the base average as total numbers / total estimated time, on one thread.
//!
use nice_common::base_range::get_base_range_u128;
use nice_common::cpu_join::{slices_for, CpuJoin, Scratch};
use nice_common::FieldSize;
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let base: u32 = a[1].parse().unwrap();
    let fsz: u128 = a[2].parse().unwrap();
    let nf: usize = a[3].parse().unwrap();
    let ppart: usize = a[4].parse().unwrap();
    let mut seed: u64 = a[5].parse().unwrap();
    let r = get_base_range_u128(base).unwrap().unwrap();
    let nfields = (r.size() + fsz - 1) / fsz;
    let mut rnd = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut x = seed;
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51afd7ed558ccd);
        x ^ (x >> 33)
    };
    let (mut tot_n, mut tot_t) = (0f64, 0f64);
    for i in 0..nf {
        let idx = (rnd() as u128) % nfields;
        let s = r.start() + idx * fsz;
        let e = (s + fsz).min(r.start() + r.size());
        let field = FieldSize::new(s, e);
        let Some((jp, slices)) = slices_for(base, &field) else {
            println!("field {idx}: stride path, skipped");
            continue;
        };
        // time a sample of slices (all if few), scale to the field
        let nsl = slices.len();
        let take: Vec<usize> = if nsl <= 3 { (0..nsl).collect() } else { vec![0, nsl / 2, nsl - 1] };
        let mut est = 0f64;
        let mut parts_total = 0u64;
        for &si in &take {
            let t0 = Instant::now();
            let join = CpuJoin::new(base, &slices[si], jp).unwrap();
            let setup = t0.elapsed().as_secs_f64();
            let parts = join.partitions() as usize;
            parts_total += parts as u64;
            let order = nice_common::bench_defs::sample_order(parts as u32);
            let m = ppart.min(order.len());
            let mut sc = Scratch::default();
            let t1 = Instant::now();
            for &v in &order[..m] {
                let _ = join.run_partition(v, &mut sc);
            }
            let run = t1.elapsed().as_secs_f64() / m as f64 * parts as f64;
            est += setup + run;
        }
        let field_t = est * nsl as f64 / take.len() as f64;
        let n = (e - s) as f64;
        tot_n += n;
        tot_t += field_t;
        println!(
            "field {idx}: slices {nsl} parts/slice {} est {:.2}s -> {:.3e} n/s",
            parts_total / take.len() as u64,
            field_t,
            n / field_t
        );
    }
    println!("BASE {base} average over {nf} fields: {:.4e} n/s (1 thread)", tot_n / tot_t);
}
