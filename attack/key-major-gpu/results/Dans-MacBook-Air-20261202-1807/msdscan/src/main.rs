// Scan every field of size F at base b with the client's own field-level MSD rejection,
// and for a deterministic sample of live fields, the fraction of numbers its recursive
// MSD filter leaves (get_valid_ranges). Prints per-field status to a CSV for plotting.
use nice_common::FieldSize;
use nice_common::msd_prefix_filter::{has_duplicate_msd_prefix, get_valid_ranges};
use std::io::Write;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let b: u32 = a[1].parse().unwrap();
    let f: u128 = a[2].parse().unwrap();
    let every: usize = a[3].parse().unwrap(); // sample every Nth live field for get_valid_ranges
    let out = &a[4];
    let pick: Vec<u128> = a.get(5).map(|x| x.split(',').map(|y| y.parse().unwrap()).collect()).unwrap_or_default();
    let r = nice_common::base_range::get_base_range_u128(b).unwrap().unwrap();
    let (s0, size) = (r.start(), r.size());
    let n = size.div_ceil(f);
    let mut w = std::io::BufWriter::new(std::fs::File::create(out).unwrap());
    writeln!(w, "idx,live,valid_frac").unwrap();
    let (mut live, mut live_seen, mut sampled, mut vsum) = (0u64, 0usize, 0u64, 0f64);
    let t = std::time::Instant::now();
    for i in 0..n {
        let s = s0 + i * f;
        let e = (s + f).min(s0 + size);
        let fs = FieldSize::new(s, e);
        let rej = has_duplicate_msd_prefix(fs, b);
        let mut vf = String::new();
        if !rej {
            live += 1;
            if live_seen % every == 0 || pick.contains(&i) {
                let v: u128 = get_valid_ranges(fs, b).iter().map(|x| x.size()).sum();
                let fr = v as f64 / (e - s) as f64;
                vsum += fr; sampled += 1;
                vf = format!("{fr:.6e}");
            }
            live_seen += 1;
        }
        writeln!(w, "{i},{},{vf}", u8::from(!rej)).unwrap();
    }
    println!("base {b} field {f}: {n} fields, {live} live ({:.4}%), {:.1}s", 100.0 * live as f64 / n as f64, t.elapsed().as_secs_f64());
    println!("sampled {sampled} live fields: mean valid fraction after recursive MSD {:.4e}", vsum / sampled as f64);
}
