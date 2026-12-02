"""Best-case GPU time per number for every join shape in frontier_62.txt, against the client's
measured production rate on an RX 9070 XT (2.2e15 numbers/s at base 62, December 1-2, 2026).

Costs per item are assumptions, stated in REPORT.md section 4: a pair test is bounded by
shared-memory bandwidth, the other items by 32-bit ALU throughput. Word-fill losses for shapes with
few tops per (key, class), table builds, cross digits and full checks are left out, so the
speedups printed are upper bounds.
"""
rows = []
for line in open("frontier_62.txt"):
    p = line.split()
    if len(p) == 10 and p[0].isdigit():
        rows.append(tuple(map(float, p)))
client = 1 / 2.2e15  # seconds per number
scen = {
    "optimistic: 2.4e13 B/s LDS, 1 B/pair; 2.4e13 ops/s; top 100, bottom 20, survivor 50 ops":
        (1 / 2.4e13, 100 / 2.4e13, 20 / 2.4e13, 50 / 2.4e13),
    "realistic: 1.2e13 B/s LDS, 1.375 B/pair; 1.2e13 ops/s; top 300, bottom 30, survivor 100 ops":
        (1.375 / 1.2e13, 300 / 1.2e13, 30 / 1.2e13, 100 / 1.2e13),
}
for name, (cp, ct, cb, cs) in scen.items():
    out = []
    for t, k, rt, rtp, rb, topc, bots, pairs, dis, surv in rows:
        cost = pairs * cp + topc * ct + bots * cb + surv * cs
        out.append((cost, int(t), int(k), pairs * cp, topc * ct, bots * cb, surv * cs))
    out.sort()
    print(name)
    for c, t, k, a, b_, d, e in out[:6]:
        print(f"  ({t},{k}) {c:.2e} s/number: pairs {a:.1e} tops {b_:.1e} bottoms {d:.1e} survivors {e:.1e}"
              f" -> {client / c:.0f}x the client")
