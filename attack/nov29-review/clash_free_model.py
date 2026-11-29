"""How much can a clash-free join save over the overlap join?

Extends attack/p1-algorithm/cost_model.py (same conditional random-digit
model, same list and survivor formulas) with two join variants:

  ideal      every key-equal pair whose certified digits clash costs nothing;
             cost = |T| + |B| + survivors. This is the most any method of
             listing only clash-free pairs could achieve.
  bitmap W   per bucket (overlap digits + digit-sum class), clash-free pairs
             are found with inverted bitmaps over one side: for each entry of
             the other side, OR together one W-bit-wide bitmap per certified
             digit. Cost per bucket = min over the two orientations of
             n_side * digits * ceil(n_other / W) + bitmap build, or the naive
             n_T * n_B AND checks if that is cheaper.

Each variant is re-optimised over (t, k). Values are log10 of checks per
expected nice number, as in p1-algorithm. Prints one row per base.

Run from the repository root:
  python3 attack/nov29-review/clash_free_model.py [bases...]
"""
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "attack/p1-algorithm"))
sys.path.insert(0, str(ROOT / "critique/scripts"))
sys.path.insert(0, str(ROOT / "scripts"))
import cost_model as cm  # noqa: E402
from reachability import row_for, filtered_counts, log_expected  # noqa: E402
from verify import candidate_intervals  # noqa: E402

LN10 = math.log(10)


def setup(b):
    row = row_for(b)
    iv, = candidate_intervals(b)
    lo, hi = iv["lo"], iv["hi"]
    z, nz = filtered_counts(b, lo, hi)
    return {"L": row["root_digits"], "lN": math.log(hi - lo + 1), "lF": math.log(z + nz),
            "lE": log_expected(b, z, nz), "classes": row["digit_sum_classes"]}


def best_over_tk(b, s, join_cost):
    L = s["L"]
    best = None
    for t in range(2, L + 1):
        gT = 2 * (t - 1)
        lT = s["lN"] - (L - t) * math.log(b) + cm.lp(b, gT)
        for k in range(1, L + 1):
            if t + k <= L:
                continue
            gB = 2 * k
            lB = k * math.log(b) + cm.lp(b, gB)
            lS = s["lF"] + cm.lp(b, gT + gB, 2)
            lM = s["lF"] + cm.lp(b, gB, 2) + cm.lp(b, gT)
            lJ = join_cost(b, s, t, k, gT, gB, lT, lB, lM)
            c = cm.lse(lT, lB, lS) if lJ is None else cm.lse(lT, lB, lJ, lS)
            if best is None or c < best[0]:
                best = (c, t, k)
    return (best[0] - s["lE"]) / LN10, best[1], best[2]


def naive(b, s, t, k, gT, gB, lT, lB, lM):
    return lM


def ideal(b, s, t, k, gT, gB, lT, lB, lM):
    return None


def bitmap(W):
    def cost(b, s, t, k, gT, gB, lT, lB, lM):
        lK = (t + k - s["L"]) * math.log(b) + math.log(b - 1)  # keys: overlap digits x class residue
        nT = math.exp(lT - lK)
        nB = math.exp(lB + math.log(s["classes"]) - lK)
        per = min(nT * nB,
                  nT * gT * max(1, math.ceil(nB / W)) + nB * gB / W,
                  nB * gB * max(1, math.ceil(nT / W)) + nT * gT / W)
        return math.log(max(per, 1e-300)) + lK
    return cost


def main():
    bases = [int(x) for x in sys.argv[1:]] or [37, 40, 50, 57, 62, 64, 70, 80, 90, 100, 110, 118, 122]
    print("log10 checks per expected nice number; (t,k) is each variant's optimum")
    print(f"{'b':>4} {'L':>3} | {'edge':>6} | {'overlap':>14} | {'bitmap W=64':>14} | {'bitmap W=512':>14} | "
          f"{'ideal clash-free':>16} | {'80% ceiling':>11}")
    for b in bases:
        s = setup(b)
        r = cm.analyse(b)
        cols = []
        for f in (naive, bitmap(64), bitmap(512), ideal):
            v, t, k = best_over_tk(b, s, f)
            cols.append(f"{v:6.2f} ({t:>2},{k:>2})")
        print(f"{b:>4} {s['L']:>3} | {r['edge']['log10_per_solution']:6.2f} | {cols[0]:>14} | {cols[1]:>14} | "
              f"{cols[2]:>14} | {cols[3]:>16} | {r['ceiling_80pct']['log10_per_solution']:11.2f}")


if __name__ == "__main__":
    main()
