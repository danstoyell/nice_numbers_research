"""Check: periodic b-adic digits of a non-integer x/Q lie in {floor(k*b/Q)}.

This is the set the real (top-down) expansion of a fraction with denominator
Q uses, so a rational root's square windows draw from at most Q = q^2
distinct values whichever end they come from (REPORT.md section 2b).

For every 10 <= b < 300 and every 2 <= Q <= b coprime to b, six random
numerators not divisible by Q are expanded b-adically for 3Q+40 digits; the
first 20 digits (the pre-period) are skipped. Prints the number of pairs
tested and any counterexample.

Run:  python3 attack/nov29-review/window_digits_check.py
"""
import random
from math import gcd

random.seed(1)
tested = 0
for b in range(10, 300):
    for Q in range(2, b + 1):
        if gcd(Q, b) != 1:
            continue
        allowed = {(k * b) // Q for k in range(Q)}
        inv = pow(Q, -1, b)
        seen = set()
        for _ in range(6):
            x = random.randrange(-5 * Q, 5 * Q)
            if x % Q == 0:
                x += 1
            y = x
            for i in range(3 * Q + 40):
                d = (y * inv) % b
                if i >= 20:
                    seen.add(d)
                y = (y - d * Q) // b
        tested += 1
        if not seen <= allowed:
            raise SystemExit(f"counterexample b={b} Q={Q}: {sorted(seen - allowed)[:5]}")
print(f"pairs (b, Q) tested: {tested}; counterexamples: 0")
