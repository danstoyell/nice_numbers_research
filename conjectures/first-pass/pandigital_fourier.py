"""Fourier coefficients of strictly pandigital splits, exhaustive at b = 10.

For s + c = b, the set P holds every pair (X, Y) with X of exactly s digits,
Y of exactly c digits (leading digits nonzero) and the b digits together a
permutation of 0..b-1 -- the possible (n^2, n^3) words. Conjecture C2 says
F(t1, t2) = mean over P of e(t1*X + t2*Y) is exponentially small except near
the digit-sum characters t1 = t2 = j/(b-1), widened by a few active top
(archimedean) or bottom (b-adic) positions. This script prints |F| at random
points, on the characters, near them, and at b-adic frequencies.

Run:  python3 conjectures/first-pass/pandigital_fourier.py   (about a minute)
"""
import itertools
import math
import random

import numpy as np

b, s, c = 10, 4, 6
X, Y = [], []
for p in itertools.permutations(range(b)):
    if p[0] == 0 or p[s] == 0:
        continue
    x = 0
    for d in p[:s]:
        x = x * b + d
    y = 0
    for d in p[s:]:
        y = y * b + d
    X.append(x)
    Y.append(y)
X = np.array(X, dtype=np.float64)
Y = np.array(Y, dtype=np.float64)
N = len(X)


def F(t1, t2):
    return abs(np.exp(2j * np.pi * np.mod(t1 * X + t2 * Y, 1.0)).mean())


random.seed(3)
print(f"b={b}, s={s}, c={c}: {N} splits, 1/sqrt(N) = {1 / math.sqrt(N):.5f}")
print(f"max |F| over 300 random theta:        {max(F(random.random(), random.random()) for _ in range(300)):.4f}")
print("digit-sum characters (j/9, j/9):      ", " ".join(f"{F(j / 9, j / 9):.4f}" for j in range(1, 5)))
print("mismatched (1/9, j/9), j = 2..4:       ", " ".join(f"{F(1 / 9, j / 9):.4f}" for j in range(2, 5)))
print("archimedean offset (1/9 + u/b^s, 1/9 + u/b^c):")
for u in (0.01, 0.1, 0.5, 1, 3):
    print(f"   u = {u:<5}  |F| = {F(1 / 9 + u / b ** s, 1 / 9 + u / b ** c):.4f}")
print("b-adic frequencies (k/b^m, 0), max over k not divisible by b:")
for m in (1, 2, 3):
    print(f"   m = {m}  |F| = {max(F(k / b ** m, 0.0) for k in range(1, b ** m) if k % b):.4f}")
