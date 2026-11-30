#!/usr/bin/env python3
"""Search the specified signed, two-digit residue family for nice numbers.

Requires Python 3.10+ and SymPy. Run with no arguments for all certified bases,
with one or more bases for a subset, or with --self-test for small brute checks.
The JSON lines give exact per-power counts and the size of their intersection.
"""
import argparse
from functools import lru_cache
from math import gcd, isqrt, prod
from multiprocessing import Pool
import json

from sympy import factorint, integer_nthroot, nthroot_mod

# Prime powers in b**L - 1, L = (b+3)//5. Verified before each run.
FACTORISATIONS = {
    10: {3: 2, 11: 1},
    57: {2: 5, 5: 3, 7: 1, 13: 1, 29: 1, 31: 1, 103: 1, 577: 1, 3307: 1, 18289: 1},
    58: {3: 2, 5: 1, 7: 1, 13: 1, 19: 1, 59: 1, 163: 1, 673: 1, 3307: 1, 870241: 1},
    60: {7: 1, 13: 1, 37: 1, 59: 1, 61: 1, 241: 1, 277: 1, 523: 1, 1453: 1, 3541: 1},
    65: {2: 6, 79: 1, 911: 1, 2341: 1, 34288365285929: 1},
    70: {3: 1, 23: 1, 43: 1, 71: 1, 20693: 1, 5767847: 1, 2697487717: 1},
    80: {3: 4, 17: 1, 37: 1, 79: 1, 173: 1, 977: 1, 91009: 1, 1109921: 1, 40960001: 1},
    90: {7: 1, 13: 1, 19: 1, 37: 1, 89: 1, 127: 1, 2539: 1, 8011: 1, 8191: 1, 86743: 1, 14363289973: 1},
    100: {3: 2, 11: 1, 41: 1, 73: 1, 101: 1, 137: 1, 271: 1, 3541: 1, 9091: 1, 27961: 1, 1676321: 1, 5964848081: 1},
    105: {2: 3, 13: 1, 1009: 1, 11131: 1, 485689: 1, 1340912959: 1, 3662332210521480889: 1},
    110: {3: 1, 23: 1, 37: 1, 67: 1, 109: 1, 3836381210313298373: 1, 11380601141244515357: 1},
    118: {3: 3, 5: 2, 7: 1, 13: 1, 17: 1, 31: 1, 151: 1, 557: 1, 13807: 1, 194977: 1, 193863853: 1, 193877777: 1, 192784748113: 1},
    120: {7: 1, 11: 2, 13: 1, 17: 1, 41: 1, 241: 1, 601: 1, 1117: 1, 14281: 1, 14401: 1, 345001: 1, 5057561: 1, 178415640633361: 1},
    125: {2: 2, 11: 1, 31: 1, 71: 1, 101: 1, 151: 1, 181: 1, 251: 1, 401: 1, 1741: 1, 3301: 1, 1989151: 1, 9384251: 1, 49892851: 1, 183794551: 1},
    130: {3: 1, 43: 1, 53: 1, 131: 1, 157: 1, 15026311: 1, 24233197: 1, 182713259: 1, 5221695077: 1, 187778547104201: 1},
    140: {3: 1, 17: 1, 29: 1, 43: 1, 47: 1, 139: 1, 1153: 1, 2311: 1, 3529: 1, 454637: 1, 683201: 1, 3235021651: 1, 6081560003: 1, 51718907437: 1},
    160: {3: 1, 7: 1, 17: 1, 23: 1, 53: 1, 97: 1, 641: 1, 25601: 1, 655360001: 1, 25264513505882353: 1, 2966811533800207732119594062113: 1},
    198: {5: 2, 41: 1, 191: 1, 197: 1, 199: 1, 7841: 1, 3158401: 1, 8006441: 1, 25981201: 1, 1536953617: 1, 1544755411: 1, 18183656441: 1, 43091530431153755548398616841: 1},
    260: {3: 2, 7: 1, 29: 1, 37: 1, 53: 1, 157: 1, 3407: 1, 67601: 1, 190321: 1, 761489: 1, 27902356464701775542128163: 1, 95797408231804501003861003861: 1, 7551410157299261563178556594878702484360049: 1},
}


@lru_cache(maxsize=None)
def certify_prime(p):
    """Pocklington's criterion. Factoring proposes divisors, never primality."""
    if p < 10000:
        return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    components = factorint(p - 1, limit=14000)
    certified = {int(q): int(k) for q, k in components.items() if certify_prime(int(q))}
    known_part = prod(q**k for q, k in certified.items())
    if (p - 1) % known_part or known_part**2 <= p:
        return False
    return all(any(pow(a, p - 1, p) == 1 and gcd(pow(a, (p - 1)//q, p) - 1, p) == 1
                   for a in range(2, 100)) for q in certified)


def root_band(b):
    if b % 5 == 1:
        raise ValueError('This base has no length band')
    length = (b + 3)//5
    square = 2*length - int(5*length - b >= 2)
    cube = b - square
    def ceil_root(v, e):
        r, exact = integer_nthroot(v, e)
        return int(r) + int(not exact)
    lo = max(ceil_root(b**(square-1), 2), ceil_root(b**(cube-1), 3))
    hi = min(ceil_root(b**square, 2), ceil_root(b**cube, 3))
    return length, lo, hi


def nice(n, b):
    if n <= 0:
        return False
    seen = 0
    for v in (n*n, n*n*n):
        while v:
            v, d = divmod(v, b)
            mark = 1 << d
            if seen & mark:
                return False
            seen |= mark
    return seen == (1 << b) - 1


def solver(p, k, e, digit_mod, total):
    """All roots modulo p**k passing the digit-sum test modulo digit_mod."""
    modulus = p**k
    def allowed(x):
        return (x*x*(x + 1) - total) % digit_mod == 0
    if modulus <= 50000:
        table = {}
        for x in range(modulus):
            if allowed(x):
                table.setdefault(pow(x, e, modulus), []).append(x)
        return lambda v: table.get(v, ())
    if k > 1 or e == 2:
        def raw(v):
            return nthroot_mod(v, e, modulus, all_roots=True)
    elif (p - 1) % 3:
        inverse = pow(3, -1, p - 1)
        def raw(v):
            return [pow(v, inverse, p)]
    else:
        # Split the cyclic unit group into its 3-part and prime-to-3 part.
        h = p - 1
        while h % 3 == 0:
            h //= 3
        order = (p - 1)//h
        a = 2
        while pow(a, (p - 1)//3, p) == 1:
            a += 1
        generator = pow(a, h, p)
        corrections = {}
        element = 1
        for _ in range(order):
            corrections.setdefault(pow(element, 3, p), []).append(element)
            element = element*generator % p
        inverse = pow(3, -1, h) if h > 1 else 0
        def raw(v):
            if not v:
                return [0]
            x = pow(v, inverse, p)
            residual = v*pow(x, -3, p) % p
            return [x*y % p for y in corrections.get(residual, ())]
    @lru_cache(maxsize=20000)
    def roots(v):
        values = tuple(int(x) for x in raw(v) if allowed(x))
        if any(pow(x, e, modulus) != v for x in values):
            raise ArithmeticError('Modular root verification failed')
        return values
    return roots


def rotation_orbit(r, step, modulus):
    x = r
    while True:
        yield x
        x = x*step % modulus
        if x == r:
            break


def sparse_orbits(b, length, e, classes):
    """Canonical orbits under multiplication by b**e, with their lengths."""
    m = b - 1
    modulus = b**length - 1
    step = b**e
    shifts = [b**s for s in range(gcd(length, e))]
    orbits = {0: 1}
    def insert(t):
        for shift in shifts:
            r = t*shift % modulus
            if r in orbits:
                continue
            cycle = list(rotation_orbit(r, step, modulus))
            orbits[min(cycle)] = len(cycle)
    for a in range(-m, m + 1):
        if a % m in classes:
            insert(a)
    # Unordered pairs of positions have a cyclic separation at most length//2.
    for distance in range(1, length//2 + 1):
        shift = b**distance
        for c in range(-m, m + 1):
            if c:
                for key in classes:
                    first = -m + (key - c) % m
                    for a in range(first, m + 1, m):
                        if a:
                            insert(a + c*shift)
    return orbits


def roots_crt(rhs, local, modulus):
    terms = []
    for q, weight, f in local:
        roots = f(rhs % q)
        if not roots:
            return ()
        terms.append(tuple(weight*x % modulus for x in roots))
    sums = [0]
    for term in terms:
        sums = [(a + b) % modulus for a in sums for b in term]
    return sums


def scan(b, factors):
    length, lo, hi = root_band(b)
    m = b - 1
    modulus = b**length - 1
    if prod(p**k for p, k in factors.items()) != modulus or not all(map(certify_prime, factors)):
        raise ArithmeticError(f'Uncertified factorisation in base {b}')
    total = b*m//2
    classes = [r for r in range(m) if (r*r*(r+1) - total) % m == 0]
    ordered = sorted(factors.items(), key=lambda pk: (gcd(pk[0]**pk[1], m) == 1, pk[0]**pk[1]))
    hits = set()
    counts = []
    intersection = 0
    square_orbits = {}
    square_tails = set()
    tail_modulus = b**4
    for e in (2, 3):
        keys = {pow(r, e, m) for r in classes}
        orbits = sparse_orbits(b, length, e, keys)
        if e == 2:
            square_orbits = orbits
            square_tails = {v % tail_modulus for rep in orbits
                            for v in rotation_orbit(rep, b*b, modulus)}
        local = []
        for p, k in ordered:
            q = p**k
            u = modulus//q
            local.append((q, u*pow(u, -1, q) % modulus, solver(p, k, e, gcd(q, m), total)))
        count = 0
        for rhs, period in orbits.items():
            for x in roots_crt(rhs, local, modulus):
                for _ in range(period):
                    n = x or modulus
                    if lo <= n < hi:
                        count += 1
                        if nice(n, b):
                            hits.add(n)
                        if e == 3:
                            square_residue = n*n % modulus
                            if square_residue % tail_modulus in square_tails:
                                key = min(rotation_orbit(square_residue, b*b, modulus))
                                intersection += int(key in square_orbits)
                    x = x*b % modulus
        counts.append(count)
    return {'base': b, 'square': counts[0], 'cube': counts[1], 'both': intersection,
            'distinct_roots': sum(counts)-intersection, 'nice': sorted(hits)}


def brute_check(b):
    # Independent reference. Build every positional residue with signed digits
    # directly, and visit all roots of the right length, without modular lifting.
    length = (b + 3)//5
    modulus = b**length - 1
    m = b-1
    singles = {d*b**j % modulus for j in range(length) for d in range(-m, m+1)}
    patterns = {0} | singles
    for i in range(length):
        for j in range(i):
            patterns.update((a*b**i+c*b**j) % modulus
                            for a in range(-m, m+1) for c in range(-m, m+1))
    def digits(v):
        result = []
        while v:
            v, d = divmod(v, b)
            result.append(d)
        return result
    sq = cu = both = 0
    good = []
    for n in range(b**(length-1), b**length):
        if (n*n*(n+1) - b*m//2) % m:
            continue
        powers = digits(n**2) + digits(n**3)
        if len(powers) != b:
            continue
        a, c = n**2 % modulus in patterns, n**3 % modulus in patterns
        sq += a
        cu += c
        both += a and c
        if (a or c) and sorted(powers) == list(range(b)):
            good.append(n)
    expected = dict(base=b, square=sq, cube=cu, both=both, distinct_roots=sq+cu-both, nice=good)
    result = scan(b, {int(p): int(k) for p,k in factorint(modulus).items()})
    if result != expected:
        raise AssertionError((expected, result))
    print(json.dumps(result), flush=True)


def run_base(b):
    return scan(b, FACTORISATIONS[b])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bases', nargs='*', type=int, help='selected certified bases')
    parser.add_argument('--jobs', type=int, default=1, help='parallel workers')
    parser.add_argument('--self-test', action='store_true', help='compare to direct brute force')
    args = parser.parse_args()
    if args.self_test:
        for b in (8, 9, 10, 12, 13, 14, 17, 18, 20):
            brute_check(b)
    else:
        bases = args.bases or sorted(FACTORISATIONS)
        if not set(bases) <= FACTORISATIONS.keys() or args.jobs < 1:
            parser.error('choose a listed base and a positive number of workers')
        with Pool(args.jobs) as workers:
            for result in workers.imap_unordered(run_base, bases):
                print(json.dumps(result), flush=True)
