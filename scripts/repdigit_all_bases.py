#!/usr/bin/env python3
"""Reproduce the all-base repdigit exclusion in research/repdigit-all-bases.md."""
from collections import Counter
from fractions import Fraction
from math import comb, gcd, isqrt, lcm
from typing import NamedTuple
import json

from verify import floor_root, verify


SMALL = 2000
LARGE = 1_000_000


def ceil_div(x, y):
    return -(-x // y)


def direct_check(b, length, a):
    """Check genuine low columns first, with whole-integer verification as fallback."""
    seen = set()
    carry2 = carry3 = 0
    a2, a3 = a*a, a**3
    for j in range(1, length + 1):
        carry2, digit = divmod(a2*j + carry2, b)
        if digit in seen:
            return
        seen.add(digit)
        carry3, digit = divmod(a3*(j*(j+1)//2) + carry3, b)
        if digit in seen:
            return
        seen.add(digit)
    n = a*((b**length - 1)//(b-1))
    if verify(n, b)['nice']:
        raise ValueError(f'Nice repdigit at b={b}, a={a}, length={length}')


def small_bases():
    checked = 0
    for b in range(2, SMALL + 1):
        if b % 5 == 1 or b % 4 == 3:
            continue
        length = (b+3)//5
        for a in range(1, b):
            x = a*length
            if (x*x*(x+1) - b*(b-1)//2) % (b-1) == 0:
                direct_check(b, length, a)
                checked += 1
    return checked


def shorter_lengths():
    checked = Counter()
    for b in range(SMALL + 1, LARGE):
        if b % 5 in (0, 1) or b % 4 == 3:
            continue
        m, length = b-1, (b+3)//5
        d = 5*length-m
        # If a exceeds the bound, n >= a*b**(length-1) is already too long.
        if d == 2:
            amax = floor_root(b*b-1, 3)
        elif d == 3:
            amax = isqrt(m)
        else:
            amax = floor_root(m, 3)
        hmax = 4*gcd(length, d)**2
        for h in range(1, hmax + 1):
            if m % h:
                continue
            kmax = 2*h*(d*amax+5)//m
            for k in range(1 if b % 2 else 2, kmax+1, 2):
                a, rem = divmod(k*(m//h)-10, 2*d)
                if rem or not 1 <= a <= amax or gcd((a*length)**2, m) != h:
                    continue
                direct_check(b, length, a)
                checked[d] += 1
    return dict(checked)


def low_cube(p, q, base_class, count):
    """Yield (u,v,threshold) for successive digits (u*b+v)/q**3."""
    den = q**3
    inv = pow(base_class, -1, den)
    carry = 0
    threshold = 0
    for j in range(count):
        raw = -(p**3*(j == 0) + 15*p*p*q + 75*p*q*q*(j+1)
                + 125*den*((j+1)*(j+2)//2))
        v = raw + carry
        u = den - (v*inv % den)
        carry = -u
        threshold = max(threshold, ceil_div(-v, u), 5*(j+1))
        yield u, v, threshold


def middle_cube(p, q, base_class, period, offset):
    """Cube digit at units index L-offset-1 for every b>SMALL in this class."""
    r = Fraction(p, q)
    w = Fraction(1, 5)
    z = w-offset  # k = w*m+z = L-offset
    # Coefficients from m**(-3) up in (r-5/m)**3 * (1-k*m+k*(k+1)*m*m/2).
    lhs = [-125, 75*r, -15*r*r, r**3]
    rhs = [1, -z, z*(z+1)/2-w, w*(2*z+1)/2, w*w/2]
    terms = [Fraction(0) for _ in range(8)]
    for i, x in enumerate(lhs):
        for j, y in enumerate(rhs):
            terms[i+j] += x*y
    k3, k2, k1, *poly = terms
    assert all(period % c.denominator == 0 for c in poly)
    f = sum(c*(base_class-1)**i for i, c in enumerate(poly)) % 1
    min_m = SMALL
    error = abs(k1)/min_m + abs(k2)/min_m**2 + abs(k3)/min_m**3
    assert error < min(f, 1-f)
    raw = base_class*f+k1
    margin = raw % 1
    error = abs(k1+k2)/min_m + abs(k2+k3)/min_m**2 + abs(k3)/min_m**3
    assert error < min(margin, 1-margin)
    den = q**3
    u, v = den*f, den*((raw//1)-base_class*f)
    assert u.denominator == v.denominator == 1 and period*u % den == 0
    return int(u), int(v), SMALL+1


class SquareMatch(NamedTuple):
    threshold: int
    sign: int
    initial_position: int
    position_step: int


def square_matches(p, q, base_class, period, u, v):
    """Yield square positions certified equal to (u*b+v)/q**3."""
    den, m0 = q**3, base_class-1
    for sign in (-1, 1):  # low square, high square
        c = -sign*10*p*q*q
        e = sign*25*den
        for s_residue in range(q):
            f = (sign*p*p*q + s_residue*(p*p*q*m0-10*p*q*q)) % den
            for wrap in range(-1, 7):
                slope = wrap*den + u-f
                if not 0 <= slope <= 5*den:
                    continue
                # Position s increases by slope*period/(25*den) at each step.
                assert slope*period % (25*den*q) == 0
                s0 = ceil_div(slope*m0 + v-c, 25*den)
                delta = 25*den*s0-slope*m0
                t = delta+c
                if s0 % q != s_residue or not v <= t <= v+den:
                    continue
                # Sign of the floor correction (t+e)/m + e/m**2.
                h = t+e
                if t == v and (h < 0 or h == 0 and e < 0):
                    continue
                if t == v+den and (h > 0 or h == 0 and e >= 0):
                    continue
                threshold = abs(h)+abs(e)+2
                # Impose 4 <= s <= L-5 on the entire remaining progression.
                if slope == 0 and delta < 100*den:
                    continue
                if slope == 5*den and delta > -120*den:
                    continue
                if slope:
                    threshold = max(threshold, 1+ceil_div(100*den-delta, slope))
                if slope < 5*den:
                    threshold = max(threshold, 1+ceil_div(delta+120*den, 5*den-slope))
                yield SquareMatch(threshold, sign, s0, slope*period//(25*den))


def eligible(p, q, b):
    if (b-1) % q or b % 4 == 3:
        return False
    a = p*((b-1)//q)-5
    g = gcd(a*a, b-1)
    # g divides q**2, so g and this parity check are constant in the class.
    assert q*q % g == 0
    k, rem = divmod(2*p*g, q)
    return g <= 4 and not rem and k % 2 == b % 2


def power_digit(b, a, length, exponent, index):
    """Independent check via the binomial expansion of (b**length-1)**exponent."""
    den = (b-1)**exponent
    exact = 0
    scale = 0
    omitted_sign = 0
    for k in range(exponent, -1, -1):
        pos = k*length-index
        coeff = a**exponent * comb(exponent, k) * (-1)**(exponent-k)
        if pos >= 0:
            exact += coeff * pow(b, pos, b*den)
        elif -pos <= exponent+2:
            assert scale == 0
            scale = -pos
            exact = exact*b**scale + coeff
        else:
            # The omitted terms after scaling have total modulus < 2**e/b**2
            # and the first has their sign (the exponents are length apart).
            assert -pos-scale >= exponent+2 and b > 2**(exponent+1)
            if not omitted_sign:
                omitted_sign = 1 if coeff > 0 else -1
    return ((exact - int(omitted_sign < 0)) // (den*b**scale)) % b


def cover(p, q):
    period = lcm(25*q**4, 20)
    classes = gap = 0
    largest = SMALL + 1
    for b0 in range(5, period+1, 5):
        if not eligible(p, q, b0):
            continue
        classes += 1
        match = None
        if q == 1:
            # The digit-60 identity in the proof applies for b >= 125.
            threshold = SMALL+1
        elif q == 2:
            first = middle_cube(p, q, b0, period, 0)
            second = middle_cube(p, q, b0, period, 2)
            assert first == second
            threshold = first[2]
        else:
            threshold = None
            for j, (u, v, lower) in enumerate(low_cube(p, q, b0, 50)):
                if threshold is not None and lower >= threshold:
                    break
                for row in square_matches(p, q, b0, period, u, v):
                    candidate = max(lower, row.threshold, SMALL+1)
                    if threshold is None or candidate < threshold:
                        threshold, match, cube_pos = candidate, row, j
            if threshold is None:
                u, v, lower = middle_cube(p, q, b0, period, 0)
                match = min(square_matches(p, q, b0, period, u, v))
                threshold, cube_pos = max(lower, match.threshold), -1
        largest = max(largest, threshold)
        first_step = max(0, ceil_div(threshold-b0, period))
        for step in (first_step, first_step+1_000_003):
            b = b0 + step*period
            length, a = b//5, p*((b-1)//q)-5
            if q == 1:
                positions = [(2, 1), (3, 3*length-2)]
            elif q == 2:
                positions = [(3, length-1), (3, length-3)]
            else:
                s = match.initial_position + match.position_step*step
                i = s-1 if match.sign < 0 else 2*length-1-s
                positions = [(2, i), (3, length-1 if cube_pos == -1 else cube_pos)]
            x, y = [power_digit(b, a, length, e, i) for e, i in positions]
            assert x == y, (b, a, positions, x, y)
        start = max(0, ceil_div(SMALL+1-b0, period))
        for b in range(b0+start*period, threshold, period):
            direct_check(b, b//5, p*((b-1)//q)-5)
            gap += 1
    return {'classes': classes, 'period': period, 'finite_checks_above_2000': gap,
            'largest_sufficient_base': largest}


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to enable proof assertions')
    families = [(1, 1), (1, 2), (1, 3), (2, 3), (1, 6), (5, 6),
                (1, 8), (3, 8), (5, 8), (7, 8)]
    result = {'small_base_checks': small_bases(), 'shorter_length_checks': shorter_lengths(),
              'families': {f'{p}/{q}': cover(p, q) for p, q in families}}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
