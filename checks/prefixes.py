#!/usr/bin/env python3
"""Two exact finite counts in the square-root golden-ratio example.

A consistency check on the definitions in Paper 05. This calculation makes
no inference about asymptotic exponents or exceptional sets.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

# A tuple represents a + b B + c B^2 + d B^3, with B^2 = phi, phi^2 = phi+1.
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
RIGHT = (0, 0, 1, 1)  # 1 / (B - 1)


def mul_B(x):
    a, b, c, d = x
    return d, a, b+d, c


def div_B(x):
    a, b, c, d = x
    return b, c-a, d, a


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def subtract(x, y):
    return tuple(a-b for a, b in zip(x, y))


def sign(x):
    return (x > 0) - (x < 0)


def quadratic(a, b):
    # Twice (a+b phi) is (2a+b) + b sqrt(5).
    s = 2*a+b
    if s*b >= 0:
        return sign(s+b)
    return sign(s)*sign(s*s-5*b*b)


def positive_or_zero(x):
    # Compare U = a+c phi and -B V = -B(b+d phi) by squaring only
    # if U and V have opposite signs.
    a, b, c, d = x
    su, sv = quadratic(a, c), quadratic(b, d)
    if su*sv >= 0:
        return su+sv >= 0
    # U^2 - phi V^2
    e = 2*b*d+d*d
    return su*quadratic(a*a+c*c-e, 2*a*c+c*c-b*b-d*d-e) >= 0


def prefix(word):
    value = ZERO
    for digit in reversed(word):
        value = div_B(add(value, ONE if digit else ZERO))
    return value


def direct(n, p):
    """Enumerate all words and test the tail interval after summation."""
    tail = RIGHT
    for _ in range(n):
        tail = div_B(tail)
    grouped = defaultdict(list)
    for w in product((0, 1), repeat=n):
        v = prefix(w)
        diff = subtract(ONE, v)  # The finite test point is x=1.
        if positive_or_zero(diff) and positive_or_zero(subtract(tail, diff)):
            grouped[v].append(p**sum(w) * (1-p)**(n-sum(w)))
    return grouped


def remainders(n, p):
    """Enumerate allowed remainders dynamically and merge at each step."""
    counts, masses = Counter({ONE:1}), Counter({ONE:Fraction(1)})
    for _ in range(n):
        new, prob = Counter(), Counter()
        for y in counts:
            for digit, w in ((ZERO,1-p), (ONE,p)):
                z = subtract(mul_B(y), digit)
                if positive_or_zero(z) and positive_or_zero(subtract(RIGHT,z)):
                    new[z] += counts[y]
                    prob[z] += masses[y]*w
        counts, masses = new, prob
    return counts, masses


def check(n):
    p = Fraction(1, 3)
    grouped = direct(n, p)
    counts, masses = remainders(n, p)
    assert counts and len(grouped) == len(counts)
    for v, group in grouped.items():
        z = subtract(ONE, v)
        for _ in range(n):
            z = mul_B(z)
        assert counts[z] == len(group) and masses[z] == sum(group)
    for q in [-1, 0, 1, 2]:
        words = sum(w**q for group in grouped.values() for w in group)
        factor = p**q + (1-p)**q
        _, changed = remainders(n, p**q/factor)
        assert words == factor**n * sum(changed.values())
        if q >= 0:
            merged = sum(w**q for w in masses.values())
            if q == 0:
                assert merged == len(grouped) < words == sum(counts.values())
            elif q == 1:
                assert merged == words
            else:
                assert merged > words
    print(f"n = {n}, distinct values = {len(grouped)}, words = {sum(counts.values())}")
    return len(grouped), sum(counts.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert subtract(mul_B(RIGHT), RIGHT) == ONE
    for x in (ONE, RIGHT, (1,-3,2,-4)):
        assert mul_B(div_B(x)) == div_B(mul_B(x)) == x
    assert prefix((1,0,0,0,0)) == prefix((0,0,1,0,1)) == div_B(ONE)
    print("B = sqrt(phi), x = 1, p = 1/3. The words 10000 and 00101 coincide.")
    for length, expected in ((5, (10,11)), (8, (23,40)), (12, (69,244))):
        assert check(length) == expected
    print("Direct and recursive counts and masses agree. Word tilts checked at -1, 0, 1 and 2.")
