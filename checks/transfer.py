"""Verify the two-thirds transfer inequality with integer polynomial arithmetic.

No third-party library is required. Polynomials are tuples of integers in
ascending order. The first verification uses the Chebyshev coefficients of
the paper and Bernstein subdivision. A second one reads the expanded
polynomials in the frozen Lean source and checks the sum of squares identity.
The two tables and the subdivision in article 04 are checked against the output.
"""

from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import re

C = (1000000, 578237, -49578, 39344, -16012, 5496,
     -2393, 1624, -830, 454, -236, 100)
X = (0, 1)
ONE = (1,)


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def scale(a, p):
    return trim(a*x for x in p)


def add(*ps):
    return trim(sum(p[i] for p in ps if i < len(p))
                for i in range(max(map(len, ps))))


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return trim(out)


def chebyshev(n):
    polys = [ONE, X]
    for j in range(2, n+1):
        polys.append(add(scale(2, mul(X, polys[-1])), scale(-1, polys[-2])))
    return polys


def bernstein(p):
    # On [-1,1], substitute x=2t-1, and change to degree-d Bernstein
    # coefficients in t. Return coefficients multiplied by d!.
    d = len(p) - 1
    monomial = [2**k * sum(p[i]*comb(i, k)*(-1)**(i-k)
                          for i in range(k, d+1)) for k in range(d+1)]
    return tuple(sum(monomial[k]*comb(i, k)*factorial(k)*factorial(d-k)
                     for k in range(i+1)) for i in range(d+1))


def midpoint(b):
    # de Casteljau at 1/2. Each child has the common extra factor 2^d.
    d = len(b) - 1
    left, right = [], []
    for i in range(d+1):
        left.append(b[0] << (d-i))
        right.append(b[-1] << (d-i))
        b = [x+y for x, y in zip(b, b[1:])]
    return left, right[::-1]


def positive(p, max_depth=20):
    d = len(p) - 1
    stack = [(0, Fraction(-1), Fraction(1), bernstein(p))]
    cuts = [Fraction(-1)]
    deepest = 0
    lower = None
    while stack:
        depth, left, right, b = stack.pop()
        if min(b) > 0:
            assert cuts[-1] == left < right
            cuts.append(right)
            deepest = max(depth, deepest)
            bound = Fraction(min(b), factorial(d) << (d*depth))
            lower = bound if lower is None else min(lower, bound)
        elif depth < max_depth:
            mid = (left + right)/2
            lo, hi = midpoint(b)
            stack.extend([(depth+1, mid, right, hi), (depth+1, left, mid, lo)])
        else:
            raise ValueError("positivity certificate failed")
    assert cuts[-1] == 1
    return cuts, deepest, lower


def check_article(article, bounds, cuts):
    # Only the two numerical tables and their subdivision are parsed.
    rows = []
    for line in article.splitlines():
        if line.startswith("$") and line.endswith(r"\\") and "&" in line:
            fields = line[:-2].replace("$", "").split("&")
            if fields[0].strip() in {"j", "c_j", "Q", "H-1", "F"}:
                rows.append((fields[0].strip(), tuple(map(int, fields[1:]))))
    assert rows[:4] == [("j", tuple(range(6))), ("c_j", C[:6]),
                        ("j", tuple(range(6, 12))), ("c_j", C[6:])]
    assert rows[4:] == bounds
    assert all((16*x).denominator == 1 for x in cuts)
    endpoints = ",".join(str(16*x) for x in cuts)
    assert "in units of $1/16$, are\n$" + endpoints + "$." in article
    print("Both numerical tables and all subdivision endpoints agree with article 04.")


def read_lean_poly(text, name):
    # Parse only sums of integer monomials. No evaluation of source code.
    match = re.search(r"^def " + name + r" \(x : ℝ\) :=\n(.*?)(?:\n\n)", text,
                      re.MULTILINE | re.DOTALL)
    if match is None:
        raise ValueError("missing polynomial " + name)
    expression = "".join(match[1].split())
    out = {}
    for term in re.split(r"(?=[+-])", expression):
        m = re.fullmatch(r"([+-]?\d+)(?:\*(x)(?:\^(\d+))?)?", term)
        if not m:
            raise ValueError("invalid monomial " + term)
        degree = int(m[3]) if m[3] else int(bool(m[2]))
        if degree in out:
            raise ValueError("duplicate degree")
        out[degree] = int(m[1])
    return trim(out.get(i, 0) for i in range(max(out) + 1))


def main():
    t = chebyshev(len(C)-1)
    q = add(*(scale(c, t[j]) for j, c in enumerate(C)))
    h = add(*(scale(3*C[3*j], t[2*j]) for j in range((len(C)-1)//3+1)))
    f = add(scale(199999**2 * 100000, mul(q, q)),
            scale(-100000**2, mul((51921, 48079), mul(h, h))))
    root = Path(__file__).resolve().parents[1]
    bounds = []
    for name, p in [("Q", q), ("H-1", add(h, (-1,))), ("F", f)]:
        cuts, depth, lower = positive(p)
        rounded = lower.numerator//lower.denominator
        bounds.append((name, (len(p)-1, depth, rounded)))
        print(f"{name}, degree {len(p)-1}, {len(cuts)-1} terminal intervals, "
              f"maximum depth {depth}, lower bound {rounded}")
        if name == "F":
            fc = cuts
    check_article((root / "sources/thirds/main.tex").read_text(), bounds, fc)
    text = (root / "lean/Renyi/XCheck.lean").read_text()
    q0, h0, a, b, rem = [read_lean_poly(text, name) for name in ("q", "h", "a", "b", "rem")]
    assert (q0, h0) == (q, h)
    assert f == add(mul(a, a), mul((1, 0, -1), mul(b, b)), rem)
    margin = rem[0] - sum(abs(v) for v in rem[1:])
    assert margin > 0
    print(f"Lean polynomial identity confirmed. Remainder at least {margin}.")
    p = Fraction(201, 500)
    s = Fraction(999999, 1000000)
    surplus = s*4*p*(1-p) - Fraction(96158, 100000)
    assert surplus > 0
    print(f"Endpoint slack at p=0.402 or 0.598 and s=0.999999 is {surplus}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()
