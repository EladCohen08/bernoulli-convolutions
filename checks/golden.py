"""Exact checks for the finite entropy examples in the review articles. Python 3."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt

# ln x = k ln 2 + 2 atanh((u-1)/(u+1)) with 1 <= u <= 2.
# The remainder of the positive series is bounded by a geometric tail.
def small_log(u):
    assert 1 <= u <= 2
    t = (u-1)/(u+1)
    n = 12
    lo = 2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
    err = 2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return lo, lo+err

log2 = small_log(Q(2))

def log_bounds(x):
    assert isinstance(x, Q) and x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    a,b = small_log(x)
    return a+k*log2[0], b+k*log2[1]

def bit_entropy(p):
    a,b = log_bounds(1/p)
    c,d = log_bounds(1/(1-p))
    return p*a+(1-p)*c, p*b+(1-p)*d

def rational_examples():
    # The two rational biases at lambda = 2/3 in paper 01.
    beta = Q(3, 2)
    for p in (Q(1,5), Q(141,1000)):
        u, v = p.numerator, p.denominator
        assert (1/p)**u * (1/(1-p))**(v-u) > beta**v
    assert Q(1,5)**2 + Q(4,5)**2 == Q(17,25) > 1/beta
    p = Q(141,1000)
    left, right, mid = Q("0.138264696"), Q("0.857695428"), Q("0.995954")
    assert p**101 > left**100 and (1-p)**101 > right**100
    assert left+right > mid and mid**100 > 1/beta
    print("lambda = 2/3: strict Shannon tests and failures at q = 2, 101/100 verified.")

    # The order-one-half and order-two-thirds examples in papers 03, 05 and 06.
    assert 8**2 == 64 == 4**3
    assert Q((1+8)**2,65) == Q(81,65) > Q(6,5)
    assert Q((1+4**2)**3,65**2) == Q(4913,4225) < Q(6,5)
    print("lambda = 5/6: 81/65 > 6/5 > 4913/4225 verified.")


def check():
    rational_examples()
    scale = 10**16
    z = isqrt(5*scale**2)
    assert z*z < 5*scale**2 < (z+1)**2
    lo,hi = (Q(scale+z+i,2*scale) for i in [0,1])
    chi0,chi1 = log_bounds(lo)[0]/2, log_bounds(hi)[1]/2
    assert Q('0.24060') < chi0 < chi1 < Q('0.24061')

    p = Q(33,500)
    a,b = bit_entropy(p)
    assert Q('0.24316') < a <= b < Q('0.24317')
    assert (1-p*(1-p)/3)*b < Q('0.23818') < chi0 < chi1 < a
    print("p = 33/500: h < 0.23818 < chi < 0.24061 < H(p)")

    # A pair (x,y) represents x+y*phi. Multiplication by phi followed
    # by adding a digit b gives (y+b,x+y), since phi^2=phi+1.
    n = 14
    counts = {(0,0):1}
    for _ in range(n):
        nxt = Counter()
        for (x,y),w in counts.items():
            nxt[y,x+y] += 9*w
            nxt[y+1,x+y] += w
        counts = nxt
    total = 10**n
    assert sum(counts.values()) == total and len(counts)==1596
    # Round each log outwards before summing to bound denominator size.
    unit = 10**12
    lower = upper = 0
    for weight, multiplicity in Counter(counts.values()).items():
        l,u = log_bounds(Q(total,weight))
        lower += multiplicity*weight*int(l*unit)
        upper += multiplicity*weight*(int(u*unit)+1)
    a,b = Q(lower,total*unit), Q(upper,total*unit)
    assert Q('4.17829') < a <= b < Q('4.17830')
    assert a/17 > Q('0.24578') > chi1
    p = Q(1,10)
    assert p*p + (1-p)**2 == Q(82,100)
    assert Q(82,100)**2*lo > 1
    assert bit_entropy(p)[1] < log_bounds(lo)[0]
    print("p = 1/10: 1596 atoms, 4.17829 < H_14 < 4.17830")
    print("h >= H_14/17 > 0.24578 > chi, and lambda < 0.82")
    print("All finite inequalities verified with rational bounds.")

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check()
