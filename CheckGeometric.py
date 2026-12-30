#!/usr/bin/env python3
"""Section 9. Run python3 CheckGeometric.py with the other two checks present.

The inputs from the paper are the two H-isogeny classes, the unique odd
edge F -> theta(F), and the equations of E_29 and F. Here we work with
actual Weierstrass equations. CheckGeometric.m instead works on the
parameters and uses prime ideal factorisation.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm

from CheckQuotients import H, e, w
from CheckReconstruction import comalada, square_away_from

r = H(0, 1)
s = H(0, w/5)
D = 2*r+s
A = (D*w-1)/2
P = (D-1)/2
M = A**2 - H(64*e)
c, d = -2*A/P, M/P**2


def root(x):
    """Take a square root in H=K(r), or return None."""
    if x.b == 0:
        u = x.a.root()
        if u is not None:
            return H(u)
        u = (x.a/5).root()
        return H(0, u) if u is not None else None
    t = (x.a**2-5*x.b**2).root()
    if t is not None:
        for y in (t, -t):
            u = ((x.a+y)/2).root()
            if u is not None and u != 0:
                v = H(u, x.b/(2*u))
                assert v**2 == x
                return v
    return None


def flags(a, b):
    """Translate each rational root to the origin and divide by that point."""
    todo, seen = [(a, b)], []
    while todo:
        a, b = todo.pop()
        t = root(a**2-4*b)
        roots = [H(0)] if t is None else [H(0), (-a+t)/2, (-a-t)/2]
        for x in roots:
            assert x*(x**2+a*x+b) == 0
            u, v = a+3*x, b+2*a*x+3*x**2
            j0 = u**2/v-4
            assert j0 != 0 and j0 != -4
            if j0 not in seen:
                seen.append(j0)
                todo.append((-2*u, u**2-4*v))
    return seen


def even(x):
    """Test the valuations at all odd prime ideals without factoring.

    At an odd prime, 1, r, s, r*s form an integral basis locally. The gcd
    of the k-rowed minors of multiplication by x gives the product of
    the first k Smith factors. At an unramified prime the elementary
    divisor exponents are the prime ideal valuations repeated according
    to the residue degrees. At 5 and 13 there is one prime of residue
    degree two, so use half the valuation of the norm.
    """
    def coeff(h):
        return [h.a.a, h.b.a, 5*h.b.b, h.a.b]
    den = lcm(*(v.denominator for v in coeff(x)))
    assert den & (den-1) == 0
    a, b, f, g = [int(v*den) for v in coeff(x)]
    mult = ((a, 5*b, 13*f, 65*g), (b, a, 13*g, 13*f),
            (f, 5*g, a, 5*b), (g, f, b, a))
    norm = int((x*x.theta()).a.norm() * den**4)
    assert norm != 0
    if not square_away_from(Fraction(norm), 130):
        return False
    for p in (5, 13):
        n = 0
        while norm % p == 0:
            n += 1
            norm //= p
        if n % 4:
            return False
    if not square_away_from(Fraction(gcd(a, b, f, g)), 130):
        return False
    def det(rows, cols):
        if len(rows) == 1:
            return mult[rows[0]][cols[0]]
        return sum((-1)**i*mult[rows[0]][j]*det(rows[1:], cols[:i]+cols[i+1:])
                   for i, j in enumerate(cols))
    for k in (2, 3):
        ind = list(combinations(range(4), k))
        if not square_away_from(Fraction(gcd(*(det(i,j) for i,j in product(ind,repeat=2)))), 130):
            return False
    return True


def residual():
    # Relative norms of eta to the quadratic subfields.
    eta = lambda u,v: (u-1)*(v+1)/4-2
    assert eta(r,s)*eta(r,-s) == (1+r)/2
    assert eta(r,s)*eta(-r,s) == (3+s)/2
    assert eta(r,s)*eta(-r,-s) == 8-w
    for disc, ell in [(-7,3), (-7,5), (-7,13), (-15,13), (-32,5)]:
        assert pow(disc % ell, (ell-1)//2, ell) == ell-1
    # F_9 = F_3[i], i^2 = -1. Reduce the original equation at r=i, s=1.
    def red(h):
        a,b = h.a.a+5*h.b.b, h.a.b+h.b.a
        return tuple(t.numerator*pow(t.denominator,-1,3) % 3 for t in (a,b))
    def mul(x,y):
        return ((x[0]*y[0]-x[1]*y[1])%3,(x[0]*y[1]+x[1]*y[0])%3)
    assert red(c)==(2,0) and red(d)==(0,1)
    el = [H(a,b) for a,b in product(range(3),repeat=2)]
    assert 1+sum(mul(red(y),red(y))==red(x*(x*x+c*x+d)) for x,y in product(el,repeat=2))==12
    # Count the stable lines of F[3] on the special fibre at 61.
    assert 26**2 % 61 == 5 and 14**2 % 61 == 13
    a = (26*14*(2*26+14)-1)*31 % 61
    m = (a*a-64*(8+26*14)) % 61
    assert [x for x in range(61) if (3*x**4-8*a*x**3+6*m*x*x-m*m)%61==0]==[36]


def main():
    residual()
    E = flags(*map(H,comalada(65,w)[29]))
    F = flags(c,d)
    Ft = flags(c.theta(),d.theta())
    assert len(E)==len(F)==len(Ft)==10 and H(256) in E
    marks = E+F+Ft
    assert all(z not in marks[:i] for i,z in enumerate(marks))
    assert [z for z in marks if z==z.theta()]==E
    assert all(z.theta() in Ft for z in F)
    vals = [H(16)/z for z in marks]
    cnt = square = zeros = odd = extra = 0
    hyp, old = [], []
    for i,j,k in combinations_with_replacement(range(30),3):
        cnt += 1
        x,y,z = vals[i], vals[j], vals[k]
        t = (x+4)*(y+4)*(z+4)
        a, b = x+y+z+8, x*y*z
        if (z-x-y)**2 == x*y*(4+z):
            hyp.append((x,y,z))
        assert ((z-x-y)**2 == x*y*(4+z)) == (a*a==t)
        v = root(t)
        if v is None:
            continue
        assert v**2==t and v!=0
        square += 1
        for sign in (-1,1):
            lam = 16*(a+sign*v)/b
            if lam==0:
                zeros += 1
            elif not even(lam):
                odd += 1
            elif k < 10:
                assert lam == lam.theta()
                R = [4+lam*u for u in (x,y,z)]
                W = 8+lam*(a-8)-lam**2*b/16
                assert R[0]*R[1]*R[2] == W**2
                old.append((sorted((v.a.a,v.a.b) for v in R),W.a))
            else:
                assert i<j<k and any(u.theta() not in (x,y,z) for u in (x,y,z))
                extra += 1
    assert (cnt, square, zeros, odd, len(old), extra)==(4960,1896,2,3778,8,4)
    assert len(hyp)==2
    g = H(256*e)/M
    for u in [(g,g.theta(),H(256*e**3)),tuple(H(t.a.conjugate(),t.b.conjugate())
             for t in (g,g.theta(),H(256*e**3)))]:
        assert sum(all(x in t for x in u) for t in hyp)==1
    for a in (-130+16*w,-130-16*w,(-3+w)/2,(-3-w)/2):
        b = 4*a*a/(a+2)
        f = 4*(a-6)**2/(a+2)**2
        for R,W in [([a*a]*3,a**3),([b,b,f],8*a*a*(6-a)/(a+2)**2)]:
            assert old.count((sorted((v.a,v.b) for v in R),W))==1
    print("Three sets of ten parameters, 4960 triples and 1896 square products.")
    print("Two hyperelliptic triples, 3778 odd valuations, eight known choices and four excluded by the group action.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    main()
