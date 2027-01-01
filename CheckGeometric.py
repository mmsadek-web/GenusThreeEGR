#!/usr/bin/env python3
"""Sections 9 and 10. Keep CheckQuotients.py and CheckReconstruction.py alongside.

The inputs from the paper are the two H-isogeny classes, the unique odd
edge F -> theta(F), and the equations of E and F. Here we work with
actual Weierstrass equations. CheckGeometric.m instead works on the
parameters and uses prime ideal factorisation.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm

from CheckQuotients import H, e, w
from CheckReconstruction import comalada, all_roots, square_away_from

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


def descent():
    """Count the rational points of the reduction of B_1 by descent.

    The four elements of F_4 are represented by 0, 1, a, a+1 where
    a^2 = a+1. Addition is XOR. At the two primes p is a or a+1.
    """
    def mul(x, y):
        return ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))[x][y]
    def sq(x):
        return mul(x, x)
    for p in (2, 3):
        affine = []
        for R, Z in product(range(4), repeat=2):
            S = sq(R)
            L = mul(p, sq(R)^R)
            Lp = mul(sq(p), sq(S)^S)
            if L == Lp and (sq(Z)^mul(L,Z)^1) == 0 and Z == (sq(Z)^L):
                affine.append((R,S,Z))
        assert affine == [(0,0,1), (1,1,1)]
        # Above the unique point at infinity, z=Z/L satisfies z^2+z=0.
        assert all((sq(z)^1) != z for z in (0,1))
        assert 3-len(affine) == 1
    print("The descent of B_1 gives two points at each prime above two.")


def residual():
    # Relative norms of eta to the quadratic subfields.
    eta = lambda u,v: (u-1)*(v+1)/4-2
    assert eta(r,s)*eta(r,-s) == (1+r)/2
    assert eta(r,s)*eta(-r,s) == (3+s)/2
    assert eta(r,s)*eta(-r,-s) == 8-w
    for u, m in [((1+r)/2, 1), ((3+s)/2, 3), (H(8-w), 16)]:
        assert u**2-1 == m*u
    assert (8-w).norm() == -1  # Absolute norm of eta, Lemma 2.3.
    # At norm four the trace is odd. The degree-three isogeny requires
    # Frobenius to have an eigenvalue modulo 3.
    traces = [t for t in range(-3,4,2)
              if any((x*x-t*x+4) % 3 == 0 for x in (1,2))]
    assert traces == [-1,1]
    for t in traces:
        assert t*t-16 == -15
        points16 = 17-(t*t-8)
        assert points16 == 24 and points16 % 9 != 0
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
    print("Relative norms and Frobenius checks passed, with 12 points over F_9 and 24 over F_16.")


def geometric_cases():
    # Proposition 10.3. Invariant monomials for diag(1,zeta,zeta^2).
    monomials = {(4-j-k, j, k) for j in range(5) for k in range(5-j)
                 if (j+2*k) % 3 == 0}
    assert monomials == {(4,0,0), (2,1,1), (0,2,2), (1,3,0), (1,0,3)}
    # Lemma 10.4. Eight branch points with at most two fixed points.
    assert {n for n in range(3, 9) if 8 % n <= 2} == {3,4,6,7,8}
    # Proposition 10.5. After multiplication by (vw)^2 these identities
    # have degree at most four in each variable, so a 5 by 5 grid suffices.
    for v, w0 in product(map(Fraction, range(1, 6)), repeat=2):
        x, y, z = w0+1/w0, v+1/v, v/w0+w0/v
        assert x*x+y*y+z*z-x*y*z == 4
        a, b, c0 = x-2, y-2, z-2
        assert (a+b+c0)**2-4*(a*b+b*c0+c0*a) == a*b*c0
        assert v*w0+1/(v*w0)-z == (v-1/v)*(w0-1/w0)
    print("The monomials, orbit lengths and cross-ratio identities of Section 10 passed.")


def main():
    descent()
    residual()
    geometric_cases()
    # Start with the actual E=E_{a_2}. One of its markings has b=1/16.
    a = (-3+w)/2
    p, q = -4*a*(a-2), -16*(a-2)**2*(a+1)
    E = flags(H(p), H(q))
    assert H(Fraction(1,16)) in E
    assert c*c/d-4 == H(256*e)/M
    F = flags(c,d)
    Ft = flags(c.theta(),d.theta())
    assert len(E)==len(F)==len(Ft)==10 and H(256) in E
    marks = E+F+Ft
    assert all(z not in marks[:i] for i,z in enumerate(marks))
    assert [z for z in marks if z==z.theta()]==E
    assert all(z.theta() in Ft for z in F)
    marked = {b for a0,b0 in comalada(65,w).values()
              for b in all_roots(a0*a0/b0-4)}
    assert {z.a for z in E} == marked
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
