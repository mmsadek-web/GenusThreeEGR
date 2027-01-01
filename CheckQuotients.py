#!/usr/bin/env python3
"""Arithmetic for Sections 4, 7 and 10 of Genus three curves with everywhere
good reduction over quadratic fields. Use Python 3.9+ with assertions enabled.

This script uses the rational arithmetic and the table of elliptic curves in
CheckReconstruction.py. The classification by Kagawa is an input. We compute
the edges of each diagram from the equations, without using the diagram.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from CheckReconstruction import Quad, comalada


w = Quad(65, 0, 1)
e = w + 8


@dataclass(frozen=True, eq=False)
class H:
    """a + b*r in K(r), with r^2=5 and K=Q(w)."""
    a: Quad
    b: Quad = 0

    def __post_init__(self):
        object.__setattr__(self, "a", w.coerce(self.a))
        object.__setattr__(self, "b", w.coerce(self.b))

    @staticmethod
    def cast(x):
        return x if isinstance(x, H) else H(x)

    def __eq__(self, x):
        x = self.cast(x)
        return self.a == x.a and self.b == x.b

    def __neg__(self):
        return H(-self.a, -self.b)

    def __add__(self, x):
        x = self.cast(x)
        return H(self.a+x.a, self.b+x.b)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-self.cast(x))

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        x = self.cast(x)
        return H(self.a*x.a + 5*self.b*x.b, self.a*x.b + self.b*x.a)

    __rmul__ = __mul__

    def theta(self):
        return H(self.a, -self.b)

    def __truediv__(self, x):
        x = self.cast(x)
        return self * x.theta() * (x.a**2-5*x.b**2).inverse()

    def __pow__(self, n):
        assert n >= 0
        z = H(1)
        for _ in range(n):
            z *= self
        return z


def units():
    # Lemma 4.4(i). If z and z+16 are units their norms agree.
    assert -1 % 7 not in {x**2 % 7 for x in range(7)}
    assert 16**2 - 4 == 36*7 and 16**2 + 4 == 4*65
    for z in (w-8, -w-8):
        assert z.norm() == (z+16).norm() == -1
    # Lemma 4.4(ii). Solve simultaneously for the two norms.
    retained = set()
    for i in (0, 4, 8):
        disc = set()
        for a, b in product((-1, 1), repeat=2):
            m, n = a*2**i, b*2**(8-i)
            t = n-m-1
            d = t*t-4*m
            disc.add(d)
            root = w.coerce(d).root()
            if root is None:
                continue
            for z in ((t+root)/2, (t-root)/2):
                if z.norm() == m and (z+1).norm() == n:
                    retained.add(z*(z+1)/16)
        assert disc == ({-63, 65, 1025} if i == 4 else {64512, 65540, 66560})
    assert retained == {w.coerce(1), e**3, -e**-3}
    assert (1+4*e**4).norm() == 266265 and (1-4*e**-2).norm() == -1015
    assert {v for v in retained if ((1+4*e*v)/5).root() is not None} == {1}
    print("The two norm equations and the choice v = 1 passed.")


def local_obstructions():
    # Proposition 4.5. A unit of norm -1 and the ordering of the two valuations.
    assert 3 not in {(x*x+y*y) % 4 for x, y in product(range(4), repeat=2)}
    assert {sign*x*x % 8 for sign in (-1, 1) for x in range(1, 8, 2)} == {1, 7}
    assert {((1+4*x)*(1+64*y)) % 8
            for x, y in product(range(1, 8, 2), repeat=2)} == {5}
    # Proposition 4.6. Bounds on the two norms and on the ordered units.
    for m, lower in [(63, 256), (65, 257)]:
        assert lower**2 < 255**2+16*m < (lower+1)**2
    error = Fraction(1, 4)+Fraction(1, 16)
    assert 2*error+error**2 < Fraction(3, 4)
    # At the two real places the bounds involve 2*sqrt(1+64q) and
    # sqrt(15)/2 + 1/t. Square only inequalities with positive sides.
    assert 4*65 > (14+2)**2
    assert Fraction(15, 4) < (3-Fraction(1, 14))**2
    assert 4*(1+64//2) > 3**2
    assert 4*129 > (20+2)**2
    assert Fraction(15, 4) < (2-Fraction(1, 20))**2
    print("The local obstructions and the real bounds in Propositions 4.5 and 4.6 passed.")


def surface():
    # Proposition 7.11. Verify the curve and the isogeny to its conjugate.
    for sign in (1, -1):
        r, s = H(0, 1), H(0, sign*w/5)
        W = H(sign*w)
        assert r**2 == 5 and s**2 == 13 and r*s == W
        D = 2*r+s
        P, A = (D-1)/2, (W*D-1)/2
        M = A**2-64*(8+W)
        assert M*M.theta()*(8+W)**2 == 1
        c, d = -2*A/P, M/P**2
        assert d*(c*c-4*d) != 0
        l, n = d-c**2/3, 2*c**3/27-c*d/3
        z = (25-27*r-17*s+3*W)/12
        v = (5+5*r-s-W)/4
        assert 3*z**4+6*l*z**2+12*n*z-l**2 == 0 and v*v.theta() == -3
        g, h = 2*(3*z**2+l), 4*(z**3+l*z+n)
        assert h != 0
        assert l-5*g == v**4*l.theta()
        assert n-7*(z*g+h) == v**6*n.theta()

        # Normalised Velu map X -> X + g/(X-z) + h/(X-z)^2, Y -> Y*dX'/dX.
        # After clearing (X-z)^6 the polynomial identity has degree at most 9.
        for x in range(10):
            u = x-z
            B = x*u**2 + g*u + h
            deriv = u**3-g*u-2*h
            assert (x**3+l*x+n)*deriv**2 == (B**3 + v**4*l.theta()*B*u**4
                                               + v**6*n.theta()*u**6)
    print("Both conjugate degree-three isogenies and the multiplier -3 passed.")
    for p, r, s, total, D in [(29, 11, 10, 36, -80), (61, 26, 14, 52, -144)]:
        assert r*r % p == 5 and s*s % p == 13
        w0, d0 = r*s % p, (2*r+s) % p
        P = (d0-1)*pow(2, -1, p) % p
        A = (w0*d0-1)*pow(2, -1, p) % p
        c = -2*A*pow(P, -1, p) % p
        d = (A*A-64*(8+w0))*pow(P, -2, p) % p
        assert d*(c*c-4*d) % p
        count = 1 + sum((y*y-x*(x*x+c*x+d)) % p == 0
                        for x, y in product(range(p), repeat=2))
        t = p+1-count
        assert count == total and t % p and t*t-4*p == D
        print(f"p = {p}, points = {count}, trace = {t}, discriminant = {D}.")


def inv(a, b):
    return 16*(a*a-3*b), -64*a**3+288*a*b


def iso(source, target):
    c4, c6 = source
    d4, d6 = target
    assert c4*c6*d4*d6 != 0
    u2 = (d6/c6)/(d4/c4)
    return u2.root() is not None and u2**2 == d4/c4 and u2**3 == d6/c6


def diagrams():
    # Lemma 10.1. Compute the rational 2-isogenies from each listed model.
    rows = comalada(65, w)
    assert set(rows) == set(range(29, 41))
    graph = {i: set() for i in rows}
    for i, (a, b) in rows.items():
        roots = [w.coerce(0)]
        disc = (a*a-4*b).root()
        if disc is not None:
            roots.extend([(-a+disc)/2, (-a-disc)/2])
        for t in roots:
            assert t*(t*t+a*t+b) == 0
            A, B = a+3*t, b+2*a*t+3*t*t
            quotient = inv(-2*A, A*A-4*B)
            targets = [j for j, row in rows.items() if iso(quotient, inv(*row))]
            assert len(targets) == 1 and targets[0] != i
            graph[i].add(targets[0])
    assert all(i in graph[j] for i in rows for j in graph[i])
    for center, other, left, right in ((29, 31, {37, 38}, {35, 36}),
                                        (30, 32, {39, 40}, {33, 34})):
        component = left | right | {center, other}
        assert graph[center] == left | {other}
        assert graph[other] == right | {center}
        assert all(len(graph[i]) == 1 for i in left | right)
        for i in component:
            seen = {i}
            for _ in range(3):
                seen |= {j for k in seen for j in graph[k]}
            assert seen == component
        print(f"Central edge {center}--{other}, leaves {sorted(left)} and {sorted(right)}.")
    for t in (-1, 1):
        assert all((x*x-t*x+2) % 3 for x in range(3))
    # Proposition 10.2. Check the kernel and the degrees left by the Gram matrix.
    ker = {(x, y) for x, y in product(range(3), repeat=2)
           if (2*x-y) % 3 == (2*y-x) % 3 == 0}
    assert ker == {(x, -x % 3) for x in range(3)}
    # The two coordinate projections cannot vanish by the degree test.
    norm_diff = 2 + 2 - 2*(-1)
    assert norm_diff == 6 and all(n % 9 for n in (3,norm_diff))
    assert (3*len(ker))**2 == 81
    assert {n: (3*n+6)//9 for n in (1, 2, 4, 8) if (3*n+6) % 9 == 0} == {1: 1, 4: 2}
    print("Both diagrams, the mod 3 test and the degree calculation passed.")


if __name__ == "__main__":
    units()
    local_obstructions()
    surface()
    diagrams()
