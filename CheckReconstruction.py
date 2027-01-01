#!/usr/bin/env python3
"""Exact checks for the local models, elliptic quotients and Theorem C.

Run python3 CheckReconstruction.py with Python 3.9 or later, standard library.
The completeness of the elliptic curve list is an input from S. Comalada,
Pacific J. Math. 144 (1990), Section 5. We use its coefficient columns.
No floating point arithmetic, height cutoff or factorisation oracle is used.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, lcm

if not __debug__:
    raise SystemExit("Run without -O so that the assertions are executed.")


def rational_root(x):
    x = F(x)
    if x >= 0:
        y = F(isqrt(x.numerator), isqrt(x.denominator))
        if y*y == x:
            return y
    return None


@dataclass(frozen=True, eq=False)
class Quad:
    """a + b sqrt(d), with rational coefficients and squarefree d > 1."""
    d: int
    a: F
    b: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, 'a', F(self.a))
        object.__setattr__(self, 'b', F(self.b))

    def coerce(self, other):
        if isinstance(other, Quad):
            assert self.d == other.d
            return other
        return Quad(self.d, other)

    def __eq__(self, other):
        if isinstance(other, Quad):
            return ((self.d == other.d or self.b == 0) and
                    self.a == other.a and self.b == other.b)
        return self.b == 0 and self.a == other

    def __hash__(self):
        return hash((self.d, self.a, self.b)) if self.b else hash(self.a)

    def __add__(self, other):
        z = self.coerce(other)
        return Quad(self.d, self.a + z.a, self.b + z.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(self.d, -self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        z = self.coerce(other)
        return Quad(self.d, self.a*z.a + self.d*self.b*z.b,
                    self.a*z.b + self.b*z.a)

    __rmul__ = __mul__

    def conjugate(self):
        return Quad(self.d, self.a, -self.b)

    def norm(self):
        return self.a**2 - self.d*self.b**2

    def inverse(self):
        n = self.norm()
        return Quad(self.d, self.a/n, -self.b/n)

    def __truediv__(self, other):
        return self * self.coerce(other).inverse()

    def __rtruediv__(self, other):
        return self.inverse() * other

    def __pow__(self, n):
        if n < 0:
            return self.inverse()**(-n)
        ans = Quad(self.d, 1)
        for _ in range(n):
            ans *= self
        return ans

    def root(self):
        """Find a square root in Q(sqrt(d)), or return None if none exists."""
        if not self.b:
            r = rational_root(self.a)
            if r is not None:
                return Quad(self.d, r)
            r = rational_root(self.a/self.d)
            return Quad(self.d, 0, r) if r is not None else None
        # If self = (x+y sqrt(d))^2, then 2xy=b and 2x^2=a +/- sqrt(N).
        n = rational_root(self.norm())
        if n is not None:
            for value in (n, -n):
                x = rational_root((self.a + value)/2)
                if x:
                    z = Quad(self.d, x, self.b/(2*x))
                    assert z*z == self
                    return z
        return None


def square_away_from(x, m):
    """Is v_p(x) even at every rational prime p not dividing m?"""
    assert x != 0
    n = abs(x.numerator) * x.denominator
    while (g := gcd(n, m)) > 1:
        n //= g
    return isqrt(n)**2 == n


def even_at_odd_primes(x):
    """Parity of all odd prime ideal valuations of x, including denominators.

    For an odd prime p the basis (1,sqrt(d)) is integral and maximal locally.
    At ramified p, the valuation of x is v_p(N(x)). At inert p, it is the
    valuation of the rational content of x. At split p, the two valuations
    have sum v_p(N(x)) and minimum v_p(content). These are sufficient tests.
    """
    den = lcm(x.a.denominator, x.b.denominator)
    content = F(gcd(int(x.a*den), int(x.b*den)), den)
    return (square_away_from(x.norm(), 2) and
            square_away_from(content, 2*x.d))


def comalada(d, w):
    """The numbered rows (A,B) for y^2=x(x^2+Ax+B) in Comalada, Section 5."""
    e = {6: 5+2*w, 7: 8+3*w, 14: 15+4*w, 22: 197+42*w, 38: 37+6*w,
         41: 32+5*w, 65: 8+w, 77: (9+w)/2, 86: 10405+1122*w}[d]
    assert abs(e.norm()) == 1
    rows = {
        6: {1: (-2*(e-1), 4*e), 3: (-14*(e-1), 4/e), 5: (14*(e-1)*e, 4*e)},
        7: {7: (-1-2*e**2, 16*e**3), 9: (2+4*e**2, 1), 11: (-2-4*e**2, 1),
            13: (8*e-1, 16*e**2), 14: (1-8*e, 16*e**2)},
        14: {15: (-3*(e-1)/2, 16*e), 17: (3*(e-1), -e)},
        22: {19: (-2*(e-1)/7, 4*e)},
        38: {21: (2*(e-1)/3, 4*e)},
        41: {23: ((3*e-1)/2, e*(e-1)/2), 25: ((e+43)/10, (e+1)/2),
             27: (-2*e**2, e**2)},
        65: {29: (2*e**2-1, 16*e**3), 30: (10*e**2-5, 400*e**3),
             31: (8*e+1, 16*e**2), 32: (40*e+5, 400*e**2),
             33: ((e+3)/2, (e+1)**2/4), 35: (5*(e+3)/2, 25*(e+1)**2/4),
             37: (-2*(2*e**2-1), 1), 39: (-10*(2*e**2-1), 25)},
        77: {41: (3*(e**3-1)/10, 16*e**3), 43: (-3*(e**3-1)/5, -e**3)},
        86: {45: (2*(e-1)/51, 4*e)}
    }[d]
    for i, (a, b) in list(rows.items()):
        if i % 2 and i+1 not in rows:
            rows[i+1] = (a.conjugate(), w.coerce(b).conjugate())
    return rows


def j_values(d, w):
    e = 8+w
    values = {
        6: [20**3, 188837384000+77092288000*w],
        7: [-15**3, 255**3, 137458661985000+51954490735875*w],
        14: [-15**3, 255**3], 77: [-15**3, 255**3],
        22: [20**3], 38: [20**3], 86: [20**3],
        41: [157216+24565*w, 132353+20400*w, 34382807776+5369692165*w],
        65: [17**3, 257**3, 7216+833*w, (256*e**2+1/e)**3]
    }[d]
    return set(values) | {w.coerce(x).conjugate() for x in values}


def j(s):
    return 256*(1+s)**3/s


def all_roots(s):
    # Given one root s, the others have sum -3-s and product -1/s.
    total = -3-s
    disc_root = (total**2 + 4/s).root()
    if disc_root is None:
        return {s}
    roots = {s, (total-disc_root)/2, (total+disc_root)/2}
    assert len(roots) == 3
    return roots


def check_65(w, seeds, roots):
    e = 8+w
    assert j(seeds[33]) == j(seeds[35]) == (16-w)**3 == 7216-833*w
    assert j(seeds[34]) == j(seeds[36]) == (16+w)**3
    assert all_roots(seeds[31]) == {F(1,16), (-49+17*w)/32, (-49-17*w)/32}
    assert all_roots(seeds[29]) == {256, (-2072+257*w)/16, (-2072-257*w)/16}
    others = [(49+17*w)/32, (49-17*w)/32, 256*e**3, -256/e**3]
    assert [j(s) for s in others] == [7216+833*w, 7216-833*w,
                                      (256*e**2+1/e)**3, (256/e**2-e)**3]
    assert all(s in roots and all_roots(s) == {s} for s in others)
    assert [(4+16/s).norm() for s in others] == [F(-49,4)]*2 + [F(-261121,256)]*2

    # Proposition 8.5. The two rational markings over an imaginary field
    # give the same nontrivial square class, namely 65.
    for b, factor in ((F(1,16), 2), (F(256), F(1,4))):
        assert 4+16/b == 65*factor**2


def invariant(p, q, r, w):
    # Canonical up to permutation, retaining repetitions.
    return frozenset(Counter([p, q, r]).items()), w


def models(w):
    u = (9+w)/2
    expected = []
    for a in [-130+16*w, -130-16*w, (-3+w)/2, (-3-w)/2]:
        for A, B, C, x, y, z in [(w.coerce(1), 1, 1, a, a, a),
                                 (a+2, (a+2)*u**2, 16, 8*a*u, 8*a, (12-2*a)*u)]:
            expected.append(invariant(x*x/(B*C), y*y/(A*C), z*z/(A*B), x*y*z/(A*B*C)))
        assert expected[-2] == invariant(a*a, a*a, a*a, a**3)
        v = 4*a*a/(a+2)
        assert expected[-1] == invariant(v, v, 4*(a-6)**2/(a+2)**2, 8*a*a*(6-a)/(a+2)**2)
    assert len(set(expected)) == 8
    return Counter(expected)


def reconstruct(d, expected):
    w = Quad(d, 0, 1)
    rows = comalada(d, w)
    seeds = {i: a*a/b-4 for i, (a, b) in rows.items()}
    assert {j(s) for s in seeds.values()} == j_values(d, w)
    roots = {r for s in seeds.values() for r in all_roots(s)}
    assert {j(s) for s in roots} == j_values(d, w)
    assert all(s != 0 and s != -4 for s in roots)
    if d == 65:
        check_65(w, seeds, roots)
    triples = choices = zeros = 0
    survivors = []
    for x, y, z in combinations_with_replacement([16/s for s in roots], 3):
        triples += 1
        h = ((x+4)*(y+4)*(z+4)).root()
        if h is None:
            continue
        e1, e2, e3 = x+y+z, x*y+x*z+y*z, x*y*z
        for sign in [-1, 1]:
            choices += 1
            lam = 16*(8+e1+sign*h)/e3
            assert (e3*lam)**2/256 - e3*(1+e1/8)*lam + e1**2-4*e2-e3 == 0
            p, q, r = (4+lam*t for t in (x, y, z))
            W = 8+lam*e1-lam**2*e3/16
            assert W**2 == p*q*r
            assert 8+2*W-2*(p+q+r) == -(lam**2)*e3/8
            if lam == 0:
                zeros += 1
                assert d == 41 and (p, q, r, W) == (4, 4, 4, 8)
            elif even_at_odd_primes(lam):
                assert W != 0
                survivors.append(invariant(p, q, r, W))
    result = len(roots), choices, zeros, len(survivors)
    assert result == expected, (d, result, expected)
    if d == 65:
        assert triples == 220 and Counter(survivors) == models(w)
    print(f"{d:3} {len(roots):6} {triples:8} {choices:8} {zeros:6} {len(survivors):9}")
    return set(rows)


def local_models():
    """The changes of variables of Sections 6 and 7."""
    def S(x, y, z):
        return x*x*y*y + y*y*z*z + z*z*x*x

    def quartic(a, x, y, z):
        return x**4 + y**4 + z**4 + a*S(x, y, z)

    # Polynomial identities by interpolation. Each variable has degree at
    # most four except the parameter t, which occurs only to the first power.
    for x, y, z in product(range(5), repeat=3):
        L = x+y+z
        P = 2*x*(y+z)-y*y-y*z-z*z
        T = (2*x-y-z)*y*z
        U, V, W = 2*x-L, 2*y-L, 2*z-L
        for t in (0, 1):
            psi1 = x**4 - x*x*P + x*T + t*(P*P-4*x*T)
            psi2 = S(x, y, z) - x*y*z*L + t*S(U, V, W)
            assert quartic(16*t-2, 2*x-y-z, y, z) == 16*psi1
            assert quartic(16*t-1, U, V, W) == 16*psi2
            for v in range(5):
                u = v*v
                D = ((t+2)*(x**4+u*u*y**4) + (12-2*t)*u*x*x*y*y
                     + 8*t*(x*x+u*y*y)*z*z + 16*z**4)
                assert quartic(t, x+v*y, x-v*y, 2*z) == D

    # Branch points on Q=S=0 over F_7.
    def points(q):
        yield from ((x, y, 1) for x, y in product(range(q), repeat=2))
        yield from ((x, 1, 0) for x in range(q))
        yield (1, 0, 0)

    branch = [(x, y, z) for x, y, z in points(7)
              if (x*x+y*y+z*z) % 7 == 0 and S(x, y, z) % 7 == 0]
    assert len(branch) == 8 and {x*x*pow(y, -2, 7) % 7 for x, y, z in branch} == {2, 4}

    # The common zeros of the three partials are the seven binary points.
    # The correction terms in the two reductions have zero gradient.
    binary = list(points(2))
    assert len(binary) == 7
    n2 = 0
    for x, y, z in binary:
        L = x+y+z
        phi = quartic(1,x,y,z) + x*y*z*L
        assert phi % 2 == 1
        n2 += (phi % 2 == 0)
        assert all(d % 2 == 0 for d in (y*z*(y+z), x*z*(x+z), x*y*(x+y)))
        for form in ((y*y+y*z+z*z)**2, L**4):
            # Constant and linear coefficient of Phi + (t-1)*form.
            assert ((phi-form) % 2, form % 2) in ((1,0),(0,1))
    assert n2 == 0
    trace = (3-n2)//3
    assert trace == 1 and trace**2-4 == -3
    assert 5-3*(trace**2-4) == 14 > 2*(4+1)  # Corollary 7.10.
    print("Both dyadic substitutions, D_a, the branch points and Phi over F_2 passed.")


def arithmetic_65():
    """Norms and j-invariants of the two parameters and their conjugates."""
    w = Quad(65, 0, 1)
    e, u = 8+w, (9+w)/2
    a, b = -130+16*w, (-3+w)/2
    assert (4*w-33).norm() == 49 and e.norm() == -1 and u.norm() == 4
    assert a+1 == -e**-2 and a+2 == 16/e and a-2 == 4*(4*w-33)
    assert b+2 == u-4
    for t, j0, norms in [(a, 257**3, [1,-256,784]), (b, 17**3, [-16,-16,-4])]:
        assert [(t+k).norm() for k in [1, 2, -2]] == norms
        for v in (t, t.conjugate()):
            p, q = -4*v*(v-2), -16*(v-2)**2*(v+1)
            delta = 16*q*q*(p*p-4*q)
            assert delta == 2**16*(v-2)**6*(v+1)**2*(v+2)**2
            assert (16*(p*p-3*q))**3 == delta*j0
    print("Norms, discriminants and j-invariants of the four parameters passed.")


def identities():
    # Each variable occurs to degree at most two in the first identity.
    for A, B, C, x, y, z in product(range(3), repeat=6):
        det = 8*A*B*C + 2*x*y*z - 2*(A*x*x+B*y*y+C*z*z)
        assert (2*y*z-4*A*x)**2 - 4*(z*z-4*A*B)*(y*y-4*A*C) == -8*A*det
    # In W^2-PQR, the degrees of lambda and the r_i are <= 4 and <= 2.
    for lam, x, y, z in product(range(5), range(3), range(3), range(3)):
        e1, e2, e3 = x+y+z, x*y+x*z+y*z, x*y*z
        W = 8+lam*e1-F(lam**2*e3, 16)
        L = F((e3*lam)**2, 256) - e3*(1+F(e1, 8))*lam + e1**2-4*e2-e3
        assert W**2-(4+lam*x)*(4+lam*y)*(4+lam*z) == lam**2*L
    print("The determinant identity and reconstruction quadratic passed.")


if __name__ == '__main__':
    local_models()
    arithmetic_65()
    identities()
    counts = {6: (3, 0, 0, 0), 7: (6, 44, 0, 0), 14: (2, 0, 0, 0),
              22: (1, 0, 0, 0), 38: (1, 0, 0, 0), 41: (10, 184, 2, 0),
              65: (10, 184, 0, 8), 77: (2, 0, 0, 0), 86: (1, 0, 0, 0)}
    print("  d  roots  triples  choices  zeros  retained")
    numbers = set()
    for field, totals in counts.items():
        numbers.update(reconstruct(field, totals))
    assert numbers == set(range(1, 47))
    print("All reconstruction checks passed.")
