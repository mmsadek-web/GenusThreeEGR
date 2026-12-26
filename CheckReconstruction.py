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


def check_65(w, rows, seeds, roots):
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

    # Rows 29,30,31,32 in Section 5 are E_5,E_6,E_7,E_8 of Theorem 2.
    def invariants(a, b):
        return 16*(a**2-3*b), -64*a**3+288*a*b

    assert 5*((5+w)/10)**2 == (9+w)/2
    for i, a, mu in [(30, -130+16*w, 116-72*w/5), (32, (-3+w)/2, 5-3*w/5)]:
        p, q = rows[i-1]
        assert rows[i] == (5*p, 25*q)
        u, v = invariants(*rows[i])
        assert invariants(-4*a*(a-2), -16*(a-2)**2*(a+1)) == (mu**4*u, mu**6*v)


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
        check_65(w, rows, seeds, roots)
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


def obstruction():
    # For discriminant class [-1], N(1+x^2)=t^2+(m-1)^2.
    expected = {3: {8: 2}, 6: {28: 7, 60: 15}, 9: {188: 47, 316: 79},
                12: {252: 7, 4092: 1023}}
    pairs = []
    for n, row in expected.items():
        found = {}
        for t in range(isqrt(2**n)+1):
            u = isqrt(2**n-t*t)
            if t*t+u*u != 2**n:
                continue
            for m in {1-u, 1+u}:
                D = t*t - 4*m
                assert D != 0
                if D > 0:
                    k = max(i for i in range(1, isqrt(D)+1) if D % (i*i) == 0)
                    found[D] = D//(k*k)
        assert row == found
        # d=1023. Take b >= 0 up to conjugacy, 2*b*sqrt(d) < 2^n.
        for b in range(isqrt(4**n//(4*1023))+1):
            a = isqrt(2**n + 1023*b*b)
            if a*a-1023*b*b == 2**n and (a-1)**2 > 1023*b*b:
                pairs.append((a, b))
    assert pairs == [(8, 0), (64, 0), (2048, 64)]
    w = Quad(1023, 0, 1)
    assert 1-(2048+64*w) == -(32+w)**2
    print("Class group obstruction checked, including d = 1023.")


def local_models():
    """The changes of variables of Sections 4 and 5."""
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

    # F_q is represented by polynomials in binary, with addition given by XOR.
    for q, modulus, count in [(2, 0b11, 0), (4, 0b111, 14), (8, 0b1011, 24)]:
        def mul(x, y):
            answer = 0
            while y:
                if y & 1:
                    answer ^= x
                x <<= 1
                y >>= 1
                if x >= q:
                    x ^= modulus
            return answer

        def sq(x):
            return mul(x, x)

        def phi(x, y, z):
            h = sq(x) ^ sq(y) ^ sq(z) ^ mul(x, y) ^ mul(y, z) ^ mul(z, x)
            return sq(h) ^ mul(mul(x, y), mul(z, x ^ y ^ z))

        assert sum(phi(*p) == 0 for p in points(q)) == count
    print("Both dyadic substitutions, D_a, the branch points and the counts for Phi passed.")


def arithmetic_65():
    """Algebraic identities for the elliptic quotients and the unit of H."""
    w = Quad(65, 0, 1)
    a, b = -130+16*w, (-3+w)/2
    assert (4*w-33).norm() == 49 and (8+w).norm() == -1

    def model(t):
        return -4*t*(t-2), -16*(t-2)**2*(t+1)

    def inv(p, q):
        return 16*(p*p-3*q), -64*p**3+288*p*q

    for t, c, root_j, norms in [(a, (524+65*w)/7, 257, [1, -256, 784]),
                                 (b, (7+w)/4, 17, [-16, -16, -4])]:
        assert [(t+k).norm() for k in [1, 2, -2]] == norms
        p, q = model(t)
        m, n = inv(p, q)
        assert (m*c**4, n*c**6) == (m.conjugate(), n.conjugate())
        assert m**3 == 16*q*q*(p*p-4*q)*root_j**3
    p, q = model(b)
    r = 72-8*w
    assert r*r+p*r+q == 0
    p, q = p+3*r, 3*r*r+2*p*r+q
    assert (p, q) == (130-14*w, 7296-896*w)
    assert (-2*p, p*p-4*q) == (-260+28*w, 456-56*w)
    i, j6 = inv(-2*p, p*p-4*q)
    h = (23-3*w)/2
    assert inv(*model(a)) == (i*h**4, j6*h**6)

    # Write eta = (sqrt(5)-1)(1+sqrt(13))/4-2 as p+q*sqrt(5) with p,q in K.
    p, q = (w-9)/4, (5-w)/20
    x, y = 1, 0
    for k in (9, 20, 7, -1):
        x, y = p*x+5*q*y+k, q*x+p*y
    assert (x, y) == (0, 0)
    assert 223**2 < 50000 < 224**2 and 360**2 < 130000 < 361**2
    signs = []
    for r, s in product((1, -1), repeat=2):
        # The extrema on each rectangle occur at its corners.
        values = [(r*x-100)*(100+s*y)-80000
                  for x, y in product((223, 224), (360, 361))]
        assert min(values) > 0 or max(values) < 0
        signs.append('+' if min(values) > 0 else '-')
    assert ''.join(signs) == '---+'
    span = {0}
    for v in (0b1111, 0b0011, 0b0101, 0b1110):
        span |= {v ^ x for x in span}
    assert len(span) == 16
    print("Elliptic quotient identities and unit signatures in H passed.")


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
    obstruction()
    print("All reconstruction checks passed.")
