#!/usr/bin/env python3
"""Appendix B of the paper by Mohammad Sadek.

Run with Python 3.9 or later. No third-party packages or databases are used.
The assertions check the finite parts of the argument in the paper.
"""

from math import gcd, isqrt, lcm
from itertools import product
from functools import lru_cache


def squarefree(d):
    return d != 0 and all(d % (n * n) for n in range(2, isqrt(abs(d)) + 1))


def discriminant(d):
    return d if d % 4 == 1 else 4 * d


def fundamental(D):
    if D in (0, 1):
        return False
    d = D if D % 4 else D // 4
    return squarefree(d) and D == discriminant(d)


def symbol(D, p):
    """The Kronecker symbol at a rational prime."""
    if D % p == 0:
        return 0
    if p == 2:
        return 1 if D % 8 == 1 else -1
    return 1 if pow(D, (p - 1) // 2, p) == 1 else -1


@lru_cache(None)
def check_real(D):
    """The class group has exponent at most two for positive D < 100.

    Minkowski gives the bound sqrt(D)/2. Inert prime ideals are principal
    and ramified prime ideals have principal squares. For a split p, find
    an integer of absolute norm p or p^2 not divisible by p. Its principal
    ideal is a prime above p or the square of such a prime.
    """
    assert 1 < D < 100 and fundamental(D)
    d = D if D % 4 else D // 4
    for p in (2, 3):  # sqrt(D)/2 < 5
        if 4 * p * p > D or symbol(D, p) != 1:
            continue
        # a+b*w, where w=(1+sqrt(d))/2 for odd D and w=sqrt(d) otherwise
        t, n = (1, (1 - d) // 4) if D == d else (0, -d)
        assert any(abs(a*a + t*a*b + n*b*b) in (p, p*p)
                   and (a % p or b % p)
                   for a in range(-20, 21) for b in range(1, 8)), (D, p)


@lru_cache(None)
def h_imag(D):
    """Count primitive reduced positive definite forms of discriminant D."""
    assert D < 0 and fundamental(D)
    h = 0
    for a in range(1, isqrt((-D) // 3) + 1):
        for b in range(-a + 1, a + 1):
            c, r = divmod(b*b - D, 4*a)
            if r or c < a or (a == c and b < 0):
                continue
            assert gcd(gcd(a, b), c) == 1
            h += 1
    return h


def fields():
    """Find the factors D1 for which 3 divides h(D1)."""
    result = []
    for d in range(2, 100):
        if not squarefree(d):
            continue
        D = discriminant(d)
        # In the cyclic cubic case an even D is excluded at 2 in the paper.
        if D < 100:
            check_real(D)
        for D1 in range(-D, D + 1):
            if not fundamental(D1) or D % D1:
                continue
            D2 = D // D1
            if not fundamental(D2):
                continue
            assert gcd(D1, D2) == 1
            if D1 > 0:
                check_real(D1)
            elif h_imag(D1) % 3 == 0:
                assert h_imag(D1) % 9 and h_imag(D2) % 3
                result.append((d, -D1))
    return sorted(result)


# T = Q(x), x^3 + a*x^2 + b*x + c = 0. The keys are -disc(T).
CUBICS = {
    23: (-1, 0, 1), 31: (-1, 0, -1), 59: (0, 2, -1),
    83: (-1, 1, -2), 87: (-1, 2, 1), 104: (0, -1, -2), 116: (-1, 0, -2)
}

# The fundamental unit greater than one is (X + Y*sqrt(d))/2.
UNITS = {
    23: (48, 10), 31: (3040, 546), 46: (48670, 7176), 59: (1060, 138),
    62: (126, 16), 69: (25, 3), 78: (106, 12), 83: (164, 18),
    87: (56, 6), 93: (29, 3)
}


def check_unit(d):
    X, Y = UNITS[d]
    assert X > 0 and Y > 0 and X*X - d*Y*Y == 4
    assert d % 4 == 1 or (X % 2 == Y % 2 == 0)
    # Some p = 3 mod 4 divides d, excluding units of norm -1.
    assert any(p % 4 == 3 for p in prime_divisors(d))
    assert symbol(discriminant(d), 2) != 1  # just one prime above 2
    for y in range(1, Y):
        # In the even discriminant case only even y are integral.
        if d % 4 != 1 and y % 2:
            continue
        n = d*y*y + 4
        assert isqrt(n)**2 != n


def value(k, x):
    a, b, c = CUBICS[k]
    return x**3 + a*x*x + b*x + c


def roots(k, p):
    return [x for x in range(p) if value(k, x) % p == 0]


def simple_root(k, p):
    """At a prime dividing disc(T), check the factorisation (X-i)(X-j)^2."""
    a, b, _ = CUBICS[k]
    rr = roots(k, p)
    assert len(rr) == 2
    linear = [i for i in rr if (3*i*i + 2*a*i + b) % p]
    assert len(linear) == 1
    return linear[0]


def check_cubic(k):
    a, b, c = CUBICS[k]
    assert a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c == -k
    assert fundamental(-k)
    assert all(value(k, x) for x in range(-abs(c), abs(c) + 1))
    for p in prime_divisors(k):
        simple_root(k, p)
    # Minkowski gives 8*sqrt(k)/(9*pi) < 400*sqrt(k)/1413 < 4.
    # Every prime ideal in the bound has degree one. Find a generator x-j.
    assert 400**2*k < (4*1413)**2
    for p in (2, 3):
        if (p*1413)**2 > 400**2*k:
            continue
        for r in roots(k, p):
            assert any(abs(value(k, j)) == p and (j-r) % p == 0
                       for j in range(-3, 4)), (k, p, r)


def prime_divisors(n):
    n = abs(n)
    return [p for p in range(2, n+1)
            if n % p == 0 and all(p % j for j in range(2, isqrt(p)+1))]


def alpha_norm(k, m):
    """Norm of m+x^2, by evaluating f at the roots of X^2+m."""
    a, b, c = CUBICS[k]
    return (c-a*m)**2 + m*(b-m)**2


def check_ambiguous(d, k):
    """Verify splitting and unit data for the ambiguous class number formula."""
    D = discriminant(d)
    D2 = -D // k
    assert len(prime_divisors(D2)) == 1
    p, = prime_divisors(D2)
    r = roots(k, p)
    # At p the cubic is unramified, of type (3) or (1,2).
    assert len(r) == int(d in (59, 83, 93))
    # The other ramified primes each contribute one prime of T to M/T.
    # An odd residue degree at a prime congruent to 3 mod 4 excludes -1.
    assert any(q % 4 == 3 for q in prime_divisors(D))
    if d in (59, 93):
        # An independent norm obstruction from a norm-one unit of T.
        assert k % 4 == 3 and k in (59, 31)
        i = simple_root(k, k)
        unit = 2 + i*i if d == 59 else i
        assert symbol(unit, k) == 1 and symbol(-1, k) == -1
        if d == 59:
            assert p == 2 and D2 == -4 and alpha_norm(k, 2) == 1
            assert r == [1] and (2 + r[0]**2) % 4 == 3
            residues = {(a*a-d*b*b) % 4 for a, b in product(range(4), repeat=2)}
            assert residues & {1, 3} == {1}
        else:
            assert p == 3 and D2 == -3 and -CUBICS[k][2] == 1 and r == [2]
    if d == 83:
        # At the degree-one prime, 1+x^2 = 5 mod 8.
        assert k == 83 and D2 == -4 and d % 8 == 3
        assert alpha_norm(k, 1) == 1 and r == [0]
        assert [i for i in range(4) if value(k, i) % 4 == 0] == [2]
        # Modulo 4, f = (X-2)(X^2+X+3). In the quadratic factor,
        # 1+X^2 = -X^4, so -(1+x^2) is a square modulo 4.
        assert all((a-b) % 4 == 0 for a, b in zip(CUBICS[k], (-1, 1, -6)))
        # Coefficients in ascending order. Reduce 1+X^2+X^4 modulo X^2+X+3.
        coeff = [1, 0, 1, 0, 1]
        for j in (4, 3, 2):
            a = coeff[j]
            coeff[j-1] -= a
            coeff[j-2] -= 3*a
        assert coeff[0] % 4 == coeff[1] % 4 == 0


def frobenius(d, k, p):
    """Return the order of Frobenius of M/L at primes over p."""
    D = discriminant(d)
    if k % p == 0:
        # Inertia in the cubic closure is a transposition. Its centraliser
        # has order two. The quadratic resolvent over L fixes the type.
        return {1: 1, -1: 2}[symbol(-D // k, p)]
    order = {0: 3, 1: 2, 3: 1}[len(roots(k, p))]
    f = 2 if symbol(D, p) == -1 else 1
    return order // gcd(order, f)


class Order:
    """Arithmetic in O_L/(m), as pairs in the integral basis 1,w."""

    def __init__(self, d, m):
        self.m = m
        self.tr, self.n = (1, (1-d)//4) if d % 4 == 1 else (0, -d)

    def mul(self, x, y):
        a, b = x
        c, e = y
        return ((a*c - self.n*b*e) % self.m,
                (a*e + b*c + self.tr*b*e) % self.m)

    def add(self, x, y):
        return ((x[0]+y[0]) % self.m, (x[1]+y[1]) % self.m)

    def scale(self, x, c):
        return (c*x[0] % self.m, c*x[1] % self.m)

    def powers(self, d):
        X, Y = UNITS[d]
        eps = ((X-Y)//2, Y) if self.tr else (X//2, Y//2)
        powers = [(1, 0)]
        while True:
            z = self.mul(powers[-1], eps)
            if z == (1, 0):
                return powers
            assert len(powers) < self.m**2
            powers.append(z)


def compatible(R, p, order, z, t, u):
    """Test X^3-2zX^2+tX-u at all primes of L above p.

    Repeated roots are allowed away from two. In that case two distinct
    residues allow orders 1 and 2, and a triple root allows all orders.
    """
    residues = [a for a in range(p) if (a*a - R.tr*a + R.n) % p == 0]
    if not residues:
        # Inert, so O_L/(p) is itself the residue field.
        test = (lambda a: (a[0] % p, a[1] % p),)
        domain = tuple(product(range(p), repeat=2))
    else:
        # A single linear root if ramified and two roots if split.
        test = tuple(lambda a, r=r: ((a[0]+a[1]*r) % p, 0) for r in residues)
        domain = tuple((a, 0) for a in range(p))
    for reduce in test:
        b, c, e = reduce(R.scale(z, -2)), reduce(t), reduce(R.scale(u, -1))
        count, multiple = 0, False
        for x in domain:
            y = R.add(x, b)
            h = R.add(R.mul(x, y), c)
            if R.add(R.mul(x, h), e) == (0, 0):
                count += 1
                if R.add(h, R.mul(x, R.add(x, y))) == (0, 0):
                    multiple = True
        if multiple:
            if p == 2 or (count == 2 and order == 3):
                return False
        elif {0: 3, 1: 2, 3: 1}[count] != order:
            return False
    return True


def local(d, k, p, B, sign_w, sign_u):
    # For B=16, t contains (w-1)/16, so at two enumerate units mod 32
    # first and only then reduce coefficients modulo the residue primes.
    R = Order(d, 32 if p == 2 else p)
    field = Order(d, p)
    powers = R.powers(d)
    order = frobenius(d, k, p)
    allowed = set()
    for i, a in enumerate(powers):
        w, inv = R.scale(a, sign_w), R.scale(powers[-i], sign_w)
        z = R.scale(w, B)
        if B == 16:
            if p == 2:
                if w[0] % 16 != 1 or w[1] % 16:
                    continue
                r = ((w[0]-1)//16, w[1]//16)
            else:
                r = R.scale(R.add(w, (-1, 0)), pow(16, -1, p))
        else:
            r = R.add(w, (-16, 0))
        coefficient = R.mul(r, R.mul(inv, inv))
        for j, h in enumerate(powers):
            u = R.scale(h, sign_u)
            t = R.add(R.mul(z, z), R.mul(u, coefficient))
            if compatible(field, p, order, z, t, u):
                allowed.add((i, j))
    return len(powers), allowed


# For each pair (d, -D1) only the indicated primes are used.
# Detect a contradiction by trying all exponents modulo their common period.
TESTS = {
    (23, 23): (2, 5, 7, 13, 17, 19),
    (31, 31): (2,),
    (46, 23): (2,),
    (59, 59): (17,),
    (62, 31): (2,),
    (69, 23): (2, 7, 13),
    (78,104): (2, 13),
    (83, 83): (5, 11),
    (87, 87): (5, 11),
    (87,116): (3, 5, 11, 19),
    (93, 31): (2, 7, 19),
}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    candidates = fields()
    assert candidates == sorted(TESTS)
    periods = (36, 4, 8, 8, 4, 24, 208, 3, 6, 6, 72)  # final column of the table
    assert len(candidates) == len(periods)
    for (d, k), expected in zip(candidates, periods):
        check_unit(d)
        check_cubic(k)
        check_ambiguous(d, k)
        primes = TESTS[d, k]
        period = lcm(*(len(Order(d, 32 if p == 2 else p).powers(d))
                       for p in primes))
        assert period == expected, (d, k, period)
        survivors = 0
        for B, sw, su in product((1, 16), (1, -1), (1, -1)):
            tests = [local(d, k, p, B, sw, su) for p in primes]
            for i, j in product(range(period), repeat=2):
                if all((i % m, j % m) in allowed for m, allowed in tests):
                    survivors += 1
        print(f"d={d:2} D1={-k:4} D2={-discriminant(d)//k:2} "
              f"h(D1)={h_imag(-k)} period={period:3} survivors={survivors}")
        assert survivors == 0
    print("All eleven transitive cases excluded.")


if __name__ == "__main__":
    main()
