#!/usr/bin/env python3
"""Exact finite checks for Theorem B in
Genus three curves with everywhere good reduction over quadratic fields.

Run with python3 CheckSplit.py (Python 3.8 or later, standard library only).
No input files are needed.  We check the elliptic curve identities, the
principal polarisation and the exclusion of the hyperelliptic case.  The
elliptic curve classifications and geometric arguments are inputs.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, isqrt


def require(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def symmetric(a, b, c, d, e, f):
    return ((a, d, e), (d, b, f), (e, f, c))


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2]


def apply_matrix(A, v):
    return tuple(dot(row, v) for row in A)


def transpose(A):
    return tuple(zip(*A))


def multiply(A, B):
    Bt = transpose(B)
    return tuple(apply_matrix(Bt, row) for row in A)


def scale_matrix(k, A, denominator=1):
    # Divide only when exact divisibility is already known.
    return tuple(tuple(k*x // denominator for x in row) for row in A)


def divisible(A, n):
    return all(x % n == 0 for row in A for x in row)


def residue(A, n):
    return tuple(tuple(x % n for x in row) for row in A)


def gram_matrices():
    """Yield (R, 16 R^(-1)) in the reduced range. No equivalence tests."""
    identity = symmetric(1, 1, 1, 0, 0, 0)
    for h in range(13):
        D = 2**h
        a = 1
        while 3*a**3 <= 8*D:
            for b in range(a, isqrt(8*D // (3*a)) + 1):
                for d, e in product(range(a//2 + 1), repeat=2):
                    minor = a*b - d*d
                    for f in range(-(b//2), b//2 + 1):
                        if a + b + 2*(f - d - e) < 0:
                            continue
                        c, r = divmod(D + a*f*f + b*e*e - 2*d*e*f, minor)
                        if r or c < b or 3*a*b*c > 8*D:
                            continue
                        R = symmetric(a, b, c, d, e, f)
                        adj = symmetric(b*c - f*f, a*c - e*e, minor,
                                        e*f - d*c, d*f - b*e, d*e - a*f)
                        require(multiply(R, adj) == scale_matrix(D, identity), D, R)
                        if divisible(scale_matrix(16, adj), D):
                            yield R, scale_matrix(16, adj, D)
            a += 1


def admissible_matrices(R, S):
    """S = 16 R^(-1). Check RN even and NRN = 2S modulo 4."""
    target = residue(scale_matrix(2, S), 4)
    for bits in product((0, 1), repeat=6):
        N = symmetric(*bits)
        RN = multiply(R, N)
        if divisible(RN, 2) and residue(multiply(N, RN), 4) == target:
            yield N


def directions(R, S):
    """List (t, 2P_t) with t primitive up to sign and 2P_t integral."""
    for n in (1, 2, 4, 8, 16, 32):
        bounds = [isqrt(n*S[i][i] // 16) for i in range(3)]
        for t in product(*(range(-m, m+1) for m in bounds)):
            if gcd(gcd(t[0], t[1]), t[2]) != 1:
                continue
            if next(x for x in t if x) < 0:
                continue
            v = apply_matrix(R, t)
            if dot(t, v) != n or any(2*x % n for x in v):
                continue
            U = tuple(tuple(2*x*y // n for y in v) for x in t)
            require(multiply(U, U) == scale_matrix(2, U), R, t, U)
            require(multiply(R, U) == multiply(transpose(U), R), R, t, U)
            yield t, U


def preserves(U, N):
    """For integral self-adjoint U, UN = NU^t modulo 2."""
    return residue(multiply(U, N), 2) == residue(multiply(N, transpose(U)), 2)


def check_polarisation():
    count_R = count_good_R = pairs = discarded = 0
    sizes = Counter()
    for R, S in gram_matrices():
        count_R += 1
        matrices = list(admissible_matrices(R, S))
        if not matrices:
            continue
        count_good_R += 1
        candidates = list(directions(R, S))
        for N in matrices:
            pairs += 1
            if any(divisible(U, 2) and preserves(scale_matrix(1, U, 2), N)
                   for t, U in candidates):
                discarded += 1
                continue
            normals = [t for t, U in candidates if preserves(U, N)]
            require(normals, "No reflection", R, N)
            sizes[len(normals)] += 1
            for t in normals:
                v = apply_matrix(R, t)
                require(any(dot(v, w) == 0 for w in normals),
                        "No perpendicular partner", R, N, t)
    counts = (count_R, count_good_R, pairs, discarded)
    require(counts == (97, 59, 592, 250), counts)
    require(sizes == {3: 194, 5: 116, 9: 32}, sizes)
    require(sum(sizes.values()) == pairs - discarded == 342, sizes)
    print("R, R admitting N, pairs, discarded:", count_R, count_good_R,
          pairs, discarded)
    print("Remaining pairs by number of directions:", sorted(sizes.items()))
    print("Every direction for each remaining pair has a perpendicular partner.")


# A pair (a,b) represents a + b*sqrt(65).
def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(k, x):
    return k*x[0], k*x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c+65*b*d, a*d+b*c


def inv(x):
    a, b = x
    return scale(F(1)/(a*a-65*b*b), (a, -b))


def sq(x):
    return mul(x, x)


def cube(x):
    return mul(x, sq(x))


def check_elliptic_data():
    r, s = (72, -8), (14, -2)
    u, v = (242, -30), (18, 2)
    delta = add(r, scale(-1, s))
    require(add(u, v) == scale(2, add(r, delta)))
    require(mul(u, v) == sq(s))
    require(add(u, scale(-1, v)) == scale(16, s))
    require(scale(5, v) == sq((5, 1)))
    require(scale(5, delta) == sq((15, -1)))
    # At the conjugate real place s and r-s are positive.
    require(s[0] > 0 > s[1] and delta[0] > 0 > delta[1])
    # Match E and E' with E8 and E6 in Theorem 2 of Comalada.
    # In y^2 = x(x-r)(x-s), use x = r + t^2 X and y = t^3 Y.
    # In the equation for E' translate by v = s' instead.
    eps, t = (8, 1), (5, F(-3, 5))
    A8 = add(scale(40, eps), (5, 0))
    B8 = scale(400, sq(eps))
    A6 = add(scale(10, sq(eps)), (-5, 0))
    B6 = scale(400, cube(eps))
    for root, other, A, B in ((r, s, A8, B8), (v, u, A6, B6)):
        diff = add(root, scale(-1, other))
        require(add(root, diff) == mul(sq(t), A), A)
        require(mul(root, diff) == mul(sq(sq(t)), B), B)
    print("The elliptic identities and the identifications with E8 and E6 passed.")


def check_hyperelliptic():
    # The ten marked parameters from Lemma 6.3.
    one = (1, 0)
    eps = (8, 1)
    data = [((F(1, 16), 0), (17**3, 0)), ((256, 0), (257**3, 0))]
    for sign in (-1, 1):
        data.extend([((F(-49, 32), sign*F(17, 32)), (17**3, 0)),
                     ((F(-2072, 16), sign*F(257, 16)), (257**3, 0)),
                     ((F(49, 32), sign*F(17, 32)), (7216, sign*833))])
    for e in (eps, (8, -1)):
        data.append((scale(256, cube(e)), cube(add(scale(256, sq(e)), inv(e)))))
    require(len(set(s for s, j in data)) == 10)
    for s, j in data:
        require(scale(256, cube(add(s, one))) == mul(j, s), s, j)
    rs = [scale(16, inv(s)) for s, j in data]
    # Reduction in the ring of 139-integral elements at omega = 64.
    def residue(a):
        return a.numerator * pow(a.denominator, -1, 139) % 139

    require((64*64-65) % 139 == 0)
    reductions = [(residue(a)+64*residue(b)) % 139 for a, b in rs]
    require(sorted(reductions) == sorted([117,113,92,108,115,134,24,47,47,24]))
    for x, y, z in combinations_with_replacement(reductions, 3):
        require(((z-x-y)**2-x*y*(4+z)) % 139 != 0, x, y, z)
    print("The obstruction also holds modulo (139, sqrt(65)-64).")
    count = 0
    for x, y, z in combinations_with_replacement(rs, 3):
        e1 = add(add(x, y), z)
        e2 = add(add(mul(x, y), mul(x, z)), mul(y, z))
        e3 = mul(mul(x, y), z)
        require(sq(e1) != add(scale(4, e2), e3), "Hyperelliptic triple", x, y, z)
        count += 1
    require(count == 220)
    print("No hyperelliptic triple among", count, "unordered triples.")


if __name__ == "__main__":
    check_elliptic_data()
    check_polarisation()
    check_hyperelliptic()

