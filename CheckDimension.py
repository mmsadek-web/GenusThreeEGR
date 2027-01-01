#!/usr/bin/env python3
"""Exact character sums and Eichler's class number formula in Appendix A.

The class number and unit arguments in Lemma 2.3 and Appendix A are inputs.
No Hilbert modular forms computations or numerical L-values are used.
"""
from fractions import Fraction as Q
from math import gcd, prod


def chi(f, a):
    """The real characters needed here, indexed by primitive conductor."""
    if f == 1:
        return 1
    if f == 4:
        return (0, 1, 0, -1)[a % 4]
    if f == 65:
        return chi(5, a) * chi(13, a)
    assert f in (3, 5, 13)
    v = pow(a, (f-1)//2, f)
    return -1 if v == f-1 else v


def l_minus_one(f):
    assert chi(f, -1) == 1
    return -Q(sum(chi(f, a)*a*a for a in range(1, f+1)), 2*f)


def l_zero(f, g):
    """Product of two real primitive characters of coprime conductors."""
    assert gcd(f, g) == 1 and chi(f, -1)*chi(g, -1) == -1
    n = f*g
    return -Q(sum(chi(f, a)*chi(g, a)*a for a in range(1, n+1)), n)


def quartic_zero(g):
    """Take psi(2) = i modulo 5 and twist by the even character of conductor g.
    Return the real and imaginary parts separately. The other value is conjugate.
    """
    assert g in (1, 13)
    psi = [(0, 0), (1, 0), (0, 1), (0, -1), (-1, 0)]
    n = 5*g
    return tuple(-Q(sum(psi[a % 5][k]*chi(g, a)*a for a in range(1, n+1)), n)
                 for k in (0, 1))


def main():
    # For even n = 2q, phi(n) divides 8. Since phi(n)^2 >= n/2, n <= 128.
    candidates = []
    for n in range(4, 129, 2):
        units = [a for a in range(n) if gcd(a, n) == 1]
        if 8 % len(units) == 0:
            candidates.append(n)
            # The real Galois group must have exponent dividing two.
            if n in (20, 30):
                assert any(a*a % n not in (1, n-1) for a in units)
    assert candidates == [4, 6, 8, 10, 12, 16, 20, 24, 30]
    # Multiples of 8 or 12 require sqrt(2) or sqrt(3), respectively.
    qs = [n//2 for n in candidates if n % 8 and n % 12 and n not in (20, 30)]
    assert qs == [2, 3, 5]

    values = [l_minus_one(g) for g in (5, 13, 65)]
    assert values == [Q(-2, 5), -2, -32]
    zeta = Q(-1, 12)*prod(values)
    mass = zeta/8
    assert mass == Q(4, 15)
    print(f"zeta_H(-1) = {zeta}, mass = {mass}")

    h = {}
    for q, f in [(2, 4), (3, 3)]:
        row = [l_zero(f, g) for g in (1, 5, 13, 65)]
        assert sorted(row) == {2: [Q(1, 2), 2, 2, 8], 3: [Q(1, 3), 2, 4, 4]}[q]
        h[q] = Q(2*q, 16)*prod(row)
        print(f"q = {q}, L(0) values", *row)
    pairs = [quartic_zero(g) for g in (1, 13)]
    assert pairs == [(Q(3, 5), Q(1, 5)), (-2, 0)]
    h[5] = Q(10, 16)*prod(x*x+y*y for x, y in pairs)
    print("q = 5, L(0) values (3+i)/5 (3-i)/5 -2 -2")
    assert [h[q] for q in qs] == [4, 4, 1]
    contributions = [Q(q-1, 2*q)*h[q] for q in qs]
    assert contributions == [1, Q(4, 3), Q(2, 5)]
    h_B = mass + sum(contributions)
    assert h_B == 3 and h_B-1 == 2
    print("CM class numbers", *(h[q] for q in qs))
    print(f"Quaternion class number = {h_B}, dimension = {h_B-1}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    main()
