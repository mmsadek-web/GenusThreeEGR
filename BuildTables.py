#!/usr/bin/env python3
"""Reproduce Reconstruction.csv for Section 8 with Python 3.9 or later.

Run python3 BuildTables.py to compare every row with the published file.
Run python3 BuildTables.py --write to regenerate it. Keep this script in
the same directory as CheckReconstruction.py.
"""
import argparse
import csv
import io
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, gcd, isqrt, lcm
from pathlib import Path

import CheckReconstruction as rec


def exact(x):
    """Write an element of Q(w), w^2 = d, with rational coefficients."""
    if not x.b:
        return str(x.a)
    sign = "+" if x.b > 0 else "-"
    return f"{x.a}{sign}{abs(x.b)}*w"


def odd_part(q, m):
    # The parity of v_p(q) equals that of v_p(num(q)*den(q)).
    n = abs(q.numerator) * q.denominator
    assert n
    while (g := gcd(n, m)) > 1:
        n //= g
    return n


def obstruction(lam):
    # See even_at_odd_primes in CheckReconstruction.py. Retain a
    # nonsquare integer witnessing failure of one of the two tests.
    n = odd_part(lam.norm(), 2)
    if isqrt(n)**2 != n:
        return "norm", n
    m = lcm(lam.a.denominator, lam.b.denominator)
    content = rec.F(gcd(int(m*lam.a), int(m*lam.b)), m)
    n = odd_part(content, 2*lam.d)
    if isqrt(n)**2 != n:
        return "content", n
    return "", ""


def known_quartics():
    w = rec.Quad(65, 0, 1)
    models = {}
    for a in (-130+16*w, -130-16*w, (-3+w)/2, (-3-w)/2):
        models[rec.invariant(a*a, a*a, a*a, a**3)] = ("C", exact(a))
        p = 4*a*a/(a+2)
        q = 4*(a-6)**2/(a+2)**2
        models[rec.invariant(p, p, q, 8*a*a*(6-a)/(a+2)**2)] = ("D", exact(a))
    assert len(models) == 8 and rec.models(w) == Counter(models.keys())
    return models


def reconstruction():
    yield ("d", "triple", "s_X", "s_Y", "s_Z", "product", "signed_root",
           "lambda", "P", "Q", "R", "W", "outcome", "test", "nonsquare", "model", "a")
    models = known_quartics()
    survivors = Counter()
    # Number of distinct roots, signed choices, zero lambdas and survivors.
    expected = {6: (3, 0, 0, 0), 7: (6, 44, 0, 0), 14: (2, 0, 0, 0),
                22: (1, 0, 0, 0), 38: (1, 0, 0, 0), 41: (10, 184, 2, 0),
                65: (10, 184, 0, 8), 77: (2, 0, 0, 0), 86: (1, 0, 0, 0)}
    for d, counts in expected.items():
        w = rec.Quad(d, 0, 1)
        values = {a*a/b-4 for a, b in rec.comalada(d, w).values()}
        roots = sorted({s for v in values for s in rec.all_roots(v)},
                       key=lambda s: (s.a, s.b))
        assert {rec.j(s) for s in roots} == rec.j_values(d, w)
        assert all(s != 0 and s != -4 for s in roots)
        choices = zeros = retained = 0
        for i, triple in enumerate(combinations_with_replacement(roots, 3), 1):
            x, y, z = (16/s for s in triple)
            prod = (4+x)*(4+y)*(4+z)
            base = (d, i, *map(exact, triple), exact(prod))
            root = prod.root()
            if root is None:
                yield base + ("",)*6 + ("nonsquare", "", "", "", "")
                continue
            assert root != 0 and root**2 == prod
            e1, e2, e3 = x+y+z, x*y+x*z+y*z, x*y*z
            for h in (-root, root):
                choices += 1
                lam = 16*(8+e1+h)/e3
                p, q, r = (4+lam*v for v in (x, y, z))
                W = 8+lam*e1-lam**2*e3/16
                assert W**2 == p*q*r and 8+2*W-2*(p+q+r) == -lam**2*e3/8
                test = n = model = a = ""
                if lam == 0:
                    assert d == 41 and (p, q, r, W) == (4, 4, 4, 8)
                    outcome = "zero"
                    zeros += 1
                else:
                    test, n = obstruction(lam)
                    assert (not test) == rec.even_at_odd_primes(lam)
                    if test:
                        outcome = "odd valuation"
                    else:
                        assert d == 65 and W != 0
                        key = rec.invariant(p, q, r, W)
                        model, a = models[key]
                        outcome = "retained"
                        retained += 1
                        survivors[key] += 1
                yield base + tuple(map(exact, (h, lam, p, q, r, W))) + (
                    outcome, test, n, model, a)
        assert i == comb(len(roots)+2, 3)
        assert (len(roots), choices, zeros, retained) == counts
    assert survivors == Counter(models.keys())


def save_or_compare(name, rows, count, write):
    assert len(rows) == count+1
    assert all(len(row) == len(rows[0]) for row in rows)
    path = Path(__file__).resolve().parent / name
    stream = io.StringIO()
    csv.writer(stream, lineterminator="\n").writerows(rows)
    data = stream.getvalue()
    if write:
        path.write_bytes(data.encode("utf-8"))
    if path.read_text(encoding="utf-8") != data:
        raise SystemExit(f"{name} differs from the computed table.")
    print(f"{name} verified ({count} rows).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="write the reconstruction table alongside this script")
    args = parser.parse_args()
    choices = list(reconstruction())
    save_or_compare("Reconstruction.csv", choices, 723, args.write)
