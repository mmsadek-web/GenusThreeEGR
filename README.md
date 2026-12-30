# Genus three curves with everywhere good reduction over quadratic fields

Computations accompanying the paper by Mohammad Sadek.

The paper gives four hyperelliptic curves and twelve smooth plane quartics over the real quadratic field of discriminant 65. They give six geometric isomorphism classes. Theorem B determines all the curves of genus three over this field with everywhere good reduction and more than four geometric automorphisms.

## Reproducing the calculations

Run the two Magma files separately, with assertions enabled. Each is self-contained. They can also be pasted into the [Magma calculator](https://magma-maths.org/calc/). The final comments give the output for comparison.

```sh
magma -b Hyperelliptic.m
magma -b Quartics.m
```

For the independent checks, use Python 3.9 or later with the standard library. Keep the three programs and the CSV file in the same directory. Run without optimisation so that assertions are executed.

```sh
python3 CheckReconstruction.py
python3 CheckQuotients.py
python3 BuildTables.py
```

The last command compares every entry with the published table. To regenerate it instead, run `python3 BuildTables.py --write`.

## Where each calculation is used

| Manuscript | Files | Calculation |
| --- | --- | --- |
| Sections 3–4 | [Hyperelliptic.m](Hyperelliptic.m) | The conic and octics, the models at both primes over 2, the unit identities, the geometric classes, the two twists and the norm equations for the five branch values |
| Sections 5–6 | [Quartics.m](Quartics.m), parts 1 and 2 | Discriminant factors, the Jacobian of an even quartic, changes of coordinates at 2, the eight branch points at 7 and point counts in characteristic two |
| Theorem A and Section 7 | [Quartics.m](Quartics.m), part 2 | Prime ideal factorisations, smooth models, twists, rational automorphism groups, elliptic isogenies and the point count in Corollary 7.10 |
| Proposition 7.11 | [Hyperelliptic.m](Hyperelliptic.m) and [CheckQuotients.py](CheckQuotients.py) | The degree-three isogeny to the conjugate elliptic curve, the multiplier −3 and the reductions at 29 and 61. The Python program also verifies the rational map by polynomial interpolation. |
| Theorem C and Section 8 | [Quartics.m](Quartics.m), parts 1 and 3, and [CheckReconstruction.py](CheckReconstruction.py) | Reconstruction identities, the marked quotients over nine real quadratic fields and all the signed choices |
| Sections 2 and 9 | [Quartics.m](Quartics.m), part 4 | Unit signatures and local square classes, the four exceptional norms, the Klein quartic parameter and the action of the dihedral group |
| Lemma 9.4 and Proposition 9.5 | [CheckQuotients.py](CheckQuotients.py) | The two diagrams of 2-isogenies over the field of discriminant 65, the characteristic polynomials modulo three and the degrees in the argument for the group of order six |

The programs use the classifications of elliptic curves cited in the paper. The coefficients in Comalada’s table are used to compute the invariants. The two diagrams are recomputed from the twelve equations and compared with [Kagawa, Appendix B](https://www.ritsumei.ac.jp/~kagawa/kagawa.pdf). The proofs concerning specialisation, descent and the kernel of the isogeny in Proposition 9.5 are in the paper.

## Reconstruction from the elliptic quotients

[Reconstruction.csv](Reconstruction.csv) records the calculation in Section 8. The columns `d` and `triple` identify an unordered triple with repetition, and `w` denotes the square root of `d`. Read the columns as text to preserve the exact fractions.

| d | Triples | Signed choices | Zero λ | Odd valuation | Retained |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 10 | 0 | 0 | 0 | 0 |
| 7 | 56 | 44 | 0 | 44 | 0 |
| 14 | 4 | 0 | 0 | 0 | 0 |
| 22 | 1 | 0 | 0 | 0 | 0 |
| 38 | 1 | 0 | 0 | 0 | 0 |
| 41 | 220 | 184 | 2 | 182 | 0 |
| 65 | 220 | 184 | 0 | 176 | 8 |
| 77 | 4 | 0 | 0 | 0 | 0 |
| 86 | 1 | 0 | 0 | 0 | 0 |
| **Total** | **517** | **412** | **2** | **402** | **8** |

There is one row for each of the 311 nonsquare products. The other 206 triples give two rows each, one for each sign of the square root. This gives 723 rows in all. Filter `outcome` for `retained` to see the eight quadruples in Proposition 8.4. The two models for each parameter are geometrically isomorphic.

For each exclusion by an odd valuation, `test` indicates whether the obstruction comes from the norm or the rational content. The column `nonsquare` gives an integer witnessing the obstruction. The function `even_at_odd_primes` explains the test. Magma checks the valuations by factoring the fractional ideal directly.
