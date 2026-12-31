# Genus three curves with everywhere good reduction over quadratic fields

Computations accompanying the paper by Mohammad Sadek.

The four hyperelliptic curves and twelve smooth plane quartics in Theorem A have everywhere good reduction over the real quadratic field K of discriminant 65. They fall into six geometric isomorphism classes. Theorem B shows that they exhaust the curves of genus three over K whose Jacobians have everywhere good reduction and which have two distinct geometric involutions with quotients of genus one. Neither involution is required to be defined over K.

## Reproducing the calculations

Run the three Magma files separately, with assertions enabled. Each is self-contained. They can also be pasted into the [Magma calculator](https://magma-maths.org/calc/). The final comments give the output for comparison.

```sh
magma -b Hyperelliptic.m
magma -b Quartics.m
magma -b CheckGeometric.m
```

For the independent checks, use Python 3.9 or later with the standard library. Keep the five Python programs and the CSV file in the same directory. Run without optimisation so that assertions are executed.

```sh
python3 CheckReconstruction.py
python3 CheckQuotients.py
python3 CheckGeometric.py
python3 CheckCubic.py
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
| Theorem C(ii), Corollary 8.8 and Appendix B | [CheckCubic.py](CheckCubic.py) | The possible cubic extensions, the unit and class group calculations and the congruences for the three conjugate involutions |
| Lemmas 2.3 and 7.4 | [Quartics.m](Quartics.m), part 4 | The unit signatures in the Hilbert class field and the valuations of the Klein quartic parameter |
| Propositions 9.3 and 9.4, Lemma 9.5 and Appendix A | [CheckGeometric.m](CheckGeometric.m) and [CheckGeometric.py](CheckGeometric.py) | The two reductions of F, the thirty marked quotients and both reconstruction tests. The first Magma block also checks the dimension and the two Hecke polynomials at 2. |
| Lemma 10.1 and Proposition 10.2 | [CheckQuotients.py](CheckQuotients.py) | The two diagrams of 2-isogenies over the field of discriminant 65, the characteristic polynomials modulo three and the degrees in the argument for the group of order six |

The programs use the classifications of elliptic curves cited in the paper. The coefficients in Comalada’s table are used to compute the invariants. The two diagrams are recomputed from the twelve equations and compared with [Kagawa, Appendix B](https://www.ritsumei.ac.jp/~kagawa/kagawa.pdf). The proofs concerning specialisation, descent and the kernel of the isogeny in Proposition 10.2 are in the paper.

## Reconstruction over quadratic fields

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

## Reconstruction over the Hilbert class field

The field H is obtained by adjoining the square roots of 5 and 13 to the rationals. The proof that there are just two isogeny classes to consider is in Section 9. Each block of `CheckGeometric.m` can be run separately. The first uses Hilbert modular forms. The second starts with the three markings on the representatives E, F and the conjugate of F. It closes the sets under a change of marking and a 2-isogeny. The Python program works directly with Weierstrass equations.

The three sets of ten marked parameters give 4,960 unordered triples with repetition. For 1,896 of these the product in Lemma 9.5 is a square in H. Taking both signs gives the following 3,792 choices.

| Condition | Number | Consequence |
| --- | ---: | --- |
| λ vanishes | 2 | The two geometric classes of hyperelliptic curves |
| Some odd prime gives odd valuation of λ | 3,778 | Excluded by Lemma 8.2 |
| The valuation test holds and all three entries belong to K | 8 | The eight quadruples of Proposition 8.4 |
| The valuation test holds and some entry lies outside K | 4 | Three distinct entries forming a set which is not stable under conjugation over K |

For the last row, Proposition 10.3 shows why the group action excludes all four choices. The Magma program factors fractional ideals after testing the norm. The Python program uses elementary divisors of multiplication in H. Neither calculation requires a height bound.

## Three conjugate involutions

For squarefree d with 1 < d < 100, `CheckCubic.py` determines the eleven pairs in Appendix B from the quadratic discriminants. It verifies the cubic polynomials, the fundamental units and the local calculations used to compare the two class groups. It then tests the two possibilities for B, the four choices of signs and every pair of exponents modulo the common period in the table. Each line gives the two discriminants, the class number of the first field, the period and the number of pairs left. The last number is zero in every row. The search is exhaustive because every congruence depends only on these residue classes.
