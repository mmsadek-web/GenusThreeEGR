# Genus three curves with everywhere good reduction over quadratic fields

Computations for the 38-page version of the paper by Mohammad Sadek.

The four hyperelliptic curves and twelve smooth plane quartics in Theorem A have everywhere good reduction over the real quadratic field K of discriminant 65. They fall into six geometric isomorphism classes. Theorem B shows that they exhaust the curves of genus three over K whose Jacobians have everywhere good reduction and which have two distinct geometric involutions with quotients of genus one. Neither involution is required to be defined over K. Theorem C concerns automorphisms when the quadratic field varies.

## Reproducing the calculations

Run each Magma file in a fresh session with assertions enabled. Each file is self-contained and ends with the expected output. We checked all three files using Magma V2.30-1 in the [online calculator](https://magma-maths.org/calc/).

```sh
magma -b Hyperelliptic.m
magma -b Quartics.m
magma -b CheckGeometric.m
```

For the independent checks, use Python 3.9 or later with the standard library. We used Python 3.11. Keep the six Python programs and the CSV file in the same directory. Run without optimisation so that assertions are executed.

```sh
python3 CheckReconstruction.py
python3 CheckQuotients.py
python3 CheckDimension.py
python3 CheckGeometric.py
python3 CheckCubic.py
python3 BuildTables.py
```

The last command compares every entry with the published table. To regenerate it instead, run `python3 BuildTables.py --write`.

## Where each calculation is used

| Manuscript | Files | Calculation |
| --- | --- | --- |
| Lemma 2.3 and Lemma 7.4 | [Quartics.m](Quartics.m), parts 2 and 4 | The fields K and H, the primes above 2, the unit signatures and the valuations of the Klein quartic parameter |
| Section 3 and Theorem A(i) | [Hyperelliptic.m](Hyperelliptic.m) | The conics and octics, the models at both primes above 2, descent, the branch values and the two twists of each geometric class |
| Lemma 4.4 and Propositions 4.5–4.6 | [Hyperelliptic.m](Hyperelliptic.m) and [CheckQuotients.py](CheckQuotients.py) | The norm equations, the choice of the unit, the local obstructions and the estimates at both real places |
| Sections 5–6 | [Quartics.m](Quartics.m), parts 1 and 2, and [CheckReconstruction.py](CheckReconstruction.py) | The principal minors, the Jacobian of an even quartic, the two changes of coordinates at 2 and the eight branch points at 7 |
| Theorem A(ii) and Section 7 through Corollary 7.10 | [Quartics.m](Quartics.m), part 2, and [CheckReconstruction.py](CheckReconstruction.py) | Prime ideal factorisations, the four parameters, twists, rational automorphism groups and Frobenius traces |
| Proposition 7.11 | [Hyperelliptic.m](Hyperelliptic.m) and [CheckQuotients.py](CheckQuotients.py) | The degree-three isogeny from F to its conjugate, the multiplier −3 and the point counts 36 and 52 at primes above 29 and 61 |
| Lemmas 8.1–8.3 and Propositions 8.4–8.6 | [Quartics.m](Quartics.m), parts 1 and 3, [CheckReconstruction.py](CheckReconstruction.py) and [BuildTables.py](BuildTables.py) | The reconstruction identities, marked quotients, the imaginary quadratic obstruction and all signed choices over nine real quadratic fields |
| Corollary 8.8 and Theorem C(ii) | [Quartics.m](Quartics.m), part 3, and [CheckCubic.py](CheckCubic.py) | The positive discriminant factorisations when one bielliptic involution is rational and the exclusion of the transitive case in Appendix B |
| Proposition A.1 and Proposition 9.3 | [CheckDimension.py](CheckDimension.py) | Character sums, the mass, the three CM class numbers and the dimension at level one over H |
| Section 9 and Theorem B | [CheckGeometric.m](CheckGeometric.m) and [CheckGeometric.py](CheckGeometric.py) | Relative norms, the descent of the hyperelliptic curve $B_1$, the counts over $\mathbb F_9$ and $\mathbb F_{16}$, the thirty marked quotients and Lemma 9.5 |
| Lemma 10.1 and Proposition 10.2 | [CheckQuotients.py](CheckQuotients.py) | The two diagrams of 2-isogenies, the polynomials modulo three, the kernel of the Gram matrix and the possible degrees |
| Proposition 10.3, Lemma 10.4 and Proposition 10.5 | [CheckGeometric.py](CheckGeometric.py) | The invariant monomials, orbit lengths and cross-ratio identities |

We use the classifications of Comalada, Setzer and Kagawa cited in the paper. We compute the $j$-invariants from Comalada’s coefficients. In particular, the equations for $E_{33}$ and $E_{35}$ give $(16-\sqrt{65})^3$. We recover both diagrams in [Kagawa, Appendix B](https://www.ritsumei.ac.jp/~kagawa/kagawa.pdf) from the twelve equations over K.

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

The field $H=\mathbb Q(\sqrt5,\sqrt{13})$ is the Hilbert class field of K. In Appendix A the character sums give mass $4/15$ and CM class numbers $4,4,1$. The quaternion class number is $3$, so the space of cusp forms in Proposition 9.3 has dimension $2$. The calculation uses exact rational arithmetic throughout.

To obtain the marked parameters in Proposition 9.4, `CheckGeometric.m` starts with E, F and the conjugate of F. It closes the sets under a change of marking and passage to the dual of a 2-isogeny. The Python program works directly with Weierstrass equations.

The three sets of ten marked parameters give 4,960 unordered triples with repetition. For 1,896 of these the product in Lemma 9.5 is a square in H. Taking both signs gives the following 3,792 choices.

| Condition | Number | Consequence |
| --- | ---: | --- |
| λ vanishes | 2 | The two geometric classes of hyperelliptic curves |
| Some odd prime gives odd valuation of λ | 3,778 | Excluded by Lemma 8.2 |
| λ is nonzero, the valuation test holds and all three entries belong to K | 8 | The eight quadruples of Proposition 8.4 |
| λ is nonzero, the valuation test holds and some entry lies outside K | 4 | Three distinct entries forming a set which is not stable under conjugation over K |

For the last row, Proposition 10.3 shows why the group action excludes all four choices. The Magma program factors fractional ideals after testing the norm. The Python program uses elementary divisors of multiplication in H. Neither calculation requires a height bound.

## Three conjugate involutions

For squarefree d with 1 < d < 100, `CheckCubic.py` determines the eleven pairs in Appendix B from the quadratic discriminants. It verifies the cubic polynomials, the fundamental units and the local calculations used to compare the two class groups. It then tests the two possibilities for B, the four choices of signs and every pair of exponents modulo the common period in the table. A row of period $m$ gives $8m^2$ cases, making 404,488 in all. No pair survives in any row. The search is exhaustive because every congruence depends only on these residue classes.
