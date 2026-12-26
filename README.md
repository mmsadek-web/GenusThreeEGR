# Genus three curves with everywhere good reduction over quadratic fields

**Mohammad Sadek** · Computational supplement for Theorems A–D

[Download the complete supplement](https://github.com/mmsadek-web/GenusThreeEGR/archive/refs/heads/main.zip) · [Magma program](GenusThree.m) · [Magma output](MagmaOutput.txt) · [Python output](PythonOutput.txt)

All six parts of the calculation are in [GenusThree.m](GenusThree.m). To inspect the individual cases without running any software, open [the reconstruction table](Reconstruction.csv), [the lattice table](Lattices.csv) or [the reflection directions](Directions.csv). The tables use exact arithmetic throughout.

## Where to find each computation

| Result | Magma source | What the program checks |
| --- | --- | --- |
| A and C · §§3–4, 6 | [Part 1](GenusThree.m#L20-L119) | Ciani gradients and resultant factors, the conic parametrisation, the Jacobian of an even quartic, both substitutions at 2 and the reconstruction identities |
| A and B · §§4–5, 8 | [Part 2](GenusThree.m#L120-L385) | Local models, special fibres and point counts, class numbers, twist isomorphisms and centralisers, the degree-two isogeny and the genus bound |
| C · Lemma 6.3 and Propositions 6.4, 6.6 | [Part 3](GenusThree.m#L386-L570) | Marked elliptic quotients and every reconstruction choice over nine real quadratic fields |
| C, A and D · §7 and Lemmas 5.7, 9.4 | [Part 4](GenusThree.m#L571-L647) | Discriminants, the exceptional field with squarefree part 1023, unit signatures and local square classes |
| B · Proposition 8.5 | [Part 5](GenusThree.m#L648-L821) | Integral lattices, self-duality, both block identities, projections, reflections and perpendicular partners |
| B and D · Lemmas 8.4, 8.6, 9.2 and Proposition 9.5 | [Part 6](GenusThree.m#L822-L972) | Comalada’s four models, the quadratic characters, the hyperelliptic obstruction, the Klein parameter, the four exceptional norms and the dihedral action |

Part 2 constructs the smooth local models for the four symmetric quartics and verifies both twist isomorphisms for each parameter over the Hilbert class field. Theorem 5.8 deduces good reduction of the eight twists by unramified descent. The point counts at 37 give an additional check. The classifications of elliptic curves used in the paper and the proofs reducing the theorems to finite calculations are inputs.

## Reproducing the calculations

Run the following command in the extracted directory, or copy the whole of [GenusThree.m](GenusThree.m) into a fresh [Magma Calculator](https://magma-maths.org/calc/) session and select **Run**.

```sh
magma -b GenusThree.m
```

The program reads no external files. Leave the assertions enabled. A successful run ends with `All six parts passed.` The [transcript](MagmaOutput.txt) records the calculator run on 27 December 2026 with Magma V2.30-1. The timings, memory usage and seed in its final line can vary.

For an independent calculation, use Python 3.9 or later without optimisation. The three scripts use the standard library only. Run them in the same directory.

```sh
python3 CheckReconstruction.py
python3 CheckSplit.py
python3 BuildTables.py
```

[CheckReconstruction.py](CheckReconstruction.py) checks the models, reconstruction and class group obstruction. [CheckSplit.py](CheckSplit.py) checks the elliptic identities, the lattice enumeration and the obstruction modulo 139. [BuildTables.py](BuildTables.py) uses these two programs to recompute all three tables and compares the results with the files in this directory. To regenerate the CSV files, run `python3 BuildTables.py --write`. The [Python transcript](PythonOutput.txt) follows the order above.

## Reconstruction from the elliptic quotients

In [Reconstruction.csv](Reconstruction.csv), `w` denotes the square root of `d`. The pair `(d, triple)` identifies an unordered triple with repetition. The column `product` gives the product of the three values of `4+16/s`. Import the columns as text to retain fractions and large integers exactly.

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

There is one row for each of the 311 nonsquare products and two rows for each of the other 206 triples, one for each signed square root. This accounts for all 723 rows. Filtering `outcome` for `retained` gives the eight quadruples of Proposition 6.4. The final columns give the model and parameter. The two models for each parameter are geometrically isomorphic.

For a rejection at an odd prime, `test` indicates whether the obstruction comes from the norm or the rational content of λ. The column `nonsquare` gives the absolute product of the numerator and denominator of that rational number after removing the prime factors dividing 2 for the norm or 2d for the content. The function `even_at_odd_primes` in [CheckReconstruction.py](CheckReconstruction.py) explains the test. Magma checks the valuations by factoring the fractional ideal directly.

## The principal polarisation in Proposition 8.5

Part 5 tests 64 symmetric binary matrices for each of 97 Gram matrices and compares the congruences in (8) with a direct calculation on the rank-six lattice in (7). The 592 admissible pairs involve 59 Gram matrices. Pairs related by a change of basis are counted separately.

- [Lattices.csv](Lattices.csv) records each pair of matrices. The entries of each symmetric matrix are given in the order 11, 22, 33, 12, 13, 23. The 250 discarded cases include a primitive vector giving an integral projection satisfying (9). The remaining 342 cases give the number of reflection directions up to sign.
- [Directions.csv](Directions.csv) uses the same case numbers and gives a perpendicular partner for every direction. A nonscalar descent involution may prescribe the first direction, which is why each one must be checked.

| Directions up to sign | Pairs | Directions checked |
| ---: | ---: | ---: |
| 3 | 194 | 582 |
| 5 | 116 | 580 |
| 9 | 32 | 288 |
| **Total** | **342** | **1,450** |

For example, case 7 has diagonal entries (2, 2, 2) and off-diagonal entries (0, 1, −1) for R, with N zero. Its first direction is t = (0, 0, 1). The listed partner w = (1, −1, −1) satisfies Rw = (1, −1, 0), so the two directions are perpendicular and both have squared length two.

For Lemma 8.6 the two primes above 2 leave one possible triple, for which the obstruction is 74. Part 6 also evaluates the obstruction on all 220 triples over the quadratic field and modulo the prime over 139 at which the square root of 65 reduces to 64. The product of the 220 residues is 21.
