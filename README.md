# Genus three curves with everywhere good reduction over quadratic fields

**Mohammad Sadek**

These are the computations for Theorems A–D. The main program is [GenusThree.m](GenusThree.m). It uses exact arithmetic and reads no external files. In particular, the computations in the paper can all be reproduced using Magma alone.

## Running the computations

Run the following command in this directory.

```sh
magma -b GenusThree.m
```

Alternatively, paste the entire file into a fresh [Magma Calculator](https://magma-maths.org/calc/) session and select **Run**. Leave the assertions enabled. A successful run ends with `All six parts passed.`

[MagmaOutput.txt](MagmaOutput.txt) records the calculation in Magma V2.30-1 on 27 December 2026. The last line contains the calculator statistics. The timings, memory use and seed can vary between runs.

## Guide to the Magma file

| Part | Location in the paper | Computation |
| --- | --- | --- |
| 1 | Sections 3, 4 and 6 | Polynomial identities, the map to the Jacobian of an even quartic, the two changes of variables at 2 and the reconstruction identities |
| 2 | Sections 4, 5 and 8 | Models of the twelve quartics, special fibres at 2 and 7, the Hilbert class field, twists, elliptic quotients and Frobenius traces |
| 3 | Section 6 | Reconstruction from marked elliptic quotients in nine fields |
| 4 | Sections 5, 7 and 9 | Discriminants, the case of squarefree part 1023 and the unit signatures |
| 5 | Proposition 8.5 | Self-dual lattices, projections, reflections and commuting involutions |
| 6 | Lemmas 8.4 and 8.6 and Section 9 | Comalada’s models, the two quadratic characters, the hyperelliptic obstruction and the exceptional parameters |

In Part 3 each eligible unordered triple contributes two choices of sign. The column `zero` counts the choices with vanishing reconstruction parameter. The last column counts the nonsingular choices passing the odd-prime test. Only the field of discriminant 65 contributes. Its eight choices give four geometric isomorphism classes.

## The finite calculation in Proposition 8.5

Part 5 first enumerates 97 positive definite Gram matrices. For each it tests all 64 symmetric binary matrices, comparing the congruences in the paper with direct calculations on the lattice of rank six. There are 592 admissible pairs. Of these, 250 admit an integral self-adjoint projection of rank one. The remaining 342 pairs have the following distribution.

| Number of directions up to sign | 3 | 5 | 9 |
| --- | ---: | ---: | ---: |
| Number of pairs | 194 | 116 | 32 |

A nonscalar descent involution prescribes the first direction up to sign. The program therefore checks each of the 1,450 occurrences of a direction and exhibits a perpendicular partner in each case. The counts refer to matrices in the enumeration. No quotient by changes of basis is taken.

For Lemma 8.6, the two dyadic primes leave one possible unordered triple. Substitution gives 74. Part 6 also tests all 220 triples directly in the quadratic field and modulo the prime over 139 at which the square root of 65 reduces to 64. The product of the 220 factors reduces to 21.

## Independent checks

The two Python programs use the standard library only. With Python 3.9 or later, run the following commands without optimisation.

```sh
python3 CheckReconstruction.py
python3 CheckSplit.py
```

[PythonOutput.txt](PythonOutput.txt) records their combined output in this order. [CheckReconstruction.py](CheckReconstruction.py) checks the models, reconstruction and class group calculation. [CheckSplit.py](CheckSplit.py) checks the elliptic identities, lattice enumeration and hyperelliptic obstruction.

The proofs of the bounds and the reduction to these finite calculations are in the paper. The classifications of elliptic curves used there are inputs to the computations.
