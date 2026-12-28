# Genus three curves with everywhere good reduction over quadratic fields

**Mohammad Sadek** · Computational supplement

The manuscript gives four hyperelliptic curves and twelve smooth plane quartics over the real quadratic field of discriminant 65. The two groups of examples require different calculations.

## Hyperelliptic curves

[Hyperelliptic.m](Hyperelliptic.m) is self-contained. It checks both conjugate equations and both twists, parametrises the two conics, and verifies that each resulting octic is squarefree and has genus three. It checks the unit identities used at odd primes, the conic at infinity at both dyadic primes, the invariant distinguishing the two geometric classes, the finite list of norms and the count of unramified twists. The last comment records the output from Magma V2.30-1.

The proof that the five branch values have the required specialisations is in the paper. The program checks the arithmetic after this reduction. No height bound on the units is used.

## Smooth plane quartics

[Quartics.m](Quartics.m) contains the calculations for the plane quartics. The final comment gives the output of a complete run in Magma V2.30-1.

| Part | Calculation |
| --- | --- |
| [1](Quartics.m#L20-L119) | Ciani discriminant, elliptic quotients, changes of variables at 2 and reconstruction identities |
| [2](Quartics.m#L120-L370) | Local models, point counts, Hilbert class field, twists and elliptic isogenies |
| [3](Quartics.m#L371-L555) | Marked quotients and reconstruction over nine real quadratic fields |
| [4](Quartics.m#L556-L644) | Unit signatures, the four exceptional norms, the Klein quartic and the dihedral action |

[CheckReconstruction.py](CheckReconstruction.py) independently checks the reconstruction with exact rational arithmetic. The [table](Reconstruction.csv) records 517 unordered triples. There are 311 nonsquare products and 206 square products with two choices each. Of the 412 signed choices, two have zero parameter and 402 fail the odd valuation test. All eight remaining rows occur over the field of discriminant 65.

## Running the checks

Run the two Magma files separately, or paste each into a fresh [Magma Calculator](https://magma-maths.org/calc/) session. Keep assertions enabled. The Python script uses the standard library and requires Python 3.9 or later.

```sh
magma -b Hyperelliptic.m
magma -b Quartics.m
python3 CheckReconstruction.py
```

## Earlier version

The [earlier guide and complete calculations](https://github.com/mmsadek-web/GenusThreeEGR/tree/da624f57f1bce9deb340d85d1ec91576b089a15f) remain available. In particular, the earlier hyperelliptic obstruction concerns three genus-one quotients all defined over the ground field. In the four examples above two of the three quotients are interchanged by Galois. The older lattice tables and the general polarisation argument are independent of the construction and classification in this revision.
