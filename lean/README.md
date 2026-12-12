# Quotients and sections in the product construction

[TwoMain.lean](TwoMain.lean) contains TwoStep.classification, TwoStep.unique_selected and TwoStep.hopficity. These are statements about the explicit multiplication law on a product over a finite discrete field. Only the upper triangle of the Boolean graph table is used. A quotient map is continuous, onto and preserves the law.

[TwoProbe.lean](TwoProbe.lean) tests the commutator against private vectors. [TwoChoose.lean](TwoChoose.lean) isolates a unique source block. [TwoBits.lean](TwoBits.lean) recovers adjacency and nonadjacency in all characteristics. [TwoSelected.lean](TwoSelected.lean) and [TwoReturn.lean](TwoReturn.lean) build a unique lift on the selected copy. [TwoTopology.lean](TwoTopology.lean) and [TwoClosed.lean](TwoClosed.lean) use finite-coordinate dependence, closedness and compactness to prove continuity. [TwoProject.lean](TwoProject.lean) constructs a quotient from an embedding. [TwoCompose.lean](TwoCompose.lean) proves contravariance, and [TwoOnto.lean](TwoOnto.lean) gives the injectivity test.

The manuscript proves the prime-field normal form, the direct-sum version, the results on function spaces and choices, the descriptive complexity theorems including the well-founded tree reduction, and the finitely generated boundary. These further arguments are outside the Lean development.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 108 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

