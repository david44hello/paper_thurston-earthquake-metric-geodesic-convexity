# What to Read (`Earthquake079A`)

A concise reader's map of the Lean 4 formalization of *Thurston's earthquake metric on Teichmüller space is geodesically convex* (`v1.02`).

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 7-theorem challenge (`288` lines, pure term-mode, zero library imports, `7` open `sorry` placeholders) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Proved standalone solution matching `RegistryChallenge.lean` verbatim (`0` `sorry`) |
| [`PrintAxioms.lean`](PrintAxioms.lean) | Quick public `#check` and `#print axioms` verification for the 7 headline theorems |
| [`Earthquake079A/Paper/Statements.lean`](Earthquake079A/Paper/Statements.lean) | All 19 numbered paper results plus 5 structure non-vacuity witnesses (`0` `sorry`) |
| [`../comparator/Challenge.lean`](../comparator/Challenge.lean) | Full 24-declaration minimal-mode comparator challenge |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration mapping with exact TeX line numbers |
| [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) | Module-by-module proof route index |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, MSC 2020 tags, and verified background DOIs/arXiv IDs |

## 2. Core Definitions (`Earthquake079A/Defs/`)

- [`Earthquake079A/Defs/HyperbolicCollar.lean`](Earthquake079A/Defs/HyperbolicCollar.lean): Inverse hyperbolic functions (`arcoshR`, `arsinhR`, `artanhR`), Collar Lemma and sub-collar half-widths (`collarWidth`, `subCollarWidth`), Case A and Case B right-angled hyperbolic hexagon formulas (`hypHexCaseACosh`, `hypHexCaseAOrth`, `hypHexCaseARenorm`, `cuspLenCaseA`, `hypHexCaseBQ`, `hypHexCaseBCosh`, `hypHexCaseBOrth`, `hypHexCaseBRenorm`, `cuspLenCaseB`, `hypHexCaseBdQ`), elementary collar functions (`collarConvexFn`, `collarNegBoundFn`, `collarOptFn`), hyperbolic quadrilateral length/derivative/angle formulas (`quadCoshLen`, `quadLen`, `quadDerivCoeff`, `quadCosFactorA`, `quadCosAngle`), hyperbolic-cosine arch functions (`archTwistIntegrand`, `archUStar`, `archLStar`, `archRadialCost`, `competitorRadialLower`), footpoint intersection and Killing field (`footpointCircleInt`, `killingField`), and non-vacuous envelopes `BersPantsChartData` and `ArchShorteningData`.
- [`Earthquake079A/Defs/AsymmetricMetric.lean`](Earthquake079A/Defs/AsymmetricMetric.lean): `AsymmetricMetric`, `IsConvergenceSymmetric`, `quotientDist`, `HysteresisCurveData`, and `EquivariantAugSpace`.
- [`Earthquake079A/Defs/FenchelDuality.lean`](Earthquake079A/Defs/FenchelDuality.lean): `IsPosHomog1`, `IsJointlyConvex`, and `SymplecticPolarSystem`.

## 3. Proof Architecture (`Earthquake079A/Proofs/`)

- [`Earthquake079A/Proofs/SimpleArc.lean`](Earthquake079A/Proofs/SimpleArc.lean) → Lemma 2.1 (`lem_2_1_simple_arc`): exact Cases A and B hyperbolic-hexagon identities, sinh-renormalized positivity, `HasDerivAt`, constant-free derivative bound with strictness, and universal cusp lower bounds `2 log 2` and `4 log 2`.
- [`Earthquake079A/Proofs/CollarAndQuadrilateral.lean`](Earthquake079A/Proofs/CollarAndQuadrilateral.lean) → Proposition 4.1, Lemma 4.2, Lemma 4.4 (`prop_4_1_bers_pants`, `lem_4_2_collar_geom`, `lem_4_4_elem_collar`), plus `bersPantsChartData_nonempty`: Type-I seam ratio and Thurston-norm bootstrap, exact hyperbolic quadrilateral derivative bracket and shear inversion, sub-collar arclength shift bound, collar convexity `f(u)`, global `< 1.995` negative-twist bound, and exact angle optimization of `Φ_L(u)`.
- [`Earthquake079A/Proofs/CoshArchAndRepulsion.lean`](Earthquake079A/Proofs/CoshArchAndRepulsion.lean) → Lemma 5.1 and Theorem 1.4 (`lem_5_1_lift`, `thm_1_4_repulsion`), plus `archShorteningData_nonempty`: finite-boundary footpoint derivative, Killing-field `(a_m + b_m)x` cancellation, outer-shell bound `< 2`, hyperbolic-cosine arch twist FTC integral, arch log cancellation, asymptotic `-8` radial gain, and strict `-7.9 ℓ_*` shortening contradiction.
- [`Earthquake079A/Proofs/AsymmetricMetric.lean`](Earthquake079A/Proofs/AsymmetricMetric.lean) → Theorems 1.1–1.3, Lemmas 3.1–3.5, Corollary 3.6, plus `equivariantAugSpace_nonempty` and `hysteresisCurveData_nonempty`: moving-basepoint convergence-symmetry, uniform small-scale modulus, isometric slice balls, hysteresis crossing bound, exact quotient metric, one-sided metric derivative integration, finite-index junction gluing, and interior unit-speed parametrization.
- [`Earthquake079A/Proofs/FenchelAndSplitting.lean`](Earthquake079A/Proofs/FenchelAndSplitting.lean) → Lemma 4.3, Theorem 4.5, Lemma 4.6, Theorem 4.7, plus `symplecticPolarSystem_nonempty`: radial-speed bracket, sign-independent linear comparison, polar-dual collar `ℓ¹`-splitting, convex positively 1-homogeneous subadditivity, open-ball dual supremum reduction, monotonicity/coercivity, and primal upper bound.

## 4. Classical Teichmüller-Theory Literature Bridges

All proofs inside `Earthquake079A/` and `RegistrySolution.lean` rely strictly on Mathlib and Lean's three standard foundational principles (`propext`, `Classical.choice`, `Quot.sound`). Mathlib `v4.35.0` does not yet formalize Teichmüller spaces of finite-type hyperbolic surfaces, Fenchel–Nielsen coordinates, measured geodesic laminations, mapping class groups, Weil–Petersson augmented Teichmüller space, Deligne–Mumford compactification, or Wolpert's symplectic form; accordingly, the paper's classical geometric bridges are documented transparently in [`AUDIT_NOTES.md`](AUDIT_NOTES.md) and [`formalization.yaml`](formalization.yaml).

## 5. How This Release Was Checked

- **Cold build & axiom audit:** `bash scripts/check.sh` on Lean `v4.35.0` (`2,819` jobs, `0` errors, `0` warnings, `AUDIT.md` exact match); `lake env lean PrintAxioms.lean` confirms all 7 flagship theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, and a 31-declaration axiom probe (`24` `Earthquake079A.*` + `7` `Earthquake079ARegistry.*`) reports `31/31` standard-only with `0` errors.
- **Independent whole-library kernel replay (`7/7`):** `scripts/kernel_replay.sh` (`42,778` exported records, `274/274` safe names, `0` skipped) accepted by `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (`42,775`), toolchain `nanoda` (`44,694`), `con-leche --verified` (`42,778`), `con-ron --verified` (`42,778`), plus standalone `nanoda 0.4.32` (`44,694` declarations, `0` errors).
- **Sandboxed `lake comparator` (`7/7`):** Both the 7-theorem standalone pair (`RegistryChallenge` vs `RegistrySolution`, `lean/comparator.json`) and the full 24-declaration pair (`comparator/Challenge.lean` vs `Earthquake079A`, `comparator/comparator.json`) passed in standard mode, external `nanoda 0.4.32` mode, and `--paranoid` mode (all 6 kernels), alongside a mutated-definition negative control rejected with exit `1`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
