# Audit Notes (`Earthquake079A`)

## 1. Source Text Frozen Reference

- **Paper:** *Thurston's earthquake metric on Teichmüller space is geodesically convex* (`v1.02`, 33 pp., 4 figures)
- **Public TeX (`1,429` lines, MD5 `7e65c4adc1cd15075eb62ab9c053d445`):** `earthquake_079A_v1.02.tex`
- **Public PDF (MD5 `818c40e5faa4834be83880fcfbfe3ce7`):** `earthquake_079A_v1.02_818c40e5.pdf`
- **Zenodo Concept DOI:** `10.5281/zenodo.24971789` (`v1.02` DOI `10.5281/zenodo.24971790`) | **Hexagon:** `2612.00799`

## 2. Foundational Purity and Scope

- **Zero custom Lean axioms, zero `native_decide`, zero proof holes** across `lean/Earthquake079A/` and `lean/RegistrySolution.lean`. Every declaration in `Earthquake079A.Paper.Statements` (24 declarations) and `Earthquake079ARegistry` (7 flagship theorems) depends strictly on Lean's three standard foundational principles (`propext`, `Classical.choice`, `Quot.sound`).
- **`RegistryChallenge.lean` and `comparator/Challenge.lean`** are statement-side Comparator challenge scaffolds containing the expected 7 and 24 deliberate open `sorry` placeholders, respectively.
- **Standalone Palomar Flagships (`lean/RegistryChallenge.lean`):** All seven flagship theorems are stated and proved 100% unconditionally in pure Mathlib types with zero custom structures and zero external hypotheses.
- **Classical External Teichmüller / Hyperbolic-Surface Bridges Outside Mathlib `v4.35.0`:** Mathlib `v4.35.0` does not yet formalize Teichmüller spaces of finite-type hyperbolic surfaces, Fenchel–Nielsen coordinates, measured geodesic laminations, mapping class groups, Weil–Petersson augmented Teichmüller space, Deligne–Mumford compactification, or Wolpert's symplectic form. Accordingly, the paper's classical external geometric bridges (Thurston's stretch/earthquake norm duality, Kerckhoff's cosine formula and earthquake analyticity, Wolpert's symplectic formula, Buser's Collar Lemma and right-angled hexagon identities on hyperbolic surfaces, Bers's pants-decomposition constant, Abikoff–Masur augmented Teichmüller space, Mondello's convergence criterion, Huang–Ohshika–Pan–Papadopoulos global earthquake metric comparisons, Rademacher's theorem on Finsler manifolds, and Rockafellar's finite-dimensional Fenchel–Rockafellar strong duality) are outside the formalized core scope. In the companion 24-declaration library, results invoking these ambient geometric structures are assembled over five explicit, concrete, proved non-vacuous structural envelopes (`EquivariantAugSpace`, `HysteresisCurveData`, `BersPantsChartData`, `SymplecticPolarSystem`, `ArchShorteningData`).

## 3. Sharpness and Proof Notes

- In **Lemma 4.4(3)** (`lem_4_4_elem_collar`), the lower bound `Φ_L(u) > 2L + log L + 1` is proved strictly for all `L > 0` and all `u > 0` with zero negative error term (combining `2 log cosh(u/2) > u - 2 log 2`, `coth(u/2) > 1 + 2 e^{-u}`, and `t ≥ 1 + log t` at `t = 4 L e^{-u}`), while the matching upper bound at `u = log(4L)` is proved explicitly with constant `1` (`≤ 2L + log L + 1 + (log L)/L`) for all `L ≥ 10`.
- In **Lemma 4.2** (`lem_4_2_collar_geom`), `|cos θ| < 1` is proved identically for all `d > 0` and all `x, y ∈ ℝ` via the exact algebraic identity `(1 - A(x,y)^2) cosh^2 ℓ_j - 1 = sinh^2 d · cosh^2 y > 0`.
- **Conjecture 6.1** (`conj:uniqueness`, TeX lines 1222–1224) is an open uniqueness conjecture and is marked `NOT COUNTED` in `CLAIM_MAP.tsv`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
