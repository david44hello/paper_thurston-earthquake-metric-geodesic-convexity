/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Asymmetric Metric, Group-Action Slice, Hysteresis, and Quotient Definitions

Pure-Mathlib definitions supporting Theorem 1.1 (`thm:convexity`), Theorem 1.2 (`thm:conv-sym`),
Theorem 1.3 (`thm:existence`), Lemmas 3.1–3.5 (`lem:modulus`, `lem:slice`, `lem:hysteresis`,
`lem:quotient-compact`, `lem:onesided`), and Corollary 3.6 (`cor:interior-reduction`).
-/

@[expose] public section

namespace Earthquake079A

/-- An asymmetric quasi-metric space `(X, d)` satisfying nonnegativity, zero self-distance,
and the oriented triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)`. -/
structure AsymmetricMetric (X : Type) where
  dist : X → X → ℝ
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  dist_self : ∀ x, dist x x = 0
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Moving-basepoint convergence-symmetry: `d(p_n, q_n) → 0 ↔ d(q_n, p_n) → 0`
for all sequences `p, q : ℕ → X`. -/
def IsConvergenceSymmetric {X : Type} (d : X → X → ℝ) : Prop :=
  ∀ p q : ℕ → X,
    Filter.Tendsto (fun n => d (p n) (q n)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n => d (q n) (p n)) Filter.atTop (nhds 0)

/-- Quotient distance `d_Q([u], [v]) = inf_{h ∈ T} d(u, h • v)` for an isometric action of a
subgroup `T ≤ G` on a metric space `X`. -/
noncomputable def quotientDist {X G : Type} [PseudoMetricSpace X] [Group G] [MulAction G X]
    (T : Subgroup G) (u v : X) : ℝ :=
  ⨅ h : T, dist u ((h : G) • v)

/-- Hysteresis crossing record for a curve with `N` simultaneously short curves and threshold
crossing cost `c_0 > 0` (Lemma 3.3). -/
structure HysteresisCurveData where
  /-- Maximum simultaneous short curves `N ≥ 1` (`3g - 3 + n`). -/
  N : ℕ
  N_pos : 0 < N
  /-- Total earthquake length bound `L ≥ 0` (curve has length `≤ L + 1`). -/
  L : ℝ
  L_nonneg : 0 ≤ L
  /-- Positive crossing cost `c_0 > 0` across `[ε_0/2, ε_0]`. -/
  c0 : ℝ
  c0_pos : 0 < c0
  /-- Number of additions `A` and removals `D` of curves across `[0, 1]`. -/
  additions : ℕ
  removals : ℕ
  /-- Integral lower bounds from the Collar Lemma:
  `c_0 · A ≤ N (L + 1)` and `c_0 · (D - N) ≤ N (L + 1)`. -/
  add_cost : c0 * (additions : ℝ) ≤ (N : ℝ) * (L + 1)
  rem_cost : c0 * ((removals : ℝ) - (N : ℝ)) ≤ (N : ℝ) * (L + 1)

/-- Explicit non-vacuous structural envelope capturing the equivariant metric geometry of
augmented Teichmüller space `(X, d_e, d_WP, G)` for Theorem 1.2, Lemmas 3.1, 3.2, 3.4,
Theorem 1.3, Corollary 3.6, and Theorem 1.1. -/
structure EquivariantAugSpace where
  /-- Ambient augmented space `X` (`T̄(S)`). -/
  X : Type
  /-- Symmetric completion metric `d_WP`. -/
  instMetric : MetricSpace X
  /-- Symmetry group `G` (`Mod^+(S)`). -/
  G : Type
  instGroup : Group G
  instAction : MulAction G X
  /-- Isometric action on `d_WP`. -/
  isom_wp : ∀ (g : G) (x y : X), @dist X instMetric.toDist (g • x) (g • y) =
    @dist X instMetric.toDist x y
  /-- Extended asymmetric earthquake metric `d_e` on `X`. -/
  de : AsymmetricMetric X
  /-- Isometric action on `d_e`. -/
  isom_e : ∀ (g : G) (x y : X), de.dist (g • x) (g • y) = de.dist x y
  /-- Coarse comparison constants `C_1, D_1, D_2 > 0` (`(2.2)`):
  `D_1 d_WP - D_2 ≤ d_e ≤ C_1 d_WP`. -/
  C1 : ℝ
  D1 : ℝ
  D2 : ℝ
  C1_pos : 0 < C1
  D1_pos : 0 < D1
  D2_nonneg : 0 ≤ D2
  coarse_upper : ∀ x y, de.dist x y ≤ C1 * @dist X instMetric.toDist x y
  coarse_lower : ∀ x y, D1 * @dist X instMetric.toDist x y - D2 ≤ de.dist x y
  /-- Quotient compactness + Mondello convergence property:
  every sequence `(p_n)` admits a subsequence and group elements `g_n` pulling `p_n` to a limit,
  and `d_e(x_0, q'_n) → 0` implies `d_WP(q'_n, x_0) → 0`. -/
  quotient_lift : ∀ p : ℕ → X, ∃ (φ : ℕ → ℕ) (x0 : X) (g : ℕ → G),
    StrictMono φ ∧
      Filter.Tendsto (fun n => @dist X instMetric.toDist (g n • p (φ n)) x0)
        Filter.atTop (nhds 0)
  fixed_base_conv : ∀ (x0 : X) (q : ℕ → X),
    Filter.Tendsto (fun n => de.dist x0 (q n)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => @dist X instMetric.toDist (q n) x0) Filter.atTop (nhds 0)
  /-- Fixed-basepoint reverse convergence (`d_e(q'_n, x_0) → 0 ⇒ d_WP(q'_n, x_0) → 0`,
  following from the symmetric Collar Lemma lower bound `(2.3)`). -/
  fixed_base_conv_rev : ∀ (x0 : X) (q : ℕ → X),
    Filter.Tendsto (fun n => de.dist (q n) x0) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => @dist X instMetric.toDist (q n) x0) Filter.atTop (nhds 0)
  /-- Orbit discreteness of `G` on `X` (Lemma 3.2(1)). -/
  orbit_discrete : ∀ (g : ℕ → G) (q y : X),
    Filter.Tendsto (fun k => @dist X instMetric.toDist (g k • q) y) Filter.atTop (nhds 0) →
      ∃ K : ℕ, ∀ k ≥ K, g k • q = y

end Earthquake079A
