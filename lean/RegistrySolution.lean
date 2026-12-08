/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Earthquake079A

/-!
# Standalone Solution: Core Engines for Geodesic Convexity of Thurston's Earthquake Metric

Proves all seven pure-Mathlib flagship theorems declared in `RegistryChallenge.lean` directly
from the verified library `Earthquake079A`, using only Lean's three standard foundational
principles (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Earthquake079ARegistry

noncomputable def arcoshR (y : ℝ) : ℝ :=
  Real.log (y + Real.sqrt (y ^ 2 - 1))

noncomputable def artanhR (y : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + y) / (1 - y))

noncomputable def hypHexCaseACosh (la lb L : ℝ) : ℝ :=
  (Real.cosh (L / 2) + Real.cosh (la / 2) * Real.cosh (lb / 2)) /
    (Real.sinh (la / 2) * Real.sinh (lb / 2))

noncomputable def hypHexCaseAOrth (la lb L : ℝ) : ℝ :=
  arcoshR (hypHexCaseACosh la lb L)

noncomputable def hypHexCaseARenorm (la lb L : ℝ) : ℝ :=
  hypHexCaseAOrth la lb L - Real.log (1 / Real.sinh (la / 2)) - Real.log (1 / Real.sinh (lb / 2))

noncomputable def cuspLenCaseA (L : ℝ) : ℝ :=
  2 * Real.log (2 * Real.cosh (L / 4))

noncomputable def hypHexCaseBQ (l L1 L2 : ℝ) : ℝ :=
  Real.cosh (L1 / 2) ^ 2 + Real.cosh (L2 / 2) ^ 2 +
    2 * Real.cosh (L1 / 2) * Real.cosh (L2 / 2) * Real.cosh (l / 2)

noncomputable def hypHexCaseBCosh (l L1 L2 : ℝ) : ℝ :=
  1 + 2 * hypHexCaseBQ l L1 L2 / Real.sinh (l / 2) ^ 2

noncomputable def hypHexCaseBOrth (l L1 L2 : ℝ) : ℝ :=
  arcoshR (hypHexCaseBCosh l L1 L2)

noncomputable def hypHexCaseBRenorm (l L1 L2 : ℝ) : ℝ :=
  hypHexCaseBOrth l L1 L2 - 2 * Real.log (1 / Real.sinh (l / 2))

noncomputable def cuspLenCaseB (L1 L2 : ℝ) : ℝ :=
  2 * Real.log (2 * Real.cosh (L1 / 2) + 2 * Real.cosh (L2 / 2))

noncomputable def hypHexCaseBdQ (l L1 L2 dL1 dL2 : ℝ) : ℝ :=
  (Real.cosh (L1 / 2) + Real.cosh (L2 / 2) * Real.cosh (l / 2)) * Real.sinh (L1 / 2) * dL1 +
    (Real.cosh (L2 / 2) + Real.cosh (L1 / 2) * Real.cosh (l / 2)) * Real.sinh (L2 / 2) * dL2

noncomputable def collarConvexFn (u : ℝ) : ℝ :=
  2 * Real.log (Real.cosh (u / 2)) - u * Real.tanh (u / 2) + 2

noncomputable def collarNegBoundFn (u : ℝ) : ℝ :=
  1 + (2 - u / 2) * Real.tanh (u / 2)

noncomputable def collarOptFn (L u : ℝ) : ℝ :=
  (2 * L + 2 * Real.log (Real.cosh (u / 2))) / Real.tanh (u / 2)

noncomputable def quadCoshLen (d x y : ℝ) : ℝ :=
  (Real.cosh d - Real.tanh x * Real.tanh y) * Real.cosh x * Real.cosh y

noncomputable def quadLen (d x y : ℝ) : ℝ :=
  arcoshR (quadCoshLen d x y)

noncomputable def quadDerivCoeff (d x y : ℝ) : ℝ :=
  Real.sinh d * Real.cosh x * Real.cosh y / Real.sinh (quadLen d x y)

noncomputable def quadCosFactorA (d x y : ℝ) : ℝ :=
  (Real.tanh x - Real.tanh y / Real.cosh d) /
    (1 - Real.tanh x * Real.tanh y / Real.cosh d)

noncomputable def quadCosAngle (d x y : ℝ) : ℝ :=
  quadCosFactorA d x y * (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y))

noncomputable def archTwistIntegrand (delta u : ℝ) : ℝ :=
  (u * Real.tanh (u / 2) - 2) / (2 * delta * Real.cosh (u / 2))

noncomputable def archUStar (delta : ℝ) : ℝ :=
  Real.log (4 * Real.log (2 / delta))

noncomputable def archLStar (delta : ℝ) : ℝ :=
  delta * Real.cosh (archUStar delta / 2)

noncomputable def archRadialCost (delta : ℝ) : ℝ :=
  4 * delta * Real.log (2 / delta) * Real.sinh (archUStar delta / 2)

noncomputable def competitorRadialLower (delta : ℝ) : ℝ :=
  4 * archLStar delta * Real.log (2 / archLStar delta) +
    2 * archLStar delta * Real.log (Real.log (2 / archLStar delta)) +
    6 * archLStar delta

noncomputable def footpointCircleInt (R a m : ℝ) : ℝ :=
  2 * R ^ 2 * m / (R ^ 2 - a ^ 2 + m ^ 2)

noncomputable def killingField (a b x : ℝ) : ℝ :=
  (x - a) * (b - x) / (b - a)

theorem thm_simple_arc_derivative_inequality :
    (∀ la lb L M dL : ℝ, 0 < la → 0 < lb → 0 ≤ L → 0 ≤ M → dL ≤ M * L →
      L / 2 < hypHexCaseARenorm la lb L ∧
      HasDerivAt (fun x => hypHexCaseAOrth la lb x)
        (Real.sinh (L / 2) /
          (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L))) L ∧
      dL * (Real.sinh (L / 2) /
        (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L))) ≤
        M * hypHexCaseARenorm la lb L ∧
      (0 < M → dL * (Real.sinh (L / 2) /
        (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L))) <
        M * hypHexCaseARenorm la lb L) ∧
      2 * Real.log 2 ≤ cuspLenCaseA L ∧ L / 2 < cuspLenCaseA L) ∧
    (∀ l L1 L2 M dL1 dL2 : ℝ, 0 < l → 0 ≤ L1 → 0 ≤ L2 → 0 ≤ M →
      dL1 ≤ M * L1 → dL2 ≤ M * L2 →
      max L1 L2 < hypHexCaseBRenorm l L1 L2 ∧
      Real.tanh (hypHexCaseBOrth l L1 L2 / 2) *
        (hypHexCaseBdQ l L1 L2 dL1 dL2 / hypHexCaseBQ l L1 L2) ≤
        M * hypHexCaseBRenorm l L1 L2 ∧
      (0 < M → Real.tanh (hypHexCaseBOrth l L1 L2 / 2) *
        (hypHexCaseBdQ l L1 L2 dL1 dL2 / hypHexCaseBQ l L1 L2) <
        M * hypHexCaseBRenorm l L1 L2) ∧
      4 * Real.log 2 ≤ cuspLenCaseB L1 L2 ∧ max L1 L2 < cuspLenCaseB L1 L2) :=
  Earthquake079A.lem_2_1_simple_arc

theorem thm_collar_convexity_and_angle_optimization :
    StrictAntiOn collarConvexFn (Set.Ici (0 : ℝ)) ∧
    Filter.Tendsto collarConvexFn Filter.atTop (nhds (2 - 2 * Real.log 2)) ∧
    (∀ M u : ℝ, 0 < M → 0 ≤ u →
      (M + (2 - 2 * Real.log 2) + u) * Real.tanh (u / 2) - 2 ≤
        M + 2 * Real.log (Real.cosh (u / 2))) ∧
    (∀ u : ℝ, 0 ≤ u → collarNegBoundFn u < 1995 / 1000) ∧
    (∀ L u : ℝ, 0 < L → 0 < u → 2 * L + Real.log L + 1 < collarOptFn L u) ∧
    (∀ L : ℝ, 10 ≤ L →
      collarOptFn L (Real.log (4 * L)) ≤ 2 * L + Real.log L + 1 + Real.log L / L) :=
  Earthquake079A.lem_4_4_elem_collar

theorem thm_quadrilateral_inversion_and_derivative :
    (∀ d x y : ℝ, 0 < d →
      1 < quadCoshLen d x y ∧
      Real.tanh (d / 2) < quadDerivCoeff d x y ∧
      quadDerivCoeff d x y < 1 / Real.tanh (d / 2) ∧
      |quadDerivCoeff d x y - 1| < 2 / (Real.exp d - 1)) ∧
    (∀ d x y : ℝ, 0 < d → 800 < Real.cosh d →
      |quadCosFactorA d x y - Real.tanh x| < (1 / (Real.cosh d - 1)) * (1 / Real.cosh x ^ 2) ∧
      |quadCosAngle d x y - Real.tanh x| < 3 * Real.exp (-d) * (1 / Real.cosh x ^ 2) ∧
      |quadCosAngle d x y| < 1 ∧
      |artanhR (quadCosAngle d x y) - x| < 4 * Real.exp (-d)) ∧
    (∀ w s u : ℝ, 0 < w →
      Real.sinh (|s| / 2) = Real.tanh w * Real.sinh (|u| / 2) → |s| ≤ |u|) :=
  Earthquake079A.lem_4_2_collar_geom

theorem thm_cosh_arch_integrals_and_shortening :
    (∀ delta uMin uStar : ℝ, 0 < delta →
      (∀ u : ℝ, HasDerivAt (fun t => -t / (delta * Real.cosh (t / 2)))
        (archTwistIntegrand delta u) u) ∧
      (∫ u in uMin..uStar, archTwistIntegrand delta u) =
        (uMin / Real.cosh (uMin / 2) - uStar / Real.cosh (uStar / 2)) / delta) ∧
    (∀ delta u : ℝ, 0 < delta →
      2 * Real.log (2 / (delta * Real.cosh (u / 2))) + 2 * Real.log (Real.cosh (u / 2)) =
        2 * Real.log (2 / delta)) ∧
    Filter.Tendsto
      (fun delta => (archRadialCost delta - competitorRadialLower delta) / archLStar delta)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-8)) ∧
    (∀ C_err : ℝ, 0 ≤ C_err →
      ∀ᶠ delta in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (archRadialCost delta - competitorRadialLower delta) +
          (8 / 100) * archLStar delta + C_err * delta ≤ -(79 / 10) * archLStar delta) :=
  ⟨Earthquake079A.thm_1_4_repulsion.1, Earthquake079A.thm_1_4_repulsion.2.1,
    Earthquake079A.thm_1_4_repulsion.2.2.1, Earthquake079A.thm_1_4_repulsion.2.2.2.1⟩

theorem thm_asymmetric_metric_modulus_and_onesided :
    (∀ (X : Type) (de dwp : X → X → ℝ) (D1 D2 : ℝ),
      0 < D1 → 0 ≤ D2 →
      (∀ p q, 0 ≤ de p q) → (∀ p q, 0 ≤ dwp p q) →
      (∀ p q, D1 * dwp p q - D2 ≤ de p q) →
      (∀ p q : ℕ → X,
        Filter.Tendsto (fun n => de (p n) (q n)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => dwp (p n) (q n)) Filter.atTop (nhds 0)) →
      ∃ ω : ℝ → ℝ, MonotoneOn ω (Set.Ici 0) ∧ (∀ δ ≥ 0, 0 ≤ ω δ) ∧
        Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        (∀ p q, dwp p q ≤ ω (de p q))) ∧
    (∀ (X : Type) (d : X → X → ℝ) (η : ℝ → X) (a b L : ℝ),
      a ≤ b → (∀ x, d x x = 0) → (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ s ∈ Set.Icc a b, ContinuousOn (fun u => d (η s) (η u)) (Set.Icc s b)) →
      (∀ t ∈ Set.Ico a b, ∃ h0 > 0, ∀ h, 0 < h → h ≤ min h0 (b - t) →
        d (η t) (η (t + h)) ≤ L * h) →
      ∀ s t, a ≤ s → s ≤ t → t ≤ b → d (η s) (η t) ≤ L * (t - s)) :=
  ⟨Earthquake079A.lem_3_1_modulus.1, fun _ d η a b L hab hself htri hcont hloc =>
    Earthquake079A.lem_3_5_onesided d η a b L hab hself htri hcont hloc⟩

theorem thm_slice_balls_and_quotient_metric :
    (∀ (X G : Type) [MetricSpace X] [Group G] [MulAction G X] (w : X),
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ g : ℕ → G, Filter.Tendsto (fun k => dist (g k • w) w) Filter.atTop (nhds 0) →
        ∃ K : ℕ, ∀ k ≥ K, g k • w = w) →
      ∃ r > 0, ∀ (g : G) (u v : X),
        dist u w < r → dist v w < r → g • u = v → g • w = w) ∧
    (∀ (X G : Type) [MetricSpace X] [Group G] [MulAction G X] (T : Subgroup G),
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ (g : ℕ → T) (q y : X),
        Filter.Tendsto (fun k => dist ((g k : G) • q) y) Filter.atTop (nhds 0) →
        ∃ K : ℕ, ∀ k ≥ K, (g k : G) • q = y) →
      ∀ u v z : X,
        0 ≤ (⨅ h : T, dist u ((h : G) • v)) ∧
        (⨅ h : T, dist u ((h : G) • v)) = (⨅ h : T, dist v ((h : G) • u)) ∧
        (⨅ h : T, dist u ((h : G) • z)) ≤
          (⨅ h : T, dist u ((h : G) • v)) + (⨅ h : T, dist v ((h : G) • z)) ∧
        (⨅ h : T, dist u ((h : G) • v)) ≤ dist u v ∧
        ((⨅ h : T, dist u ((h : G) • v)) = 0 ↔ ∃ h : T, u = (h : G) • v)) :=
  ⟨Earthquake079A.lem_3_2_slice.1, Earthquake079A.lem_3_4_quotient_compact.1⟩

theorem thm_fenchel_subadditivity_and_footpoint_cancellation :
    (∀ l L2 L3 : ℝ, 0 < L2 → 0 < L3 →
      (hypHexCaseACosh L2 L3 l - hypHexCaseACosh L2 L3 0) / hypHexCaseACosh L2 L3 0 ≤
        Real.sinh (l / 4) ^ 2) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 / 4 →
      Real.exp x * (1 + y) ≤ 1 + 2 * (x + y)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (H : V → ℝ → ℝ) (MS : ℝ),
      (∀ a b v1 v2 s1 s2, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 ≤ s1 → 0 ≤ s2 →
        H (a • v1 + b • v2) (a * s1 + b * s2) ≤ a * H v1 s1 + b * H v2 s2) →
      (∀ t v s, 0 ≤ t → 0 ≤ s → H (t • v) (t * s) = t * H v s) →
      H 0 1 ≤ MS → ∀ v s1 s2, 0 ≤ s1 → s1 ≤ s2 → H v s2 ≤ H v s1 + MS * (s2 - s1)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (ω : V → V → ℝ)
      (normTh h0 : V → ℝ) (hStar : ℝ),
      (∀ r w v, ω (r • w) v = r * ω w v) →
      (∀ w, 0 ≤ normTh w) →
      (∀ r w, 0 ≤ r → normTh (r • w) = r * normTh w) →
      (∀ r w, 0 ≤ r → r ≤ 1 → normTh w ≤ 1 → r * h0 w + (1 - r) * hStar ≤ h0 (r • w)) →
      ∀ (v : V) (s M : ℝ), 0 ≤ s →
        (∀ w, normTh w < 1 → ω w v + s * h0 w ≤ M) →
        ∀ w, normTh w ≤ 1 → ω w v + s * h0 w ≤ M) ∧
    (∀ R r' : ℝ, 0 < r' → r' < R →
      HasDerivAt (fun m => footpointCircleInt R r' m) (2 * R ^ 2 / (R ^ 2 - r' ^ 2)) 0) ∧
    (∀ a b y r' sinPsi : ℝ, a < 0 → 0 < b → 0 < r' → r' < y → -a * b = y ^ 2 →
      0 < sinPsi → b - a = 2 * y / sinPsi →
      |killingField a b (-r') + killingField a b r'| = (y ^ 2 - r' ^ 2) / y * sinPsi ∧
      |killingField a b (-r') + killingField a b r'| < y * sinPsi) :=
  ⟨Earthquake079A.prop_4_1_bers_pants.1,
    Earthquake079A.prop_4_1_bers_pants.2.1,
    Earthquake079A.lem_4_6_MS_bound.1,
    Earthquake079A.thm_4_7_fenchel.1,
    Earthquake079A.lem_5_1_lift.1,
    Earthquake079A.lem_5_1_lift.2.1⟩

end Earthquake079ARegistry
