/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Earthquake079A.Defs.AsymmetricMetric
public import Earthquake079A.Defs.FenchelDuality
public import Earthquake079A.Defs.HyperbolicCollar
public import Earthquake079A.Proofs.AsymmetricMetric
public import Earthquake079A.Proofs.CollarAndQuadrilateral
public import Earthquake079A.Proofs.CoshArchAndRepulsion
public import Earthquake079A.Proofs.FenchelAndSplitting
public import Earthquake079A.Proofs.SimpleArc

/-!
# Formal Statements for All 19 Numbered Results and 5 Non-Vacuity Witnesses (`Earthquake079A`)

Matches `comparator/Challenge.lean` declaration-for-declaration (24 declarations total:
Theorems 1.1–1.4, Lemma 2.1, Lemmas 3.1–3.5, Corollary 3.6, Proposition 4.1, Lemmas 4.2–4.4,
Theorem 4.5, Lemma 4.6, Theorem 4.7, Lemma 5.1, plus 5 structure non-vacuity witnesses).
All proofs live in `Earthquake079A.Proofs.*`.
-/

@[expose] public section

namespace Earthquake079A

/-- Theorem 1.1 (`thm:convexity`): Geodesic convexity synthesis combining augmented existence,
boundary avoidance, and interior bi-Lipschitz unit-speed parametrization. -/
theorem thm_1_1_convexity (E : EquivariantAugSpace) :
    ∀ (γ : ℝ → E.X) (L K : ℝ) (P : E.X → Prop),
      0 ≤ L → 0 ≤ K →
      E.de.dist (γ 0) (γ 1) = L →
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → E.de.dist (γ s) (γ t) ≤ L * (t - s)) →
      (∀ t, 0 ≤ t → t ≤ 1 → ¬ P (γ t) →
        ∀ s, 0 ≤ s → s ≤ 1 → ¬ P (γ s) →
          @dist E.X E.instMetric.toDist (γ s) (γ t) ≤
            K * E.de.dist (γ s) (γ t)) →
      (∀ t, 0 ≤ t → t ≤ 1 → ¬ P (γ t)) →
      let γL : ℝ → E.X := fun u => if L = 0 then γ 0 else γ (u / L)
      (∀ u, 0 ≤ u → u ≤ L → ¬ P (γL u)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L → E.de.dist (γL s) (γL t) = t - s) ∧
      (∀ s t, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L →
        @dist E.X E.instMetric.toDist (γL s) (γL t) ≤ K * |t - s|) :=
  proof_thm_1_1_convexity E

/-- Theorem 1.2 (`thm:conv-sym`): Moving-basepoint convergence-symmetry and uniform small-scale
equivalence `d̄_e(p_n, q_n) → 0 ↔ d̄_WP(p_n, q_n) → 0 ↔ d̄_e(q_n, p_n) → 0`. -/
theorem thm_1_2_conv_sym (E : EquivariantAugSpace) :
    (∀ p q : ℕ → E.X,
      (Filter.Tendsto (fun n => E.de.dist (p n) (q n)) Filter.atTop (nhds 0) ↔
        Filter.Tendsto (fun n => @dist E.X E.instMetric.toDist (p n) (q n))
          Filter.atTop (nhds 0)) ∧
      (Filter.Tendsto (fun n => @dist E.X E.instMetric.toDist (p n) (q n))
          Filter.atTop (nhds 0) ↔
        Filter.Tendsto (fun n => E.de.dist (q n) (p n)) Filter.atTop (nhds 0))) ∧
    IsConvergenceSymmetric E.de.dist :=
  proof_thm_1_2_conv_sym E

/-- Theorem 1.3 (`thm:existence`): Simultaneous single-index orbit-discreteness junction gluing
and exact `L`-speed geodesic equality certification on augmented Teichmüller space. -/
theorem thm_1_3_existence (E : EquivariantAugSpace) :
    (∀ (m : ℕ) (g : Fin m → ℕ → E.G) (q y : Fin m → E.X),
      (∀ i, Filter.Tendsto
        (fun k => @dist E.X E.instMetric.toDist
          (@SMul.smul E.G E.X E.instAction.toSMul (g i k) (q i)) (y i))
        Filter.atTop (nhds 0)) →
      ∃ n0 : ℕ, ∀ i,
        @SMul.smul E.G E.X E.instAction.toSMul (g i n0) (q i) = y i) ∧
    (∀ (γ : ℝ → E.X) (L : ℝ), 0 ≤ L →
      E.de.dist (γ 0) (γ 1) = L →
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → E.de.dist (γ s) (γ t) ≤ L * (t - s)) →
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → E.de.dist (γ s) (γ t) = L * (t - s)) :=
  proof_thm_1_3_existence E

/-- Theorem 1.4 (`thm:repulsion`): Universal boundary repulsion via the hyperbolic-cosine arch:
exact arch twist antiderivative/integral, arch log cancellation, asymptotic `-8` radial gain,
strict `-7.9 ℓ_*` shortening, and impossibility of boundary-touching minimality. -/
theorem thm_1_4_repulsion :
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
          (8 / 100) * archLStar delta + C_err * delta ≤ -(79 / 10) * archLStar delta) ∧
    (∀ (S : ArchShorteningData),
      (∃ δ : ℝ, 0 < δ ∧ δ ≤ S.delta0 ∧
        S.archTotalLen δ - S.approxLen δ ≤ -(79 / 10) * archLStar δ) ∧
      (∀ D : ℝ,
        (∀ δ, 0 < δ → δ ≤ S.delta0 → S.approxLen δ ≤ D + 2 * δ ^ 10) →
        (∀ δ, 0 < δ → δ ≤ S.delta0 → D ≤ S.archTotalLen δ + 2 * δ ^ 10) →
        False)) :=
  proof_thm_1_4_repulsion

/-- Lemma 2.1 (`lem:simple-arc`): Exact constant-free simple-arc derivative inequality in
Cases A and B, sinh-renormalized positivity, strictness when `M > 0`, and cusp lower bounds. -/
theorem lem_2_1_simple_arc :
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
  proof_lem_2_1_simple_arc

/-- Lemma 3.1 (`lem:modulus`): Uniform small-scale modulus `ω` with `d_WP ≤ ω(d_e)` and
`ω(δ) → 0` as `δ → 0⁺`. -/
theorem lem_3_1_modulus :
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
    (∀ E : EquivariantAugSpace,
      ∃ ω : ℝ → ℝ, MonotoneOn ω (Set.Ici 0) ∧ (∀ δ ≥ 0, 0 ≤ ω δ) ∧
        Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        (∀ p q : E.X, @dist E.X E.instMetric.toDist p q ≤ ω (E.de.dist p q))) :=
  proof_lem_3_1_modulus

/-- Lemma 3.2 (`lem:slice`): Orbit discreteness implies slice-ball stabilizer radius `r(w) > 0`. -/
theorem lem_3_2_slice :
    (∀ (X G : Type) [MetricSpace X] [Group G] [MulAction G X] (w : X),
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ g : ℕ → G, Filter.Tendsto (fun k => dist (g k • w) w) Filter.atTop (nhds 0) →
        ∃ K : ℕ, ∀ k ≥ K, g k • w = w) →
      ∃ r > 0, ∀ (g : G) (u v : X),
        dist u w < r → dist v w < r → g • u = v → g • w = w) ∧
    (∀ (E : EquivariantAugSpace) (w : E.X),
      ∃ r > 0, ∀ (g : E.G) (u v : E.X),
        @dist E.X E.instMetric.toDist u w < r →
        @dist E.X E.instMetric.toDist v w < r →
        @SMul.smul E.G E.X E.instAction.toSMul g u = v →
        @SMul.smul E.G E.X E.instAction.toSMul g w = w) :=
  proof_lem_3_2_slice

/-- Lemma 3.3 (`lem:hysteresis`): Hysteresis crossing partition bound
`1 + additions + removals ≤ 1 + N + ⌊2 N (L + 1) / c_0⌋`. -/
theorem lem_3_3_hysteresis (H : HysteresisCurveData) :
    1 + H.additions + H.removals ≤
      1 + H.N + Nat.floor (2 * (H.N : ℝ) * (H.L + 1) / H.c0) :=
  proof_lem_3_3_hysteresis H

/-- Lemma 3.4 (`lem:quotient-compact`): Exact quotient metric `d_Q([u], [v]) = inf_{h ∈ T} d(u, h•v)`
and `1`-Lipschitz projection `q` for discrete-orbit isometric subgroup actions. -/
theorem lem_3_4_quotient_compact :
    (∀ (X G : Type) [MetricSpace X] [Group G] [MulAction G X] (T : Subgroup G),
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ (g : ℕ → T) (q y : X),
        Filter.Tendsto (fun k => dist ((g k : G) • q) y) Filter.atTop (nhds 0) →
        ∃ K : ℕ, ∀ k ≥ K, (g k : G) • q = y) →
      ∀ u v z : X,
        0 ≤ quotientDist T u v ∧
        quotientDist T u v = quotientDist T v u ∧
        quotientDist T u z ≤ quotientDist T u v + quotientDist T v z ∧
        quotientDist T u v ≤ dist u v ∧
        (quotientDist T u v = 0 ↔ ∃ h : T, u = (h : G) • v)) ∧
    (∀ (E : EquivariantAugSpace) (T : @Subgroup E.G E.instGroup),
      letI : MetricSpace E.X := E.instMetric
      letI : Group E.G := E.instGroup
      letI : MulAction E.G E.X := E.instAction
      ∀ u v z : E.X,
        0 ≤ quotientDist T u v ∧
        quotientDist T u v = quotientDist T v u ∧
        quotientDist T u z ≤ quotientDist T u v + quotientDist T v z ∧
        quotientDist T u v ≤ dist u v ∧
        (quotientDist T u v = 0 ↔ ∃ h : T, u = (h : E.G) • v)) :=
  proof_lem_3_4_quotient_compact

/-- Lemma 3.5 (`lem:onesided`): One-sided metric derivative integration on any asymmetric
quasi-metric space. -/
theorem lem_3_5_onesided
    {X : Type} (d : X → X → ℝ) (η : ℝ → X) (a b L : ℝ)
    (hab : a ≤ b)
    (hself : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hcont : ∀ s ∈ Set.Icc a b, ContinuousOn (fun u => d (η s) (η u)) (Set.Icc s b))
    (hloc : ∀ t ∈ Set.Ico a b, ∃ h0 > 0, ∀ h, 0 < h → h ≤ min h0 (b - t) →
      d (η t) (η (t + h)) ≤ L * h) :
    ∀ s t, a ≤ s → s ≤ t → t ≤ b → d (η s) (η t) ≤ L * (t - s) :=
  proof_lem_3_5_onesided d η a b L hab hself htri hcont hloc

/-- Corollary 3.6 (`cor:interior-reduction`): Interior Finsler geodesic reduction giving
`K`-Lipschitz regularity and exact unit right-hand metric speed. -/
theorem cor_3_6_interior_reduction
    {X : Type} [PseudoMetricSpace X] (de : AsymmetricMetric X)
    (γ : ℝ → X) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hgeod : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → de.dist (γ s) (γ t) = t - s)
    (hbilip : ∀ s t, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L →
      dist (γ s) (γ t) ≤ K * de.dist (γ s) (γ t)) :
    (∀ s t, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L → dist (γ s) (γ t) ≤ K * |t - s|) ∧
    (∀ t h, 0 ≤ t → 0 < h → t + h ≤ L → de.dist (γ t) (γ (t + h)) / h = 1) :=
  proof_cor_3_6_interior_reduction de γ L K hL hK hgeod hbilip

/-- Proposition 4.1 (`prop:bers-pants`): Type-I seam ratio `≤ sinh²(ℓ/4)`, exponential
bootstrap `e^x (1 + y) ≤ 1 + 2(x + y)`, and one-sided closed-curve Thurston-norm comparison
`M_z ≤ (1 + C_3^* ℓ²) M_X` and `M_X ≤ (1 + 2 C_3^* ℓ²) M_z`. -/
theorem prop_4_1_bers_pants :
    (∀ l L2 L3 : ℝ, 0 < L2 → 0 < L3 →
      (hypHexCaseACosh L2 L3 l - hypHexCaseACosh L2 L3 0) / hypHexCaseACosh L2 L3 0 ≤
        Real.sinh (l / 4) ^ 2) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 / 4 →
      Real.exp x * (1 + y) ≤ 1 + 2 * (x + y)) ∧
    (∀ (B : BersPantsChartData) (l : ℝ), 0 < l → l ≤ B.l0 →
      B.normZ ≤ (1 + 2 * (B.C3 + B.C3'') * l ^ 2) * B.normX ∧
      B.normX ≤ (1 + 4 * (B.C3 + B.C3'') * l ^ 2) * B.normZ) :=
  proof_prop_4_1_bers_pants

/-- Lemma 4.2 (`lem:collar-geom`): Hyperbolic quadrilateral derivative coefficient
`tanh(d/2) < c_j < coth(d/2)` and `|c_j - 1| < 2 / (e^d - 1)`, exact shear inversion
`|cos θ - tanh x| < 3 e^{-d} sech² x` and `|artanh(cos θ) - x| < 4 e^{-d}` for `cosh d > 800`,
and sub-collar arclength shift bound `|s| ≤ |u|`. -/
theorem lem_4_2_collar_geom :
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
  proof_lem_4_2_collar_geom

/-- Lemma 4.3 (`lem:gap-comp`): Radial-speed bracket `(4.1)` for shear-shifted curves and
sign-independent linear comparison `(1 + η)x ≤ (1 - ε)x + 2ε L` for `x ≤ L, |η| ≤ ε`. -/
theorem lem_4_3_gap_comp :
    (∀ u l g : ℝ, 0 < l → l ≤ 1 / 10 → 8 * l ≤ |u| →
      |u| + l / 2 < g → g < |u| + 7 * l / 2 →
      Real.tanh (|u| / 2) < Real.tanh (|u| / 2 + l / 4) ∧
      Real.tanh (|u| / 2 + l / 4) < Real.tanh (g / 2) ∧
      Real.tanh (g / 2) < Real.tanh (|u| / 2 + 7 * l / 4) ∧
      Real.tanh (|u| / 2 + 7 * l / 4) < Real.tanh (|u| / 2) + 2 * l) ∧
    (∀ x L η ε : ℝ, 0 ≤ L → x ≤ L → |η| ≤ ε → 0 ≤ ε →
      (1 + η) * x ≤ (1 - ε) * x + 2 * ε * L) :=
  proof_lem_4_3_gap_comp

/-- Lemma 4.4 (`lem:elem-collar`): Elementary collar convexity, negative-twist `< 1.995` bound,
and exact angle-optimization lower and upper bounds for `Φ_L(u)`. -/
theorem lem_4_4_elem_collar :
    StrictAntiOn collarConvexFn (Set.Ici (0 : ℝ)) ∧
    Filter.Tendsto collarConvexFn Filter.atTop (nhds (2 - 2 * Real.log 2)) ∧
    (∀ M u : ℝ, 0 < M → 0 ≤ u →
      (M + (2 - 2 * Real.log 2) + u) * Real.tanh (u / 2) - 2 ≤
        M + 2 * Real.log (Real.cosh (u / 2))) ∧
    (∀ u : ℝ, 0 ≤ u → collarNegBoundFn u < 1995 / 1000) ∧
    (∀ L u : ℝ, 0 < L → 0 < u → 2 * L + Real.log L + 1 < collarOptFn L u) ∧
    (∀ L : ℝ, 10 ≤ L →
      collarOptFn L (Real.log (4 * L)) ≤ 2 * L + Real.log L + 1 + Real.log L / L) :=
  proof_lem_4_4_elem_collar

/-- Theorem 4.5 (`thm:collar-split`): Bers-adapted moving-basepoint collar `ℓ¹`-splitting
(both pure complementary bound and full radial + twist `ℓ¹`-splitting). -/
theorem thm_4_5_collar_split (S : SymplecticPolarSystem) :
    ∀ (vX : S.V) (dl dtheta l C8 normS : ℝ),
      0 < l → l ≤ 1 / 10 → 0 ≤ C8 → C8 * l ^ 2 ≤ 1 →
      (∀ w : S.V, S.normTh w ≤ 1 → (1 - C8 * l ^ 2) * S.pairing w vX ≤ normS) →
      (∀ w : S.V, S.normTh w ≤ 1 →
        (1 - C8 * l ^ 2) * S.pairing w vX + 2 * Real.log (2 / l) * |dl| + l ^ 2 * dtheta ≤ normS) →
      (1 - C8 * l ^ 2) * S.normE vX ≤ normS ∧
      (1 - C8 * l ^ 2) * S.normE vX + 2 * Real.log (2 / l) * |dl| + l ^ 2 * dtheta ≤ normS :=
  proof_thm_4_5_collar_split S

/-- Lemma 4.6 (`lem:MS-bound`): Convex positively 1-homogeneous subadditivity
`H_eff(v, s_2) ≤ H_eff(v, s_1) + M_S (s_2 - s_1)` from `H_eff(0, 1) ≤ M_S`. -/
theorem lem_4_6_MS_bound :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (H : V → ℝ → ℝ) (MS : ℝ),
      IsJointlyConvex H → IsPosHomog1 H → H 0 1 ≤ MS →
      ∀ v s1 s2, 0 ≤ s1 → s1 ≤ s2 → H v s2 ≤ H v s1 + MS * (s2 - s1)) ∧
    (∀ (S : SymplecticPolarSystem) (v : S.V) (s1 s2 : ℝ),
      0 ≤ s1 → s1 ≤ s2 → S.Heff v s2 ≤ S.Heff v s1 + S.MS * (s2 - s1)) :=
  proof_lem_4_6_MS_bound

/-- Theorem 4.7 (`thm:fenchel`): Pointwise symplectic Fenchel duality: open-ball dual supremum
reduction `sup_{‖w‖ < 1} = sup_{‖w‖ ≤ 1}`, monotonicity and coercivity of `H_eff`, and the
uniform angle-constrained primal upper bound `(4.4)`. -/
theorem thm_4_7_fenchel :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (ω : V → V → ℝ)
      (normTh h0 : V → ℝ) (hStar : ℝ),
      (∀ r w v, ω (r • w) v = r * ω w v) →
      (∀ w, 0 ≤ normTh w) →
      (∀ r w, 0 ≤ r → normTh (r • w) = r * normTh w) →
      (∀ r w, 0 ≤ r → r ≤ 1 → normTh w ≤ 1 → r * h0 w + (1 - r) * hStar ≤ h0 (r • w)) →
      ∀ (v : V) (s M : ℝ), 0 ≤ s →
        (∀ w, normTh w < 1 → ω w v + s * h0 w ≤ M) →
        ∀ w, normTh w ≤ 1 → ω w v + s * h0 w ≤ M) ∧
    (∀ (S : SymplecticPolarSystem) (v : S.V) (s1 s2 : ℝ),
      0 ≤ s1 → s1 ≤ s2 →
      S.Heff v s1 ≤ S.Heff v s2 ∧
      max (S.normE v) ((2 * Real.log 2) * s1) ≤ S.Heff v s1) ∧
    (∀ (S : SymplecticPolarSystem) (v : S.V) (s u l C7 CS Htilde : ℝ),
      0 ≤ s → 0 < l → 0 < u → 0 < C7 → 3 * C7 * l ≤ 1 / 4 → 4 * C7 ≤ CS →
      (1 - 3 * C7 * l) * Htilde ≤
        S.Heff v (s / Real.tanh (u / 2)) + C7 * S.MStar * l * s / Real.tanh (u / 2) →
      0 ≤ S.MStar →
      0 ≤ S.Heff v s →
      Htilde ≤ (1 + CS * l) * S.Heff v s +
        2 * S.MS * (1 / Real.tanh (u / 2) - 1) * s +
        (2 * C7 * S.MStar) * l / Real.tanh (u / 2) * s) :=
  proof_thm_4_7_fenchel

/-- Lemma 5.1 (`lem:lift` & Appendix B): Exact finite-boundary footpoint intersection
derivative `2 R² / (R² - r'²)`, Killing-field `(a_m + b_m)x` cancellation at `±r'`, and
outer-shell displacement bound `cosh Δs ≤ 2 cosh 1 → |Δs| < 2`. -/
theorem lem_5_1_lift :
    (∀ R r' : ℝ, 0 < r' → r' < R →
      HasDerivAt (fun m => footpointCircleInt R r' m) (2 * R ^ 2 / (R ^ 2 - r' ^ 2)) 0) ∧
    (∀ a b y r' sinPsi : ℝ, a < 0 → 0 < b → 0 < r' → r' < y → -a * b = y ^ 2 →
      0 < sinPsi → b - a = 2 * y / sinPsi →
      |killingField a b (-r') + killingField a b r'| = (y ^ 2 - r' ^ 2) / y * sinPsi ∧
      |killingField a b (-r') + killingField a b r'| < y * sinPsi) ∧
    (∀ Δs : ℝ, Real.cosh Δs ≤ 2 * Real.cosh 1 → |Δs| < 2) :=
  proof_lem_5_1_lift

/-- Non-vacuity witness 1: `EquivariantAugSpace` is inhabited. -/
theorem equivariantAugSpace_nonempty : Nonempty EquivariantAugSpace :=
  proof_equivariantAugSpace_nonempty

/-- Non-vacuity witness 2: `HysteresisCurveData` is inhabited. -/
theorem hysteresisCurveData_nonempty : Nonempty HysteresisCurveData :=
  proof_hysteresisCurveData_nonempty

/-- Non-vacuity witness 3: `BersPantsChartData` is inhabited. -/
theorem bersPantsChartData_nonempty : Nonempty BersPantsChartData :=
  proof_bersPantsChartData_nonempty

/-- Non-vacuity witness 4: `SymplecticPolarSystem` is inhabited. -/
theorem symplecticPolarSystem_nonempty : Nonempty SymplecticPolarSystem :=
  proof_symplecticPolarSystem_nonempty

/-- Non-vacuity witness 5: `ArchShorteningData` is inhabited. -/
theorem archShorteningData_nonempty : Nonempty ArchShorteningData :=
  proof_archShorteningData_nonempty

end Earthquake079A
