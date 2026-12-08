/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Symplectic Polar Duality, Effective Cost, and Collar Splitting Definitions

Pure-Mathlib convex-analytic and symplectic-polar definitions supporting Lemma 4.3
(`lem:gap-comp`), Theorem 4.5 (`thm:collar-split`), Lemma 4.6 (`lem:MS-bound`), and
Theorem 4.7 (`thm:fenchel`).
-/

@[expose] public section

namespace Earthquake079A

/-- Positive 1-homogeneity of a cost functional `H : V × ℝ → ℝ` on `V × [0, ∞)`. -/
def IsPosHomog1 {V : Type} [SMul ℝ V] (H : V → ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (v : V) (s : ℝ), 0 ≤ t → 0 ≤ s → H (t • v) (t * s) = t * H v s

/-- Joint convexity of a cost functional `H : V → ℝ → ℝ` on `V × [0, ∞)`. -/
def IsJointlyConvex {V : Type} [AddCommGroup V] [Module ℝ V] (H : V → ℝ → ℝ) : Prop :=
  ∀ (a b : ℝ) (v1 v2 : V) (s1 s2 : ℝ),
    0 ≤ a → 0 ≤ b → a + b = 1 → 0 ≤ s1 → 0 ≤ s2 →
      H (a • v1 + b • v2) (a * s1 + b * s2) ≤ a * H v1 s1 + b * H v2 s2

/-- Explicit non-vacuous structural envelope capturing pointwise symplectic polar duality on
`T_X T(S \ α)` for Lemma 4.3, Theorem 4.5, Lemma 4.6, and Theorem 4.7. -/
structure SymplecticPolarSystem where
  /-- Complementary tangent space `V = T_X T(S \ α)`. -/
  V : Type
  instAddCommGroup : AddCommGroup V
  instModule : Module ℝ V
  /-- Nondegenerate skew-symmetric / bilinear pairing `ω(w, v)`. -/
  pairing : V → V → ℝ
  pairing_linear_left : ∀ (r : ℝ) (w : V) (v : V), pairing (r • w) v = r * pairing w v
  pairing_zero_left : ∀ v : V, pairing 0 v = 0
  /-- Intrinsic Thurston asymmetric norm `‖w‖_Th` and polar earthquake norm `‖v‖_e`. -/
  normTh : V → ℝ
  normE : V → ℝ
  normTh_nonneg : ∀ w, 0 ≤ normTh w
  normTh_zero : normTh 0 = 0
  normTh_smul : ∀ (r : ℝ) (w : V), 0 ≤ r → normTh (r • w) = r * normTh w
  normE_nonneg : ∀ v, 0 ≤ normE v
  /-- Polar duality `‖v‖_e = sup_{‖w‖_Th ≤ 1} ω(w, v)`. -/
  polar_upper : ∀ w v, normTh w ≤ 1 → pairing w v ≤ normE v
  polar_attained : ∀ v, ∃ w, normTh w ≤ 1 ∧ pairing w v = normE v
  /-- Gap functional `h_0(w)` with universal cusp floor `h_* ≥ 2 log 2` and ceiling `M_*`. -/
  h0 : V → ℝ
  hStar : ℝ
  MStar : ℝ
  hStar_ge : 2 * Real.log 2 ≤ hStar
  h0_nonneg : ∀ w, normTh w ≤ 1 → 0 ≤ h0 w
  h0_le_MStar : ∀ w, normTh w ≤ 1 → h0 w ≤ MStar
  /-- Radial concavity dominance from Lemma 2.1:
  `h_0(r w) ≥ r h_0(w) + (1 - r) h_*` for `0 ≤ r ≤ 1`. -/
  h0_radial : ∀ (r : ℝ) (w : V), 0 ≤ r → r ≤ 1 → normTh w ≤ 1 →
    r * h0 w + (1 - r) * hStar ≤ h0 (r • w)
  h0_zero : h0 0 = hStar
  /-- Effective cost `H_eff(v, s)` defined via dual supremum over `‖w‖_Th ≤ 1`,
  and global topological ceiling `M_S` (`H_eff(0, 1) ≤ M_S`). -/
  Heff : V → ℝ → ℝ
  MS : ℝ
  MS_pos : 0 < MS
  Heff_convex : @IsJointlyConvex V instAddCommGroup instModule Heff
  Heff_homog : @IsPosHomog1 V instModule.toSMul Heff
  Heff_zero_one_le : Heff 0 1 ≤ MS
  /-- Strong Fenchel–Rockafellar duality identity on the closed unit ball `‖w‖_Th ≤ 1`. -/
  Heff_ge_dual : ∀ (v : V) (s : ℝ) (w : V), 0 ≤ s → normTh w ≤ 1 →
    pairing w v + s * h0 w ≤ Heff v s
  Heff_is_sup : ∀ (v : V) (s : ℝ) (M : ℝ), 0 ≤ s →
    (∀ w, normTh w ≤ 1 → pairing w v + s * h0 w ≤ M) → Heff v s ≤ M

end Earthquake079A
