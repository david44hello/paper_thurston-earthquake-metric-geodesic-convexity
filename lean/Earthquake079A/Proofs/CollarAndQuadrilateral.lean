/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Earthquake079A.Defs.HyperbolicCollar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Proof Module: Bers Pants Comparison, Quadrilateral Inversion, and Collar Convexity

Lane A (`CollarAndQuadrilateral`): proves `proof_prop_4_1_bers_pants`,
`proof_lem_4_2_collar_geom`, `proof_lem_4_4_elem_collar`, and `proof_bersPantsChartData_nonempty`.
-/

@[expose] public section

namespace Earthquake079A

private lemma arcoshR_arg_pos' {y : ℝ} (hy : 1 < y) :
    0 < y + Real.sqrt (y ^ 2 - 1) := by
  have hs : 0 ≤ Real.sqrt (y ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

private lemma exp_arcoshR' {y : ℝ} (hy : 1 < y) :
    Real.exp (arcoshR y) = y + Real.sqrt (y ^ 2 - 1) := by
  unfold arcoshR
  exact Real.exp_log (arcoshR_arg_pos' hy)

private lemma cosh_arcoshR' {y : ℝ} (hy : 1 < y) :
    Real.cosh (arcoshR y) = y := by
  rw [Real.cosh_eq, Real.exp_neg, exp_arcoshR' hy]
  have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hpos : y + Real.sqrt (y ^ 2 - 1) ≠ 0 := ne_of_gt (arcoshR_arg_pos' hy)
  have hinv : (y + Real.sqrt (y ^ 2 - 1))⁻¹ = y - Real.sqrt (y ^ 2 - 1) := by
    field_simp
    nlinarith
  rw [hinv]
  ring

private lemma sinh_arcoshR' {y : ℝ} (hy : 1 < y) :
    Real.sinh (arcoshR y) = Real.sqrt (y ^ 2 - 1) := by
  rw [Real.sinh_eq, Real.exp_neg, exp_arcoshR' hy]
  have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hpos : y + Real.sqrt (y ^ 2 - 1) ≠ 0 := ne_of_gt (arcoshR_arg_pos' hy)
  have hinv : (y + Real.sqrt (y ^ 2 - 1))⁻¹ = y - Real.sqrt (y ^ 2 - 1) := by
    field_simp
    nlinarith
  rw [hinv]
  ring

private lemma tanh_artanhR {z : ℝ} (hz : |z| < 1) :
    Real.tanh (artanhR z) = z := by
  have hz1 : -1 < z := (abs_lt.mp hz).1
  have hz2 : z < 1 := (abs_lt.mp hz).2
  have hpos : 0 < (1 + z) / (1 - z) := div_pos (by linarith) (by linarith)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  unfold artanhR
  have hexp2 : Real.exp (2 * ((1 / 2) * Real.log ((1 + z) / (1 - z)))) = (1 + z) / (1 - z) := by
    have : 2 * ((1 / 2) * Real.log ((1 + z) / (1 - z))) = Real.log ((1 + z) / (1 - z)) := by ring
    rw [this, Real.exp_log hpos]
  set u := Real.exp ((1 / 2) * Real.log ((1 + z) / (1 - z)))
  have hupos : 0 < u := Real.exp_pos _
  have hu2 : u ^ 2 = (1 + z) / (1 - z) := by
    rw [sq, ← Real.exp_add]
    have : (1 / 2) * Real.log ((1 + z) / (1 - z)) + (1 / 2) * Real.log ((1 + z) / (1 - z)) =
        2 * ((1 / 2) * Real.log ((1 + z) / (1 - z))) := by ring
    rw [this, hexp2]
  rw [Real.exp_neg]
  have hne : u ≠ 0 := ne_of_gt hupos
  have h1z : 1 - z ≠ 0 := by linarith
  have hden : u + u⁻¹ ≠ 0 := by positivity
  have hsimp : (u - u⁻¹) / 2 / ((u + u⁻¹) / 2) = (u ^ 2 - 1) / (u ^ 2 + 1) := by
    field_simp
  rw [hsimp, hu2]
  field_simp
  ring

private lemma exp_le_one_div_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  rw [le_div_iff₀ hpos]
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos x))
  rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos x))] at hmul
  linarith

private lemma exp_bootstrap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1 / 4) :
    Real.exp x * (1 + y) ≤ 1 + 2 * (x + y) := by
  have hexp : Real.exp x ≤ 1 / (1 - x) := exp_le_one_div_one_sub (by linarith)
  have hpos : 0 < 1 - x := by linarith
  have h1 : Real.exp x * (1 + y) ≤ (1 + y) / (1 - x) := by
    have := mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ 1 + y)
    linarith [show (1 / (1 - x)) * (1 + y) = (1 + y) / (1 - x) by ring]
  have h2 : (1 + y) / (1 - x) ≤ 1 + 2 * (x + y) := by
    rw [div_le_iff₀ hpos]
    nlinarith
  exact le_trans h1 h2

private lemma cosh_sub_one_eq_two_sinh_sq (l : ℝ) :
    Real.cosh (l / 2) - 1 = 2 * Real.sinh (l / 4) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (l / 2) = Real.exp (l / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(l / 2)) = Real.exp (-(l / 4)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (l / 4) * Real.exp (-(l / 4)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [h1, h2]
  nlinarith

theorem proof_prop_4_1_bers_pants :
    (∀ l L2 L3 : ℝ, 0 < L2 → 0 < L3 →
      (hypHexCaseACosh L2 L3 l - hypHexCaseACosh L2 L3 0) / hypHexCaseACosh L2 L3 0 ≤
        Real.sinh (l / 4) ^ 2) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 / 4 →
      Real.exp x * (1 + y) ≤ 1 + 2 * (x + y)) ∧
    (∀ (B : BersPantsChartData) (l : ℝ), 0 < l → l ≤ B.l0 →
      B.normZ ≤ (1 + 2 * (B.C3 + B.C3'') * l ^ 2) * B.normX ∧
      B.normX ≤ (1 + 4 * (B.C3 + B.C3'') * l ^ 2) * B.normZ) := by
  refine ⟨?_, fun _ _ hx hy hxy => exp_bootstrap hx hy hxy, ?_⟩
  · intro l L2 L3 hL2 hL3
    unfold hypHexCaseACosh
    have hs2 : 0 < Real.sinh (L2 / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hs3 : 0 < Real.sinh (L3 / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hc2 : 1 ≤ Real.cosh (L2 / 2) := Real.one_le_cosh _
    have hc3 : 1 ≤ Real.cosh (L3 / 2) := Real.one_le_cosh _
    have hden : 2 ≤ 1 + Real.cosh (L2 / 2) * Real.cosh (L3 / 2) := by nlinarith
    have hpos_prod : Real.sinh (L2 / 2) * Real.sinh (L3 / 2) ≠ 0 := ne_of_gt (mul_pos hs2 hs3)
    have hsimp :
        ((Real.cosh (l / 2) + Real.cosh (L2 / 2) * Real.cosh (L3 / 2)) /
            (Real.sinh (L2 / 2) * Real.sinh (L3 / 2)) -
          (Real.cosh (0 / 2) + Real.cosh (L2 / 2) * Real.cosh (L3 / 2)) /
            (Real.sinh (L2 / 2) * Real.sinh (L3 / 2))) /
        ((Real.cosh (0 / 2) + Real.cosh (L2 / 2) * Real.cosh (L3 / 2)) /
            (Real.sinh (L2 / 2) * Real.sinh (L3 / 2))) =
        (Real.cosh (l / 2) - 1) / (1 + Real.cosh (L2 / 2) * Real.cosh (L3 / 2)) := by
      simp only [zero_div, Real.cosh_zero]
      have hne : 1 + Real.cosh (L2 / 2) * Real.cosh (L3 / 2) ≠ 0 := by linarith
      field_simp
      ring
    rw [hsimp, cosh_sub_one_eq_two_sinh_sq, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (Real.sinh (l / 4))]
  · intro B l hl hl0
    have hl2_le : l ^ 2 ≤ B.l0 ^ 2 := by nlinarith [B.l0_pos]
    have hS : 2 * (B.C3 + B.C3'') * l ^ 2 ≤ 1 / 4 := by
      have : 0 ≤ 2 * (B.C3 + B.C3'') := by linarith [B.C3_pos, B.C3''_pos]
      nlinarith [B.small_quad]
    have hC3l2 : 0 ≤ B.C3 * l ^ 2 := mul_nonneg (le_of_lt B.C3_pos) (sq_nonneg l)
    have hC3''l2 : 0 ≤ B.C3'' * l ^ 2 := mul_nonneg (le_of_lt B.C3''_pos) (sq_nonneg l)
    have hsum_le : B.C3 * l ^ 2 + B.C3'' * l ^ 2 ≤ 1 / 4 := by linarith
    have hlen_ratio : ∀ β,
        B.lenX β ≤ Real.exp (B.C3 * l ^ 2) * B.lenZ l β ∧
        B.lenZ l β ≤ Real.exp (B.C3 * l ^ 2) * B.lenX β := by
      intro β
      have hZpos := B.lenZ_pos l β hl hl0
      have hXpos := B.lenX_pos β
      have he1 := abs_le.mp (B.e1_bound l β hl hl0)
      constructor
      · have h1 : Real.exp (-(B.C3 * l ^ 2)) ≤ B.lenZ l β / B.lenX β := by
          have := Real.exp_le_exp.mpr he1.1
          rwa [Real.exp_log (div_pos hZpos hXpos)] at this
        rw [Real.exp_neg] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (B.C3 * l ^ 2)))
        rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _))] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hXpos)
        rw [one_mul, mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hXpos)] at h3
        exact h3
      · have h1 : B.lenZ l β / B.lenX β ≤ Real.exp (B.C3 * l ^ 2) := by
          have := Real.exp_le_exp.mpr he1.2
          rwa [Real.exp_log (div_pos hZpos hXpos)] at this
        exact (div_le_iff₀ hXpos).mp h1
    constructor
    · apply B.normZ_le_of l ((1 + 2 * (B.C3 + B.C3'') * l ^ 2) * B.normX) hl hl0
      · exact mul_nonneg (by linarith) B.normX_nonneg
      · intro β
        have hZpos := B.lenZ_pos l β hl hl0
        have he3 := (abs_le.mp (B.e3_bound l β hl hl0)).2
        have hdX := B.dLenX_le β
        have h1 : B.dLenZ l β ≤ (1 + B.C3'' * l ^ 2) * B.lenX β * B.normX := by linarith
        have h2 : (1 + B.C3'' * l ^ 2) * B.lenX β * B.normX ≤
            (1 + B.C3'' * l ^ 2) * (Real.exp (B.C3 * l ^ 2) * B.lenZ l β) * B.normX :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlen_ratio β).1 (by linarith)) B.normX_nonneg
        have hboot := exp_bootstrap hC3l2 hC3''l2 hsum_le
        have h3 : Real.exp (B.C3 * l ^ 2) * (1 + B.C3'' * l ^ 2) ≤
            1 + 2 * (B.C3 + B.C3'') * l ^ 2 := by linarith
        have h4 : (1 + B.C3'' * l ^ 2) * (Real.exp (B.C3 * l ^ 2) * B.lenZ l β) * B.normX ≤
            B.lenZ l β * ((1 + 2 * (B.C3 + B.C3'') * l ^ 2) * B.normX) := by
          have hprod : 0 ≤ B.lenZ l β * B.normX := mul_nonneg (le_of_lt hZpos) B.normX_nonneg
          have hmul := mul_le_mul_of_nonneg_right h3 hprod
          linarith
        exact le_trans h1 (le_trans h2 h4)
    · have hM_bound : B.normX ≤ Real.exp (B.C3 * l ^ 2) * B.normZ + B.C3'' * l ^ 2 * B.normX := by
        apply B.normX_le_of
        · exact add_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) B.normZ_nonneg)
            (mul_nonneg hC3''l2 B.normX_nonneg)
        · intro β
          have he3 := (abs_le.mp (B.e3_bound l β hl hl0)).1
          have hdZ := B.dLenZ_le l β hl hl0
          have hlen := (hlen_ratio β).2
          have h1 : B.dLenX β ≤ B.dLenZ l β + B.C3'' * l ^ 2 * B.lenX β * B.normX := by linarith
          have h2 : B.dLenZ l β ≤ Real.exp (B.C3 * l ^ 2) * B.lenX β * B.normZ := by
            have := mul_le_mul_of_nonneg_right hlen B.normZ_nonneg
            linarith
          linarith
      have hfactor : Real.exp (B.C3 * l ^ 2) ≤
          (1 - B.C3'' * l ^ 2) * (1 + 4 * (B.C3 + B.C3'') * l ^ 2) := by
        have hexp : Real.exp (B.C3 * l ^ 2) ≤ 1 / (1 - B.C3 * l ^ 2) :=
          exp_le_one_div_one_sub (by linarith)
        have hpos : 0 < 1 - B.C3 * l ^ 2 := by linarith
        refine le_trans hexp ?_
        rw [div_le_iff₀ hpos]
        have hu : B.C3 * l ^ 2 + B.C3'' * l ^ 2 ≤ 1 / 8 := by linarith
        nlinarith [mul_nonneg hC3l2 hC3''l2]
      have h1sub : 0 < 1 - B.C3'' * l ^ 2 := by linarith
      nlinarith [B.normZ_nonneg]

private lemma tanh_mul_tanh_add_sech_le_one (x y : ℝ) :
    |Real.tanh x * Real.tanh y| + 1 / (Real.cosh x * Real.cosh y) ≤ 1 := by
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hcy : 0 < Real.cosh y := Real.cosh_pos y
  have hprod : 0 < Real.cosh x * Real.cosh y := mul_pos hcx hcy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_mul_div_comm,
    abs_div, abs_of_pos hprod, ← add_div, div_le_one hprod]
  have hsq : (|Real.sinh x * Real.sinh y| + 1) ^ 2 ≤ (Real.cosh x * Real.cosh y) ^ 2 := by
    have h1 : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have h2 : Real.cosh y ^ 2 = Real.sinh y ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq y]
    have h3 : |Real.sinh x * Real.sinh y| ^ 2 = Real.sinh x ^ 2 * Real.sinh y ^ 2 := by
      rw [sq_abs]; ring
    have h4 : 2 * |Real.sinh x * Real.sinh y| ≤ Real.sinh x ^ 2 + Real.sinh y ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|Real.sinh x| - |Real.sinh y|), sq_abs (Real.sinh x),
        sq_abs (Real.sinh y)]
    nlinarith
  nlinarith [abs_nonneg (Real.sinh x * Real.sinh y)]

private lemma tanh_abs_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x), abs_lt]
  constructor
  · have h1 := Real.sinh_lt_cosh (-x)
    rw [Real.sinh_neg, Real.cosh_neg] at h1
    linarith
  · exact Real.sinh_lt_cosh x

private lemma tanh_half_eq_sinh_div_cosh_add_one (d : ℝ) :
    Real.tanh (d / 2) = Real.sinh d / (Real.cosh d + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp d = Real.exp (d / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-d) = Real.exp (-(d / 2)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [h1, h2]
  have hpos1 : 0 < Real.exp (d / 2) + Real.exp (-(d / 2)) := by positivity
  have hpos2 : 0 < (Real.exp (d / 2) ^ 2 + Real.exp (-(d / 2)) ^ 2) / 2 + 1 := by positivity
  field_simp
  nlinarith

private lemma one_div_tanh_half_eq_sinh_div_cosh_sub_one {d : ℝ} (hd : 0 < d) :
    1 / Real.tanh (d / 2) = Real.sinh d / (Real.cosh d - 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp d = Real.exp (d / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-d) = Real.exp (-(d / 2)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hgt : Real.exp (-(d / 2)) < Real.exp (d / 2) := Real.exp_lt_exp.mpr (by linarith)
  have hcosh1 : 1 < Real.cosh d := Real.one_lt_cosh.mpr (ne_of_gt hd)
  rw [Real.cosh_eq, h1, h2] at hcosh1
  rw [h1, h2]
  have hne1 : Real.exp (d / 2) - Real.exp (-(d / 2)) ≠ 0 := by linarith
  have hne2 : (Real.exp (d / 2) ^ 2 + Real.exp (-(d / 2)) ^ 2) / 2 - 1 ≠ 0 := by linarith
  have hne3 : Real.exp (d / 2) ^ 2 + Real.exp (-(d / 2)) ^ 2 - 2 ≠ 0 := by linarith
  field_simp
  have hfac : Real.exp (d / 2) ^ 2 + Real.exp (-(d / 2)) ^ 2 - 2 =
      (Real.exp (d / 2) - Real.exp (-(d / 2))) ^ 2 := by nlinarith
  rw [hfac]
  ring

private lemma cosh_add_le_cosh_mul_exp_abs (a b : ℝ) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp |b| := by
  rw [Real.cosh_add]
  have hca : 0 < Real.cosh a := Real.cosh_pos a
  have hsb : |Real.sinh a| ≤ Real.cosh a := by
    rw [abs_le]
    constructor
    · have h1 := Real.sinh_lt_cosh (-a)
      rw [Real.sinh_neg, Real.cosh_neg] at h1
      linarith
    · exact le_of_lt (Real.sinh_lt_cosh a)
  have h1 : Real.sinh a * Real.sinh b ≤ Real.cosh a * |Real.sinh b| := by
    have := le_abs_self (Real.sinh a * Real.sinh b)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (Real.sinh b)]
  have h2 : Real.cosh b + |Real.sinh b| = Real.exp |b| := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb), Real.cosh_eq,
        Real.sinh_eq]
      ring
    · rw [abs_of_nonpos hb, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb), Real.cosh_eq,
        Real.sinh_eq]
      ring
  nlinarith

private lemma lem_4_2_part1 {d x y : ℝ} (hd : 0 < d) :
    1 < quadCoshLen d x y ∧
    Real.tanh (d / 2) < quadDerivCoeff d x y ∧
    quadDerivCoeff d x y < 1 / Real.tanh (d / 2) ∧
    |quadDerivCoeff d x y - 1| < 2 / (Real.exp d - 1) := by
  set t := Real.tanh x * Real.tanh y
  set q0 := 1 / (Real.cosh x * Real.cosh y)
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hcy : 0 < Real.cosh y := Real.cosh_pos y
  have hprod : 0 < Real.cosh x * Real.cosh y := mul_pos hcx hcy
  have hq0pos : 0 < q0 := one_div_pos.mpr hprod
  have htq : |t| + q0 ≤ 1 := tanh_mul_tanh_add_sech_le_one x y
  have htle : t ≤ 1 - q0 := by linarith [(abs_le.mp (show |t| ≤ 1 - q0 by linarith)).2]
  have htge : -(1 - q0) ≤ t := by linarith [(abs_le.mp (show |t| ≤ 1 - q0 by linarith)).1]
  have hcd1 : 1 < Real.cosh d := Real.one_lt_cosh.mpr (ne_of_gt hd)
  have hshd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
  have hQgt1 : 1 < quadCoshLen d x y := by
    unfold quadCoshLen
    have hgt : q0 < Real.cosh d - t := by linarith
    have hmul := mul_lt_mul_of_pos_right hgt hprod
    have hqprod : q0 * (Real.cosh x * Real.cosh y) = 1 := by
      dsimp [q0]; field_simp
    linarith
  have hshl : Real.sinh (quadLen d x y) = Real.sqrt (quadCoshLen d x y ^ 2 - 1) := by
    unfold quadLen
    exact sinh_arcoshR' hQgt1
  have hshl_pos : 0 < Real.sinh (quadLen d x y) := by
    rw [hshl]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hden_sq : Real.sinh (quadLen d x y) ^ 2 =
      ((Real.cosh d - t) ^ 2 - q0 ^ 2) * (Real.cosh x * Real.cosh y) ^ 2 := by
    rw [hshl, Real.sq_sqrt (by nlinarith)]
    unfold quadCoshLen
    have hne : Real.cosh x * Real.cosh y ≠ 0 := ne_of_gt hprod
    change ((Real.cosh d - t) * Real.cosh x * Real.cosh y) ^ 2 - 1 =
      ((Real.cosh d - t) ^ 2 - (1 / (Real.cosh x * Real.cosh y)) ^ 2) *
        (Real.cosh x * Real.cosh y) ^ 2
    field_simp
  have hmid_gt : (Real.cosh d - 1) ^ 2 < (Real.cosh d - t) ^ 2 - q0 ^ 2 := by
    have h2 : q0 ≤ (Real.cosh d - t) - (Real.cosh d - 1) := by linarith
    have h4 : q0 < (Real.cosh d - t) + (Real.cosh d - 1) := by linarith
    have h3 : (Real.cosh d - t) ^ 2 - (Real.cosh d - 1) ^ 2 =
        ((Real.cosh d - t) - (Real.cosh d - 1)) * ((Real.cosh d - t) + (Real.cosh d - 1)) := by
      ring
    nlinarith
  have hmid_lt : (Real.cosh d - t) ^ 2 - q0 ^ 2 < (Real.cosh d + 1) ^ 2 := by
    have h1 : Real.cosh d - t < Real.cosh d + 1 := by linarith
    have h2 : 0 < Real.cosh d - t := by linarith
    nlinarith [sq_pos_of_pos hq0pos]
  have hshl_gt : (Real.cosh d - 1) * (Real.cosh x * Real.cosh y) < Real.sinh (quadLen d x y) := by
    have hsq : ((Real.cosh d - 1) * (Real.cosh x * Real.cosh y)) ^ 2 <
        Real.sinh (quadLen d x y) ^ 2 := by
      rw [hden_sq, mul_pow (Real.cosh d - 1)]
      exact mul_lt_mul_of_pos_right hmid_gt (sq_pos_of_pos hprod)
    nlinarith [mul_pos (show 0 < Real.cosh d - 1 by linarith) hprod]
  have hshl_lt : Real.sinh (quadLen d x y) < (Real.cosh d + 1) * (Real.cosh x * Real.cosh y) := by
    have hsq : Real.sinh (quadLen d x y) ^ 2 <
        ((Real.cosh d + 1) * (Real.cosh x * Real.cosh y)) ^ 2 := by
      rw [hden_sq, mul_pow (Real.cosh d + 1)]
      exact mul_lt_mul_of_pos_right hmid_lt (sq_pos_of_pos hprod)
    nlinarith [mul_pos (show 0 < Real.cosh d + 1 by linarith) hprod]
  have hc_gt : Real.tanh (d / 2) < quadDerivCoeff d x y := by
    rw [tanh_half_eq_sinh_div_cosh_add_one]
    unfold quadDerivCoeff
    rw [div_lt_div_iff₀ (by linarith) hshl_pos]
    have hmul := mul_lt_mul_of_pos_left hshl_lt hshd
    linarith
  have hc_lt : quadDerivCoeff d x y < 1 / Real.tanh (d / 2) := by
    rw [one_div_tanh_half_eq_sinh_div_cosh_sub_one hd]
    unfold quadDerivCoeff
    rw [div_lt_div_iff₀ hshl_pos (by linarith)]
    have hmul := mul_lt_mul_of_pos_left hshl_gt hshd
    linarith
  have hdiff : |quadDerivCoeff d x y - 1| < 2 / (Real.exp d - 1) := by
    have hexp1 : 1 < Real.exp d := Real.one_lt_exp_iff.mpr hd
    have hhi : 1 / Real.tanh (d / 2) - 1 = 2 / (Real.exp d - 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp d = Real.exp (d / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by rw [← Real.exp_add]; simp
      have hgt : Real.exp (-(d / 2)) < Real.exp (d / 2) := Real.exp_lt_exp.mpr (by linarith)
      rw [h1]
      have hne1 : Real.exp (d / 2) - Real.exp (-(d / 2)) ≠ 0 := by linarith
      have hne2 : Real.exp (d / 2) ^ 2 - 1 ≠ 0 := by
        have := Real.one_lt_exp_iff.mpr (by linarith : 0 < d / 2); nlinarith
      field_simp
      nlinarith
    have hlo : 1 - Real.tanh (d / 2) = 2 / (Real.exp d + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp d = Real.exp (d / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by rw [← Real.exp_add]; simp
      rw [h1]
      have hne1 : Real.exp (d / 2) + Real.exp (-(d / 2)) ≠ 0 := by positivity
      have hne2 : Real.exp (d / 2) ^ 2 + 1 ≠ 0 := by positivity
      have h3 : Real.exp (-(d / 2)) * Real.exp (d / 2) ^ 2 = Real.exp (d / 2) := by
        calc Real.exp (-(d / 2)) * Real.exp (d / 2) ^ 2
            = (Real.exp (d / 2) * Real.exp (-(d / 2))) * Real.exp (d / 2) := by ring
          _ = 1 * Real.exp (d / 2) := by rw [h2]
          _ = Real.exp (d / 2) := one_mul _
      field_simp
      linarith [show (Real.exp (d / 2) + Real.exp (-(d / 2)) - (Real.exp (d / 2) - Real.exp (-(d / 2)))) *
        (Real.exp (d / 2) ^ 2 + 1) = 2 * (Real.exp (-(d / 2)) * Real.exp (d / 2) ^ 2 + Real.exp (-(d / 2))) by ring]
    have hlo_lt : 2 / (Real.exp d + 1) < 2 / (Real.exp d - 1) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨hQgt1, hc_gt, hc_lt, hdiff⟩

private lemma lem_4_2_cos_lt_one {d x y : ℝ} (hd : 0 < d) (hQgt1 : 1 < quadCoshLen d x y) :
    |quadCosAngle d x y| < 1 := by
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hcy : 0 < Real.cosh y := Real.cosh_pos y
  have hcd : 1 < Real.cosh d := Real.one_lt_cosh.mpr (ne_of_gt hd)
  have ht : |Real.tanh x * Real.tanh y| < 1 := by
    rw [abs_mul]
    nlinarith [tanh_abs_lt_one x, tanh_abs_lt_one y, abs_nonneg (Real.tanh x),
      abs_nonneg (Real.tanh y)]
  have hcosl : Real.cosh (quadLen d x y) = quadCoshLen d x y := by
    unfold quadLen; exact cosh_arcoshR' hQgt1
  have hshl : Real.sinh (quadLen d x y) = Real.sqrt (quadCoshLen d x y ^ 2 - 1) := by
    unfold quadLen; exact sinh_arcoshR' hQgt1
  have hshl_pos : 0 < Real.sinh (quadLen d x y) := by
    rw [hshl]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hsq_lt : (quadCosAngle d x y) ^ 2 < 1 := by
    unfold quadCosAngle
    rw [mul_pow, div_pow, mul_div_assoc', div_lt_one (sq_pos_of_pos hshl_pos), hcosl,
      hshl, Real.sq_sqrt (by nlinarith)]
    have hid : (1 - quadCosFactorA d x y ^ 2) * quadCoshLen d x y ^ 2 - 1 =
        Real.sinh d ^ 2 * Real.cosh y ^ 2 := by
      unfold quadCosFactorA quadCoshLen
      have hne_cd : Real.cosh d ≠ 0 := by linarith
      have hne_den : 1 - Real.tanh x * Real.tanh y / Real.cosh d ≠ 0 := by
        have : Real.tanh x * Real.tanh y / Real.cosh d < 1 := by
          rw [div_lt_one (by linarith)]; linarith [(abs_lt.mp ht).2]
        linarith
      have hx2 : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
      have hy2 : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
      have hd2 : Real.cosh d ^ 2 - Real.sinh d ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq d
      have hne_cx : Real.cosh x ≠ 0 := ne_of_gt hcx
      have hne_cy : Real.cosh y ≠ 0 := ne_of_gt hcy
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at hne_den ⊢
      have hnum_eq :
          (Real.cosh d * Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y) ^ 2 -
          (Real.sinh x * Real.cosh d * Real.cosh y - Real.cosh x * Real.sinh y) ^ 2 =
          (Real.cosh d ^ 2 * Real.cosh y ^ 2 - Real.sinh y ^ 2) := by
        have h1 : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := by linarith
        calc (Real.cosh d * Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y) ^ 2 -
              (Real.sinh x * Real.cosh d * Real.cosh y - Real.cosh x * Real.sinh y) ^ 2
            = (Real.cosh x ^ 2 - Real.sinh x ^ 2) *
                (Real.cosh d ^ 2 * Real.cosh y ^ 2 - Real.sinh y ^ 2) := by ring
          _ = Real.cosh d ^ 2 * Real.cosh y ^ 2 - Real.sinh y ^ 2 := by rw [hx2]; ring
      have hnum_eq2 : Real.cosh d ^ 2 * Real.cosh y ^ 2 - Real.sinh y ^ 2 - 1 =
          Real.sinh d ^ 2 * Real.cosh y ^ 2 := by
        have : Real.cosh d ^ 2 = Real.sinh d ^ 2 + 1 := by linarith
        have : Real.sinh y ^ 2 + 1 = Real.cosh y ^ 2 := by linarith
        nlinarith
      have hne_big : Real.cosh d * Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y ≠ 0 := by
        have hposQ : 0 < quadCoshLen d x y := by linarith
        unfold quadCoshLen at hposQ
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at hposQ
        have hEqQ : (Real.cosh d - Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y)) *
            Real.cosh x * Real.cosh y =
            Real.cosh d * Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y := by
          field_simp
        linarith
      have hA_simp : ((Real.sinh x / Real.cosh x - Real.sinh y / Real.cosh y / Real.cosh d) /
            (1 - Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y) / Real.cosh d)) =
          (Real.sinh x * Real.cosh d * Real.cosh y - Real.cosh x * Real.sinh y) /
            (Real.cosh d * Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y) := by
        field_simp [hne_cd, hne_cx, hne_cy, hne_den, hne_big]
      have hQ_simp : (Real.cosh d - Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y)) *
            Real.cosh x * Real.cosh y =
          Real.cosh d * Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y := by
        field_simp [hne_cx, hne_cy]
      have hmain : (1 - ((Real.sinh x / Real.cosh x - Real.sinh y / Real.cosh y / Real.cosh d) /
            (1 - Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y) / Real.cosh d)) ^ 2) *
            ((Real.cosh d - Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y)) *
              Real.cosh x * Real.cosh y) ^ 2 =
          (Real.cosh d * Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y) ^ 2 -
            (Real.sinh x * Real.cosh d * Real.cosh y - Real.cosh x * Real.sinh y) ^ 2 := by
        rw [hA_simp, hQ_simp]
        have hdiv_sq : ∀ a b : ℝ, b ≠ 0 → (1 - (a / b) ^ 2) * b ^ 2 = b ^ 2 - a ^ 2 := by
          intro a b hb; field_simp
        exact hdiv_sq _ _ hne_big
      rw [hmain, hnum_eq, hnum_eq2]
    have hpos : 0 < Real.sinh d ^ 2 * Real.cosh y ^ 2 :=
      mul_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr hd)) (sq_pos_of_pos hcy)
    linarith
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (quadCosAngle d x y)]

private lemma lem_4_2_inversion {d x y : ℝ} (hd : 0 < d) (hcd800 : 800 < Real.cosh d)
    (hcos_lt_one : |quadCosAngle d x y| < 1)
    (hcos_diff : |quadCosAngle d x y - Real.tanh x| <
      3 * Real.exp (-d) * (1 / Real.cosh x ^ 2)) :
    |artanhR (quadCosAngle d x y) - x| < 4 * Real.exp (-d) := by
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hed : 1599 < Real.exp d := by
    have hcd_eq : Real.cosh d = (Real.exp d + Real.exp (-d)) / 2 := Real.cosh_eq d
    have hneg_lt : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have heneg : Real.exp (-d) < 1 / 1599 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hed
  set x0 := artanhR (quadCosAngle d x y)
  set Δ := x0 - x
  have htx0 : Real.tanh x0 = quadCosAngle d x y := tanh_artanhR hcos_lt_one
  have hsh_eq : Real.sinh Δ =
      Real.cosh x0 * Real.cosh x * (Real.tanh x0 - Real.tanh x) := by
    change Real.sinh (x0 - x) = _
    rw [Real.sinh_sub, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    have hne1 : Real.cosh x0 ≠ 0 := ne_of_gt (Real.cosh_pos x0)
    have hne2 : Real.cosh x ≠ 0 := ne_of_gt hcx
    field_simp
  have hcx0_le : Real.cosh x0 ≤ Real.cosh x * Real.exp |Δ| := by
    have hx0 : x0 = x + Δ := by ring
    rw [hx0]
    exact cosh_add_le_cosh_mul_exp_abs x Δ
  have habs_sh : |Real.sinh Δ| < 3 * Real.exp (-d) * Real.exp |Δ| := by
    rw [hsh_eq, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos x0), abs_of_pos hcx, htx0]
    have h1 : Real.cosh x0 * Real.cosh x * |quadCosAngle d x y - Real.tanh x| <
        Real.cosh x0 * Real.cosh x * (3 * Real.exp (-d) * (1 / Real.cosh x ^ 2)) :=
      mul_lt_mul_of_pos_left hcos_diff (mul_pos (Real.cosh_pos x0) hcx)
    have h2 : Real.cosh x0 * Real.cosh x * (3 * Real.exp (-d) * (1 / Real.cosh x ^ 2)) =
        (Real.cosh x0 / Real.cosh x) * (3 * Real.exp (-d)) := by
      have hne : Real.cosh x ≠ 0 := ne_of_gt hcx
      field_simp
    have h3 : Real.cosh x0 / Real.cosh x ≤ Real.exp |Δ| := (div_le_iff₀ hcx).mpr (by linarith)
    rw [h2] at h1
    have h4 : (Real.cosh x0 / Real.cosh x) * (3 * Real.exp (-d)) ≤
        Real.exp |Δ| * (3 * Real.exp (-d)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  have hsh_abs : |Real.sinh Δ| = (Real.exp |Δ| - Real.exp (-|Δ|)) / 2 := by
    rcases le_total 0 Δ with hΔ | hΔ
    · rw [abs_of_nonneg hΔ, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hΔ), Real.sinh_eq]
    · rw [abs_of_nonpos hΔ, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hΔ), Real.sinh_eq, neg_neg]
      ring
  have hexp2 : Real.exp (-(2 * |Δ|)) > 1 - 6 * Real.exp (-d) := by
    rw [hsh_abs] at habs_sh
    have hmul := mul_lt_mul_of_pos_right habs_sh (Real.exp_pos (-|Δ|))
    have h1 : Real.exp |Δ| * Real.exp (-|Δ|) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-|Δ|) * Real.exp (-|Δ|) = Real.exp (-(2 * |Δ|)) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hexp8 : Real.exp (2 * |Δ|) < Real.exp (8 * Real.exp (-d)) := by
    have hpos1 : 0 < 1 - 6 * Real.exp (-d) := by linarith
    have h1 : Real.exp (2 * |Δ|) < 1 / (1 - 6 * Real.exp (-d)) := by
      rw [lt_div_iff₀ hpos1]
      have hprod1 : Real.exp (2 * |Δ|) * Real.exp (-(2 * |Δ|)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (2 * |Δ|)]
    have h2 : 1 / (1 - 6 * Real.exp (-d)) < Real.exp (8 * Real.exp (-d)) := by
      rw [div_lt_iff₀ hpos1]
      have hlin : 1 + 8 * Real.exp (-d) ≤ Real.exp (8 * Real.exp (-d)) := by
        linarith [Real.add_one_le_exp (8 * Real.exp (-d))]
      have hpos_e : 0 < Real.exp (-d) := Real.exp_pos (-d)
      nlinarith
    exact lt_trans h1 h2
  have h2Δ : 2 * |Δ| < 8 * Real.exp (-d) := Real.exp_lt_exp.mp hexp8
  linarith

private lemma lem_4_2_sum_coeff {d : ℝ} (hd : 0 < d) (hcd800 : 800 < Real.cosh d) :
    1 / (Real.cosh d - 1) + 1 / (Real.cosh d - 1) ^ 2 < 3 * Real.exp (-d) := by
  have hcd_eq : Real.cosh d = (Real.exp d + Real.exp (-d)) / 2 := Real.cosh_eq d
  have hmul : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
  have hneg_lt : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hed : 1599 < Real.exp d := by linarith
  have heneg : Real.exp (-d) < 1 / 1599 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hed
  have hepos : 0 < Real.exp (-d) := Real.exp_pos (-d)
  have hprod_cd : (Real.cosh d - 1) * Real.exp (-d) =
      1 / 2 - Real.exp (-d) + Real.exp (-d) ^ 2 / 2 := by
    rw [hcd_eq]; nlinarith
  have hprod_gt : 49 / 100 < (Real.cosh d - 1) * Real.exp (-d) := by nlinarith
  have h1 : 1 / (Real.cosh d - 1) < (21 / 10) * Real.exp (-d) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith [mul_lt_mul_of_pos_left hprod_gt (by norm_num : (0 : ℝ) < 21 / 10)]
  have h2 : 1 / (Real.cosh d - 1) ^ 2 < (1 / 10) * Real.exp (-d) := by
    rw [div_lt_iff₀ (sq_pos_of_pos (by linarith))]
    have hsq_gt : (Real.cosh d - 1) * ((Real.cosh d - 1) * Real.exp (-d)) > 799 * (49 / 100) := by
      nlinarith
    have hEq : (Real.cosh d - 1) * ((Real.cosh d - 1) * Real.exp (-d)) =
        (Real.cosh d - 1) ^ 2 * Real.exp (-d) := by ring
    linarith
  linarith

private lemma lem_4_2_part2 {d x y : ℝ} (hd : 0 < d) (hcd800 : 800 < Real.cosh d) :
    |quadCosFactorA d x y - Real.tanh x| < (1 / (Real.cosh d - 1)) * (1 / Real.cosh x ^ 2) ∧
    |quadCosAngle d x y - Real.tanh x| < 3 * Real.exp (-d) * (1 / Real.cosh x ^ 2) ∧
    |quadCosAngle d x y| < 1 ∧
    |artanhR (quadCosAngle d x y) - x| < 4 * Real.exp (-d) := by
  have hQgt1 : 1 < quadCoshLen d x y := (lem_4_2_part1 hd).1
  have hcos_lt_one : |quadCosAngle d x y| < 1 := lem_4_2_cos_lt_one hd hQgt1
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hcd : 0 < Real.cosh d := by linarith
  have hty : |Real.tanh y| < 1 := tanh_abs_lt_one y
  have ht : |Real.tanh x * Real.tanh y| < 1 := by
    rw [abs_mul]
    nlinarith [tanh_abs_lt_one x, hty, abs_nonneg (Real.tanh x), abs_nonneg (Real.tanh y)]
  have hsechx : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc2 : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hne : Real.cosh x ≠ 0 := ne_of_gt hcx
    field_simp
    linarith
  have hdenA : 0 < Real.cosh d - Real.tanh x * Real.tanh y := by linarith [(abs_lt.mp ht).2]
  have hA_diff : quadCosFactorA d x y - Real.tanh x =
      -(Real.tanh y * (1 / Real.cosh x ^ 2)) / (Real.cosh d - Real.tanh x * Real.tanh y) := by
    unfold quadCosFactorA
    have hne1 : 1 - Real.tanh x * Real.tanh y / Real.cosh d ≠ 0 := by
      have : Real.tanh x * Real.tanh y / Real.cosh d < 1 := by
        rw [div_lt_one hcd]; linarith [(abs_lt.mp ht).2]
      linarith
    have hne2 : Real.cosh d ≠ 0 := ne_of_gt hcd
    have hne3 : Real.cosh d - Real.tanh x * Real.tanh y ≠ 0 := ne_of_gt hdenA
    rw [← hsechx]
    field_simp
    ring
  have hA_bound : |quadCosFactorA d x y - Real.tanh x| <
      (1 / (Real.cosh d - 1)) * (1 / Real.cosh x ^ 2) := by
    rw [hA_diff, abs_div, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hcx)),
      abs_of_pos hdenA]
    have hden_ge : Real.cosh d - 1 < Real.cosh d - Real.tanh x * Real.tanh y := by
      linarith [(abs_lt.mp ht).2]
    calc |Real.tanh y| * (1 / Real.cosh x ^ 2) / (Real.cosh d - Real.tanh x * Real.tanh y)
        < (1 / Real.cosh x ^ 2) / (Real.cosh d - Real.tanh x * Real.tanh y) :=
          div_lt_div_of_pos_right (by nlinarith [one_div_pos.mpr (sq_pos_of_pos hcx)]) hdenA
      _ ≤ (1 / Real.cosh x ^ 2) / (Real.cosh d - 1) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (le_of_lt hden_ge)
      _ = (1 / (Real.cosh d - 1)) * (1 / Real.cosh x ^ 2) := by ring
  have hcosl : Real.cosh (quadLen d x y) = quadCoshLen d x y := by
    unfold quadLen; exact cosh_arcoshR' hQgt1
  have hshl : Real.sinh (quadLen d x y) = Real.sqrt (quadCoshLen d x y ^ 2 - 1) := by
    unfold quadLen; exact sinh_arcoshR' hQgt1
  have hshl_pos : 0 < Real.sinh (quadLen d x y) := by
    rw [hshl]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hBgt1 : 1 < Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) := by
    rw [one_lt_div hshl_pos]; exact Real.sinh_lt_cosh _
  have hA_lt_one : |quadCosFactorA d x y| < 1 := by
    have hBpos_val : 0 < Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) := by linarith
    have hprod_lt : |quadCosFactorA d x y| *
        (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y)) < 1 := by
      unfold quadCosAngle at hcos_lt_one
      rw [abs_mul, abs_of_pos hBpos_val] at hcos_lt_one
      exact hcos_lt_one
    nlinarith [abs_nonneg (quadCosFactorA d x y)]
  have hed : 1599 < Real.exp d := by
    have hcd_eq : Real.cosh d = (Real.exp d + Real.exp (-d)) / 2 := Real.cosh_eq d
    have hneg_lt : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have heneg : Real.exp (-d) < 1 / 1599 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hed
  have hB_bound : Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1 <
      1 / ((Real.cosh d - 1) ^ 2 * Real.cosh x ^ 2) := by
    have hQge : (Real.cosh d - 1) * Real.cosh x ≤ quadCoshLen d x y := by
      unfold quadCoshLen
      have hcy1 : 1 ≤ Real.cosh y := Real.one_le_cosh y
      have h1 : Real.cosh d - 1 ≤ Real.cosh d - Real.tanh x * Real.tanh y := by
        linarith [(abs_lt.mp ht).2]
      have h2 : (Real.cosh d - 1) * Real.cosh x ≤
          (Real.cosh d - Real.tanh x * Real.tanh y) * Real.cosh x :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hcx)
      have h3 : (Real.cosh d - Real.tanh x * Real.tanh y) * Real.cosh x ≤
          (Real.cosh d - Real.tanh x * Real.tanh y) * Real.cosh x * Real.cosh y :=
        le_mul_of_one_le_right (mul_nonneg (by linarith) (le_of_lt hcx)) hcy1
      exact le_trans h2 h3
    have hQbig : 799 < quadCoshLen d x y := by
      have hcx1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
      nlinarith
    have hstep1 : Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1 <
        1 / quadCoshLen d x y ^ 2 := by
      rw [hcosl, div_sub_one (ne_of_gt hshl_pos), div_lt_div_iff₀ hshl_pos (sq_pos_of_pos (by linarith))]
      have hsq : Real.sinh (quadLen d x y) ^ 2 = quadCoshLen d x y ^ 2 - 1 := by
        rw [hshl, Real.sq_sqrt (by nlinarith)]
      have hSbig : 798 < Real.sinh (quadLen d x y) := by nlinarith
      have hQS : (quadCoshLen d x y - Real.sinh (quadLen d x y)) *
          (quadCoshLen d x y + Real.sinh (quadLen d x y)) = 1 := by nlinarith
      nlinarith
    refine lt_of_lt_of_le hstep1 ?_
    have hpos_den : 0 < (Real.cosh d - 1) ^ 2 * Real.cosh x ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hcx)
    have hQsq : (Real.cosh d - 1) ^ 2 * Real.cosh x ^ 2 ≤ quadCoshLen d x y ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg (by linarith) (le_of_lt hcx)) hQge 2
      rwa [mul_pow] at h
    exact one_div_le_one_div_of_le hpos_den hQsq
  have hcos_diff : |quadCosAngle d x y - Real.tanh x| <
      3 * Real.exp (-d) * (1 / Real.cosh x ^ 2) := by
    have hBsub_pos : 0 < Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1 := by linarith
    have hsplit : quadCosAngle d x y - Real.tanh x =
        (quadCosFactorA d x y - Real.tanh x) +
          quadCosFactorA d x y * (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1) := by
      unfold quadCosAngle; ring
    have htri : |quadCosAngle d x y - Real.tanh x| ≤
        |quadCosFactorA d x y - Real.tanh x| +
          |quadCosFactorA d x y| *
            (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1) := by
      rw [hsplit]
      calc |(quadCosFactorA d x y - Real.tanh x) +
            quadCosFactorA d x y * (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1)|
          ≤ |quadCosFactorA d x y - Real.tanh x| +
            |quadCosFactorA d x y * (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1)| :=
            abs_add_le _ _
        _ = |quadCosFactorA d x y - Real.tanh x| +
            |quadCosFactorA d x y| *
              (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1) := by
            rw [abs_mul, abs_of_pos hBsub_pos]
    have hterm2 : |quadCosFactorA d x y| *
        (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y) - 1) <
        (1 / (Real.cosh d - 1) ^ 2) * (1 / Real.cosh x ^ 2) := by
      have h1 := mul_lt_mul_of_pos_right hA_lt_one hBsub_pos
      have h2 : 1 / ((Real.cosh d - 1) ^ 2 * Real.cosh x ^ 2) =
          (1 / (Real.cosh d - 1) ^ 2) * (1 / Real.cosh x ^ 2) := by
        rw [one_div_mul_one_div]
      linarith
    have hsum_coeff : 1 / (Real.cosh d - 1) + 1 / (Real.cosh d - 1) ^ 2 < 3 * Real.exp (-d) :=
      lem_4_2_sum_coeff hd hcd800
    have hsech_pos : 0 < 1 / Real.cosh x ^ 2 := one_div_pos.mpr (sq_pos_of_pos hcx)
    have hmul_sum := mul_lt_mul_of_pos_right hsum_coeff hsech_pos
    linarith
  have hinv_bound : |artanhR (quadCosAngle d x y) - x| < 4 * Real.exp (-d) :=
    lem_4_2_inversion hd hcd800 hcos_lt_one hcos_diff
  exact ⟨hA_bound, hcos_diff, hcos_lt_one, hinv_bound⟩

theorem proof_lem_4_2_collar_geom :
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
      Real.sinh (|s| / 2) = Real.tanh w * Real.sinh (|u| / 2) → |s| ≤ |u|) := by
  refine ⟨fun _ _ _ hd => lem_4_2_part1 hd, fun _ _ _ hd h800 => lem_4_2_part2 hd h800, ?_⟩
  intro w s u _ hEq
  have htw : Real.tanh w < 1 := (abs_lt.mp (tanh_abs_lt_one w)).2
  have hsh_nonneg : 0 ≤ Real.sinh (|u| / 2) :=
    Real.sinh_nonneg_iff.mpr (by positivity)
  have hle : Real.sinh (|s| / 2) ≤ Real.sinh (|u| / 2) := by
    rw [hEq]
    nlinarith
  have hmono : |s| / 2 ≤ |u| / 2 := Real.sinh_le_sinh.mp hle
  linarith

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hcne : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hsc : HasDerivAt (fun t : ℝ => Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcne
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [hnum] at hsc
  have hfun : (fun t : ℝ => Real.sinh t / Real.cosh t) = Real.tanh := by
    funext t; exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfun] at hsc
  exact hsc

private lemma hasDerivAt_collarConvexFn (u : ℝ) :
    HasDerivAt collarConvexFn (-(u / 2) / Real.cosh (u / 2) ^ 2) u := by
  have hcpos : 0 < Real.cosh (u / 2) := Real.cosh_pos _
  have hcne : Real.cosh (u / 2) ≠ 0 := ne_of_gt hcpos
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by
    simpa using (hasDerivAt_id u).div_const 2
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (t / 2)) (Real.sinh (u / 2) * (1 / 2)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (u / 2)).comp u hhalf
  have hlog : HasDerivAt (fun t : ℝ => 2 * Real.log (Real.cosh (t / 2)))
      (2 * ((Real.sinh (u / 2) * (1 / 2)) / Real.cosh (u / 2))) u :=
    (hcosh.log hcne).const_mul 2
  have htanh : HasDerivAt (fun t : ℝ => Real.tanh (t / 2))
      ((1 / Real.cosh (u / 2) ^ 2) * (1 / 2)) u := by
    simpa [Function.comp_def] using (hasDerivAt_tanh (u / 2)).comp u hhalf
  have hmul : HasDerivAt (fun t : ℝ => t * Real.tanh (t / 2))
      (1 * Real.tanh (u / 2) + u * ((1 / Real.cosh (u / 2) ^ 2) * (1 / 2))) u :=
    (hasDerivAt_id u).mul htanh
  have hall := (hlog.sub hmul).add_const 2
  have hEq : 2 * (Real.sinh (u / 2) * (1 / 2) / Real.cosh (u / 2)) -
      (1 * Real.tanh (u / 2) + u * (1 / Real.cosh (u / 2) ^ 2 * (1 / 2))) =
      -(u / 2) / Real.cosh (u / 2) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  rw [hEq] at hall
  exact hall

private lemma tendsto_collarConvexFn :
    Filter.Tendsto collarConvexFn Filter.atTop (nhds (2 - 2 * Real.log 2)) := by
  have hrewrite : ∀ u : ℝ, collarConvexFn u =
      (2 - 2 * Real.log 2) + 2 * Real.log (1 + Real.exp (-u)) +
        2 * (u * Real.exp (-u)) / (1 + Real.exp (-u)) := by
    intro u
    unfold collarConvexFn
    have hcosh_id : Real.cosh (u / 2) = Real.exp (u / 2) * (1 + Real.exp (-u)) / 2 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; ring_nf
      linarith
    have hlog_id : 2 * Real.log (Real.cosh (u / 2)) =
        u - 2 * Real.log 2 + 2 * Real.log (1 + Real.exp (-u)) := by
      rw [hcosh_id, Real.log_div (by positivity) (by norm_num),
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp]
      ring
    have htanh_id : 1 - Real.tanh (u / 2) = 2 * Real.exp (-u) / (1 + Real.exp (-u)) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; ring_nf
      have hne1 : Real.exp (u / 2) + Real.exp (-(u / 2)) ≠ 0 := by positivity
      have hne2 : 1 + Real.exp (-u) ≠ 0 := by positivity
      field_simp
      nlinarith
    rw [hlog_id]
    have : u - u * Real.tanh (u / 2) = u * (1 - Real.tanh (u / 2)) := by ring
    linarith [show u * (1 - Real.tanh (u / 2)) = 2 * (u * Real.exp (-u)) / (1 + Real.exp (-u)) by
      rw [htanh_id]; ring]
  have hfun_eq : collarConvexFn = fun u : ℝ =>
      (2 - 2 * Real.log 2) + 2 * Real.log (1 + Real.exp (-u)) +
        2 * (u * Real.exp (-u)) / (1 + Real.exp (-u)) := funext hrewrite
  rw [hfun_eq]
  have hexp0 : Filter.Tendsto (fun u : ℝ => Real.exp (-u)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hlog0 : Filter.Tendsto (fun u : ℝ => 2 * Real.log (1 + Real.exp (-u)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => 1 + Real.exp (-u)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp0
    have h2 := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    simpa [Function.comp_def, Real.log_one] using h2.const_mul 2
  have huexp0 : Filter.Tendsto (fun u : ℝ => u * Real.exp (-u)) Filter.atTop (nhds 0) := by
    simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hfrac0 : Filter.Tendsto (fun u : ℝ => 2 * (u * Real.exp (-u)) / (1 + Real.exp (-u)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => 1 + Real.exp (-u)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp0
    have h2 := (huexp0.const_mul 2).div h1 (by norm_num)
    rw [show (2 : ℝ) * 0 / 1 = 0 by norm_num] at h2
    exact h2
  have hsum := ((tendsto_const_nhds (x := 2 - 2 * Real.log 2)).add hlog0).add hfrac0
  simpa using hsum

private lemma tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => s - Real.tanh s) (1 - 1 / Real.cosh t ^ 2) t :=
    fun t => (hasDerivAt_id t).sub (hasDerivAt_tanh t)
  have hmono : MonotoneOn (fun s => s - Real.tanh s) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    · exact (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    · intro t _
      rw [(hderiv t).deriv]
      have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
      have h1 : 1 / Real.cosh t ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (Real.cosh_pos t))]; nlinarith
      linarith
  have := hmono (Set.self_mem_Ici) hx hx
  simp only [Real.tanh_zero, sub_zero] at this
  linarith

private lemma tanh_mono : StrictMono Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have hsub : Real.sinh b * Real.cosh a - Real.sinh a * Real.cosh b = Real.sinh (b - a) := by
    rw [Real.sinh_sub]; ring
  have hpos : 0 < Real.sinh (b - a) := Real.sinh_pos_iff.mpr (by linarith)
  linarith

private lemma tanh_eq_exp_form (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [h1]
  have hne1 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hne2 : Real.exp x ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  have hid : (Real.exp x - Real.exp (-x)) * (Real.exp x ^ 2 + 1) =
      (Real.exp x + Real.exp (-x)) * (Real.exp x ^ 2 - 1) := by
    have h3 : Real.exp (-x) * Real.exp x ^ 2 = Real.exp x := by
      calc Real.exp (-x) * Real.exp x ^ 2 = (Real.exp x * Real.exp (-x)) * Real.exp x := by ring
        _ = 1 * Real.exp x := by rw [h2]
        _ = Real.exp x := one_mul _
    linarith [show (Real.exp x - Real.exp (-x)) * (Real.exp x ^ 2 + 1) -
      (Real.exp x + Real.exp (-x)) * (Real.exp x ^ 2 - 1) =
      2 * (Real.exp x - Real.exp (-x) * Real.exp x ^ 2) by ring]
  linarith

private lemma lem_4_4_neg_bound {u : ℝ} (hu : 0 ≤ u) :
    collarNegBoundFn u < 1995 / 1000 := by
  unfold collarNegBoundFn
  have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  by_cases h4 : 4 ≤ u
  · have htu : 0 ≤ Real.tanh (u / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (le_of_lt (Real.cosh_pos _))
    nlinarith
  push Not at h4
  by_cases h1 : u ≤ 1
  · have ht := tanh_le_self_of_nonneg (by linarith : 0 ≤ u / 2)
    nlinarith
  push Not at h1
  by_cases h15 : u ≤ 3 / 2
  · have he15 : Real.exp (3 / 2) < 9 / 2 := by
      have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
      have h3 : Real.exp 1 ^ 3 < (9 / 2 : ℝ) ^ 2 := by
        have hle := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he1) 3
        norm_num at hle ⊢
        linarith
      nlinarith [Real.exp_pos (3 / 2)]
    have ht15 : Real.tanh (u / 2) < 7 / 11 := by
      have hm : Real.tanh (u / 2) ≤ Real.tanh (3 / 4) := tanh_mono.monotone (by linarith)
      have hlt : Real.tanh (3 / 4) < 7 / 11 := by
        rw [tanh_eq_exp_form, show (2 : ℝ) * (3 / 4) = 3 / 2 by ring,
          div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact lt_of_le_of_lt hm hlt
    nlinarith
  push Not at h15
  by_cases h2 : u ≤ 2
  · have he2 : Real.exp 2 < 15 / 2 := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      nlinarith [Real.exp_pos 1]
    have ht2 : Real.tanh (u / 2) < 13 / 17 := by
      have hm : Real.tanh (u / 2) ≤ Real.tanh 1 := tanh_mono.monotone (by linarith)
      have hlt : Real.tanh 1 < 13 / 17 := by
        rw [tanh_eq_exp_form, show (2 : ℝ) * 1 = 2 by ring,
          div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact lt_of_le_of_lt hm hlt
    nlinarith
  push Not at h2
  by_cases h22 : u ≤ 11 / 5
  · have he22 : Real.exp (11 / 5) < 19 / 2 := by
      have hpow : Real.exp (11 / 5) ^ 5 = Real.exp 1 ^ 11 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
      have h11 : Real.exp 1 ^ 11 < (19 / 2 : ℝ) ^ 5 := by
        have hle := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he1) 11
        norm_num at hle ⊢
        linarith
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 2) hge 5
      linarith
    have ht22 : Real.tanh (u / 2) < 17 / 21 := by
      have hm : Real.tanh (u / 2) ≤ Real.tanh (11 / 10) := tanh_mono.monotone (by linarith)
      have hlt : Real.tanh (11 / 10) < 17 / 21 := by
        rw [tanh_eq_exp_form, show (2 : ℝ) * (11 / 10) = 11 / 5 by ring,
          div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact lt_of_le_of_lt hm hlt
    nlinarith
  push Not at h22
  have htu : Real.tanh (u / 2) < 1 := (abs_lt.mp (tanh_abs_lt_one (u / 2))).2
  nlinarith

theorem proof_lem_4_4_elem_collar :
    StrictAntiOn collarConvexFn (Set.Ici (0 : ℝ)) ∧
    Filter.Tendsto collarConvexFn Filter.atTop (nhds (2 - 2 * Real.log 2)) ∧
    (∀ M u : ℝ, 0 < M → 0 ≤ u →
      (M + (2 - 2 * Real.log 2) + u) * Real.tanh (u / 2) - 2 ≤
        M + 2 * Real.log (Real.cosh (u / 2))) ∧
    (∀ u : ℝ, 0 ≤ u → collarNegBoundFn u < 1995 / 1000) ∧
    (∀ L u : ℝ, 0 < L → 0 < u → 2 * L + Real.log L + 1 < collarOptFn L u) ∧
    (∀ L : ℝ, 10 ≤ L →
      collarOptFn L (Real.log (4 * L)) ≤ 2 * L + Real.log L + 1 + Real.log L / L) := by
  have hanti : StrictAntiOn collarConvexFn (Set.Ici (0 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · exact fun t _ => (hasDerivAt_collarConvexFn t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := ht
      rw [(hasDerivAt_collarConvexFn t).deriv]
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (Real.cosh_pos _))
  have htend := tendsto_collarConvexFn
  have hf_gt : ∀ u : ℝ, 0 ≤ u → 2 - 2 * Real.log 2 < collarConvexFn u := by
    intro u hu
    have hge : 2 - 2 * Real.log 2 ≤ collarConvexFn (u + 1) := by
      apply le_of_tendsto htend
      filter_upwards [Filter.eventually_ge_atTop (u + 1)] with v hv
      rcases eq_or_lt_of_le hv with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hanti (show (0 : ℝ) ≤ u + 1 by linarith) (show (0 : ℝ) ≤ v by linarith) hlt)
    exact lt_of_le_of_lt hge
      (hanti hu (show (0 : ℝ) ≤ u + 1 by linarith) (by linarith))
  refine ⟨hanti, htend, ?_, fun _ hu => lem_4_4_neg_bound hu, ?_, ?_⟩
  · intro M u hM hu
    have hfu := hf_gt u hu
    unfold collarConvexFn at hfu
    have htu : Real.tanh (u / 2) < 1 := (abs_lt.mp (tanh_abs_lt_one (u / 2))).2
    have hcpos : 0 < 2 - 2 * Real.log 2 := by
      have hlog2 : Real.log 2 < 1 := by
        have := Real.log_lt_log (by norm_num)
          (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
        simpa [Real.log_exp] using this
      linarith
    nlinarith
  · intro L u hL hu
    unfold collarOptFn
    have htu_pos : 0 < Real.tanh (u / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
    have htu_lt1 : Real.tanh (u / 2) < 1 := (abs_lt.mp (tanh_abs_lt_one (u / 2))).2
    have hlog_pos : 0 < 2 * Real.log (Real.cosh (u / 2)) := by
      have : 1 < Real.cosh (u / 2) := Real.one_lt_cosh.mpr (by linarith)
      linarith [Real.log_pos this]
    have hlog_gt : u - 2 * Real.log 2 < 2 * Real.log (Real.cosh (u / 2)) := by
      have h1 : Real.exp (u / 2) / 2 < Real.cosh (u / 2) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-(u / 2))]
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (by norm_num), Real.log_exp] at h2
      linarith
    have hcoth_gt : 1 + 2 * Real.exp (-u) < 1 / Real.tanh (u / 2) := by
      rw [tanh_eq_exp_form, show 2 * (u / 2) = u by ring, one_div_div]
      have heu : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
      rw [lt_div_iff₀ (by linarith)]
      have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (-u) := Real.exp_pos _
      nlinarith
    have hsplit : (2 * L + 2 * Real.log (Real.cosh (u / 2))) / Real.tanh (u / 2) =
        2 * L * (1 / Real.tanh (u / 2)) + 2 * Real.log (Real.cosh (u / 2)) / Real.tanh (u / 2) := by
      ring
    have hterm2 : 2 * Real.log (Real.cosh (u / 2)) <
        2 * Real.log (Real.cosh (u / 2)) / Real.tanh (u / 2) :=
      (lt_div_iff₀ htu_pos).mpr (by nlinarith)
    have h4L : 1 + Real.log (4 * L) - u ≤ 4 * L * Real.exp (-u) := by
      set t := 4 * L * Real.exp (-u)
      have htpos : 0 < t := by positivity
      have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
      have hlt_eq : Real.log t = Real.log (4 * L) - u := by
        dsimp [t]
        rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
        ring
      linarith
    have hlog4L : Real.log (4 * L) = 2 * Real.log 2 + Real.log L := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hL), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    rw [hsplit]
    nlinarith
  · intro L hL
    unfold collarOptFn
    have hLpos : 0 < L := by linarith
    set u := Real.log (4 * L)
    have heu : Real.exp u = 4 * L := Real.exp_log (by linarith)
    have henu : Real.exp (-u) = 1 / (4 * L) := by
      rw [Real.exp_neg, heu, inv_eq_one_div]
    have hcosh_eq : Real.cosh (u / 2) = Real.exp (u / 2) * (1 + 1 / (4 * L)) / 2 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (u / 2) * (1 / (4 * L)) = Real.exp (-(u / 2)) := by
        rw [← henu, ← Real.exp_add]; ring_nf
      linarith
    have hlog_cosh : 2 * Real.log (Real.cosh (u / 2)) =
        Real.log L + 2 * Real.log (1 + 1 / (4 * L)) := by
      rw [hcosh_eq, Real.log_div (by positivity) (by norm_num),
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp]
      have hu_eq : u = 2 * Real.log 2 + Real.log L := by
        dsimp [u]
        rw [Real.log_mul (by norm_num) (ne_of_gt hLpos), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.log_pow]
        ring
      linarith
    have hlog_small : Real.log (1 + 1 / (4 * L)) ≤ 1 / (4 * L) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (4 * L) by positivity)
      linarith
    have hcoth : 1 / Real.tanh (u / 2) = (4 * L + 1) / (4 * L - 1) := by
      rw [tanh_eq_exp_form, show 2 * (u / 2) = u by ring, heu, one_div_div]
    have hlog10 : 23 / 10 ≤ Real.log L := by
      have h1 : (23 / 10 : ℝ) ≤ Real.log 10 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have hpow : Real.exp (23 / 10) ^ 10 = Real.exp 1 ^ 23 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
        have he1' : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
        have h23 : Real.exp 1 ^ 23 < (10 : ℝ) ^ 10 := by
          have hle := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he1') 23
          norm_num at hle ⊢
          linarith
        by_contra hgt
        push Not at hgt
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) (le_of_lt hgt) 10
        linarith
      exact le_trans h1 (Real.log_le_log (by norm_num) hL)
    have hrew : (2 * L + 2 * Real.log (Real.cosh (u / 2))) / Real.tanh (u / 2) =
        (2 * L + Real.log L + 2 * Real.log (1 + 1 / (4 * L))) * ((4 * L + 1) / (4 * L - 1)) := by
      rw [div_eq_mul_one_div, hcoth, hlog_cosh]
      ring
    rw [hrew]
    have hfrac_nonneg : 0 ≤ (4 * L + 1) / (4 * L - 1) := div_nonneg (by linarith) (by linarith)
    have h2log : 2 * Real.log (1 + 1 / (4 * L)) ≤ 1 / (2 * L) := by
      have hmul : 2 * (1 / (4 * L)) = 1 / (2 * L) := by ring
      linarith
    have hbound1 : (2 * L + Real.log L + 2 * Real.log (1 + 1 / (4 * L))) *
        ((4 * L + 1) / (4 * L - 1)) ≤
        (2 * L + Real.log L + 1 / (2 * L)) * ((4 * L + 1) / (4 * L - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hfrac_nonneg
    refine le_trans hbound1 ?_
    have hden : 0 < 2 * L * (4 * L - 1) := mul_pos (by linarith) (by linarith)
    have hdiff : (2 * L + Real.log L + 1 + Real.log L / L) -
        (2 * L + Real.log L + 1 / (2 * L)) * ((4 * L + 1) / (4 * L - 1)) =
        ((4 * L - 2) * Real.log L - 6 * L - 1) / (2 * L * (4 * L - 1)) := by
      have hne1 : L ≠ 0 := ne_of_gt hLpos
      have hne2 : 4 * L - 1 ≠ 0 := by linarith
      have hne3 : 2 * L * (4 * L - 1) ≠ 0 := ne_of_gt hden
      rw [eq_div_iff hne3]
      have hA : (2 * L + Real.log L + 1 + Real.log L / L) * (2 * L * (4 * L - 1)) =
          (2 * L + Real.log L + 1) * (2 * L * (4 * L - 1)) + 2 * (4 * L - 1) * Real.log L := by
        field_simp [hne1]
      have hB : (2 * L + Real.log L + 1 / (2 * L)) * ((4 * L + 1) / (4 * L - 1)) *
          (2 * L * (4 * L - 1)) =
          (4 * L ^ 2 + 2 * L * Real.log L + 1) * (4 * L + 1) := by
        calc (2 * L + Real.log L + 1 / (2 * L)) * ((4 * L + 1) / (4 * L - 1)) *
              (2 * L * (4 * L - 1))
            = ((2 * L + Real.log L + 1 / (2 * L)) * (2 * L)) *
                (((4 * L + 1) / (4 * L - 1)) * (4 * L - 1)) := by ring
          _ = (4 * L ^ 2 + 2 * L * Real.log L + 1) * (4 * L + 1) := by
              rw [div_mul_cancel₀ _ hne2]
              have hleft : (2 * L + Real.log L + 1 / (2 * L)) * (2 * L) =
                  4 * L ^ 2 + 2 * L * Real.log L + 1 := by
                have h2L : 2 * L ≠ 0 := by linarith
                field_simp [h2L]
                ring
              rw [hleft]
      rw [sub_mul, hA, hB]
      ring
    suffices h0 : 0 ≤ ((4 * L - 2) * Real.log L - 6 * L - 1) / (2 * L * (4 * L - 1)) by
      linarith
    exact div_nonneg (by nlinarith) (le_of_lt hden)

theorem proof_bersPantsChartData_nonempty : Nonempty BersPantsChartData := by
  refine ⟨{
    Curve := Unit
    l0 := 1 / 10
    C3 := 1
    C3' := 1
    C3'' := 1
    l0_pos := by norm_num
    l0_le := by norm_num
    C3_pos := by norm_num
    C3'_pos := by norm_num
    C3''_pos := by norm_num
    small_quad := by norm_num
    lenZ := fun _ _ => 1
    lenX := fun _ => 1
    dLenZ := fun _ _ => 0
    dLenX := fun _ => 0
    normX := 0
    normZ := 0
    normX_nonneg := le_rfl
    normZ_nonneg := le_rfl
    lenZ_pos := fun _ _ _ _ => by norm_num
    lenX_pos := fun _ => by norm_num
    e1_bound := fun l _ _ _ => by simp; positivity
    e3_bound := fun _ _ _ _ => by simp
    dLenX_le := fun _ => by simp
    dLenZ_le := fun _ _ _ _ => by simp
    normX_le_of := fun _ hM _ => hM
    normZ_le_of := fun _ _ _ _ hM _ => hM
  }⟩

end Earthquake079A
