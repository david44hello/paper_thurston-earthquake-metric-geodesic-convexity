/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Earthquake079A.Defs.HyperbolicCollar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Proof Module: Universal Simple-Arc Derivative Inequality (Lemma 2.1)

Lane A (`SimpleArc`): proves `proof_lem_2_1_simple_arc` (exact Cases A & B hyperbolic-hexagon
positivity, `HasDerivAt` formula, constant-free derivative bound with strictness, and exact
cusp limits).
-/

@[expose] public section

namespace Earthquake079A

private lemma arcoshR_arg_pos {y : ℝ} (hy : 1 < y) :
    0 < y + Real.sqrt (y ^ 2 - 1) := by
  have hs : 0 ≤ Real.sqrt (y ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

private lemma exp_arcoshR {y : ℝ} (hy : 1 < y) :
    Real.exp (arcoshR y) = y + Real.sqrt (y ^ 2 - 1) := by
  unfold arcoshR
  exact Real.exp_log (arcoshR_arg_pos hy)

private lemma arcoshR_pos {y : ℝ} (hy : 1 < y) : 0 < arcoshR y := by
  unfold arcoshR
  apply Real.log_pos
  have hs : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

private lemma cosh_arcoshR {y : ℝ} (hy : 1 < y) :
    Real.cosh (arcoshR y) = y := by
  rw [Real.cosh_eq, Real.exp_neg, exp_arcoshR hy]
  have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hpos : y + Real.sqrt (y ^ 2 - 1) ≠ 0 := ne_of_gt (arcoshR_arg_pos hy)
  have hinv : (y + Real.sqrt (y ^ 2 - 1))⁻¹ = y - Real.sqrt (y ^ 2 - 1) := by
    field_simp
    nlinarith
  rw [hinv]
  ring

private lemma sinh_arcoshR {y : ℝ} (hy : 1 < y) :
    Real.sinh (arcoshR y) = Real.sqrt (y ^ 2 - 1) := by
  rw [Real.sinh_eq, Real.exp_neg, exp_arcoshR hy]
  have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hpos : y + Real.sqrt (y ^ 2 - 1) ≠ 0 := ne_of_gt (arcoshR_arg_pos hy)
  have hinv : (y + Real.sqrt (y ^ 2 - 1))⁻¹ = y - Real.sqrt (y ^ 2 - 1) := by
    field_simp
    nlinarith
  rw [hinv]
  ring

private lemma hasDerivAt_arcoshR {y : ℝ} (hy : 1 < y) :
    HasDerivAt arcoshR (1 / Real.sqrt (y ^ 2 - 1)) y := by
  have hy2 : 0 < y ^ 2 - 1 := by nlinarith
  have hspos : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr hy2
  have harg : y + Real.sqrt (y ^ 2 - 1) ≠ 0 := ne_of_gt (arcoshR_arg_pos hy)
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).sub_const 1)
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1))
      (2 * y / (2 * Real.sqrt (y ^ 2 - 1))) y :=
    h1.sqrt (ne_of_gt hy2)
  have h3 : HasDerivAt (fun x : ℝ => x + Real.sqrt (x ^ 2 - 1))
      (1 + 2 * y / (2 * Real.sqrt (y ^ 2 - 1))) y :=
    (hasDerivAt_id y).add h2
  have h4 := h3.log harg
  have hEq : (1 + 2 * y / (2 * Real.sqrt (y ^ 2 - 1))) / (y + Real.sqrt (y ^ 2 - 1)) =
      1 / Real.sqrt (y ^ 2 - 1) := by
    have hsne : Real.sqrt (y ^ 2 - 1) ≠ 0 := ne_of_gt hspos
    field_simp
    ring
  rw [hEq] at h4
  exact h4

private lemma caseA_cosh_gt_one {la lb L : ℝ} (hla : 0 < la) (hlb : 0 < lb) :
    1 < hypHexCaseACosh la lb L := by
  unfold hypHexCaseACosh
  have hsa : 0 < Real.sinh (la / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsb : 0 < Real.sinh (lb / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hca : 1 < Real.cosh (la / 2) := Real.one_lt_cosh.mpr (by linarith)
  have hcb : 1 < Real.cosh (lb / 2) := Real.one_lt_cosh.mpr (by linarith)
  have hcL : 1 ≤ Real.cosh (L / 2) := Real.one_le_cosh _
  have hprod : 0 < Real.sinh (la / 2) * Real.sinh (lb / 2) := mul_pos hsa hsb
  rw [one_lt_div hprod]
  have hcsa : Real.sinh (la / 2) < Real.cosh (la / 2) := Real.sinh_lt_cosh _
  have hcsb : Real.sinh (lb / 2) < Real.cosh (lb / 2) := Real.sinh_lt_cosh _
  nlinarith

private lemma caseA_sinh_gt {la lb L : ℝ} (hla : 0 < la) (hlb : 0 < lb) :
    Real.cosh (L / 2) / (Real.sinh (la / 2) * Real.sinh (lb / 2)) <
      Real.sinh (hypHexCaseAOrth la lb L) := by
  have hA1 : 1 < hypHexCaseACosh la lb L := caseA_cosh_gt_one hla hlb
  unfold hypHexCaseAOrth
  rw [sinh_arcoshR hA1]
  have hsa : 0 < Real.sinh (la / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsb : 0 < Real.sinh (lb / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hprod : 0 < Real.sinh (la / 2) * Real.sinh (lb / 2) := mul_pos hsa hsb
  have hpos : 0 ≤ Real.cosh (L / 2) / (Real.sinh (la / 2) * Real.sinh (lb / 2)) :=
    div_nonneg (le_of_lt (Real.cosh_pos _)) (le_of_lt hprod)
  rw [Real.lt_sqrt hpos]
  unfold hypHexCaseACosh
  have hca2 : Real.cosh (la / 2) ^ 2 - Real.sinh (la / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hcb2 : Real.cosh (lb / 2) ^ 2 - Real.sinh (lb / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hnum : Real.cosh (L / 2) ^ 2 <
      (Real.cosh (L / 2) + Real.cosh (la / 2) * Real.cosh (lb / 2)) ^ 2 -
        (Real.sinh (la / 2) * Real.sinh (lb / 2)) ^ 2 := by
    have hdiff : Real.cosh (la / 2) ^ 2 * Real.cosh (lb / 2) ^ 2 -
        Real.sinh (la / 2) ^ 2 * Real.sinh (lb / 2) ^ 2 =
        Real.cosh (lb / 2) ^ 2 + Real.sinh (la / 2) ^ 2 := by
      have : Real.cosh (la / 2) ^ 2 = Real.sinh (la / 2) ^ 2 + 1 := by linarith
      have : Real.cosh (lb / 2) ^ 2 = Real.sinh (lb / 2) ^ 2 + 1 := by linarith
      nlinarith
    have hc1 : 0 < Real.cosh (L / 2) := Real.cosh_pos _
    have hca : 0 < Real.cosh (la / 2) := Real.cosh_pos _
    have hcb : 0 < Real.cosh (lb / 2) := Real.cosh_pos _
    have hprod_pos : 0 < Real.cosh (L / 2) * (Real.cosh (la / 2) * Real.cosh (lb / 2)) :=
      mul_pos hc1 (mul_pos hca hcb)
    have hsq1 : 0 < Real.cosh (lb / 2) ^ 2 + Real.sinh (la / 2) ^ 2 := by positivity
    have hexp : (Real.cosh (L / 2) + Real.cosh (la / 2) * Real.cosh (lb / 2)) ^ 2 -
        (Real.sinh (la / 2) * Real.sinh (lb / 2)) ^ 2 =
        Real.cosh (L / 2) ^ 2 + 2 * (Real.cosh (L / 2) * (Real.cosh (la / 2) * Real.cosh (lb / 2))) +
          (Real.cosh (la / 2) ^ 2 * Real.cosh (lb / 2) ^ 2 -
            Real.sinh (la / 2) ^ 2 * Real.sinh (lb / 2) ^ 2) := by ring
    linarith
  have hden : 0 < (Real.sinh (la / 2) * Real.sinh (lb / 2)) ^ 2 := sq_pos_of_pos hprod
  rw [div_pow, div_pow]
  have hsub : (Real.cosh (L / 2) + Real.cosh (la / 2) * Real.cosh (lb / 2)) ^ 2 /
      (Real.sinh (la / 2) * Real.sinh (lb / 2)) ^ 2 - 1 =
      ((Real.cosh (L / 2) + Real.cosh (la / 2) * Real.cosh (lb / 2)) ^ 2 -
        (Real.sinh (la / 2) * Real.sinh (lb / 2)) ^ 2) /
      (Real.sinh (la / 2) * Real.sinh (lb / 2)) ^ 2 := by
    field_simp
  rw [hsub]
  exact div_lt_div_of_pos_right hnum hden

private lemma caseA_renorm_gt {la lb L : ℝ} (hla : 0 < la) (hlb : 0 < lb) :
    L / 2 < hypHexCaseARenorm la lb L := by
  have hsa : 0 < Real.sinh (la / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsb : 0 < Real.sinh (lb / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hprod : 0 < Real.sinh (la / 2) * Real.sinh (lb / 2) := mul_pos hsa hsb
  have hA1 : 1 < hypHexCaseACosh la lb L := caseA_cosh_gt_one hla hlb
  have hsinh : Real.cosh (L / 2) / (Real.sinh (la / 2) * Real.sinh (lb / 2)) <
      Real.sinh (hypHexCaseAOrth la lb L) := caseA_sinh_gt hla hlb
  have hexp : Real.exp (L / 2) < Real.exp (hypHexCaseARenorm la lb L) := by
    unfold hypHexCaseARenorm
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (one_div_pos.mpr hsa),
      Real.exp_log (one_div_pos.mpr hsb)]
    have hmul : Real.exp (hypHexCaseAOrth la lb L) / (1 / Real.sinh (la / 2)) /
        (1 / Real.sinh (lb / 2)) =
        Real.exp (hypHexCaseAOrth la lb L) * (Real.sinh (la / 2) * Real.sinh (lb / 2)) := by
      field_simp
    rw [hmul]
    have h1 : Real.exp (hypHexCaseAOrth la lb L) =
        hypHexCaseACosh la lb L + Real.sinh (hypHexCaseAOrth la lb L) := by
      unfold hypHexCaseAOrth
      rw [exp_arcoshR hA1, sinh_arcoshR hA1]
    rw [h1, add_mul]
    have h2 : hypHexCaseACosh la lb L * (Real.sinh (la / 2) * Real.sinh (lb / 2)) =
        Real.cosh (L / 2) + Real.cosh (la / 2) * Real.cosh (lb / 2) := by
      unfold hypHexCaseACosh
      field_simp
    have h3 : Real.cosh (L / 2) <
        Real.sinh (hypHexCaseAOrth la lb L) * (Real.sinh (la / 2) * Real.sinh (lb / 2)) := by
      exact (div_lt_iff₀ hprod).mp hsinh
    have h2c : 2 * Real.cosh (L / 2) = Real.exp (L / 2) + Real.exp (-(L / 2)) := by
      rw [Real.cosh_eq]
      ring
    have heneg : 0 < Real.exp (-(L / 2)) := Real.exp_pos _
    have hca : 0 < Real.cosh (la / 2) := Real.cosh_pos _
    have hcb : 0 < Real.cosh (lb / 2) := Real.cosh_pos _
    rw [h2]
    nlinarith
  exact Real.exp_lt_exp.mp hexp

private lemma caseA_hasDerivAt {la lb L : ℝ} (hla : 0 < la) (hlb : 0 < lb) :
    HasDerivAt (fun x => hypHexCaseAOrth la lb x)
      (Real.sinh (L / 2) /
        (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L))) L := by
  have hsa : 0 < Real.sinh (la / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsb : 0 < Real.sinh (lb / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hA1 : 1 < hypHexCaseACosh la lb L := caseA_cosh_gt_one hla hlb
  have hinner : HasDerivAt (fun x => hypHexCaseACosh la lb x)
      (Real.sinh (L / 2) * (1 / 2) / (Real.sinh (la / 2) * Real.sinh (lb / 2))) L := by
    unfold hypHexCaseACosh
    have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) L := by
      simpa using (hasDerivAt_id L).div_const 2
    have hcosh : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) (Real.sinh (L / 2) * (1 / 2)) L := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (L / 2)).comp L hhalf
    exact (hcosh.add_const _).div_const _
  have hcomp := (hasDerivAt_arcoshR hA1).comp L hinner
  have hsinh : Real.sqrt (hypHexCaseACosh la lb L ^ 2 - 1) =
      Real.sinh (hypHexCaseAOrth la lb L) := by
    unfold hypHexCaseAOrth
    exact (sinh_arcoshR hA1).symm
  have hEq : (1 / Real.sqrt (hypHexCaseACosh la lb L ^ 2 - 1)) *
      (Real.sinh (L / 2) * (1 / 2) / (Real.sinh (la / 2) * Real.sinh (lb / 2))) =
      Real.sinh (L / 2) /
        (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L)) := by
    rw [hsinh]
    ring
  rw [hEq] at hcomp
  exact hcomp

private lemma caseB_Q_gt {l L1 L2 : ℝ} :
    0 < hypHexCaseBQ l L1 L2 ∧
    Real.cosh (max L1 L2 / 2) ^ 2 < hypHexCaseBQ l L1 L2 := by
  unfold hypHexCaseBQ
  have h1 : 0 < Real.cosh (L1 / 2) := Real.cosh_pos _
  have h2 : 0 < Real.cosh (L2 / 2) := Real.cosh_pos _
  have hl : 0 < Real.cosh (l / 2) := Real.cosh_pos _
  have hprod : 0 < 2 * Real.cosh (L1 / 2) * Real.cosh (L2 / 2) * Real.cosh (l / 2) := by positivity
  constructor
  · positivity
  · rcases le_total L1 L2 with hle | hle
    · rw [max_eq_right hle]
      have : 0 < Real.cosh (L1 / 2) ^ 2 := sq_pos_of_pos h1
      linarith
    · rw [max_eq_left hle]
      have : 0 < Real.cosh (L2 / 2) ^ 2 := sq_pos_of_pos h2
      linarith

private lemma caseB_cosh_gt_one {l L1 L2 : ℝ} (hl : 0 < l) :
    1 < hypHexCaseBCosh l L1 L2 := by
  unfold hypHexCaseBCosh
  have hs : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hQ : 0 < hypHexCaseBQ l L1 L2 := (caseB_Q_gt (l := l) (L1 := L1) (L2 := L2)).1
  have hdiv : 0 < 2 * hypHexCaseBQ l L1 L2 / Real.sinh (l / 2) ^ 2 :=
    div_pos (by linarith) (sq_pos_of_pos hs)
  linarith

private lemma caseB_renorm_gt {l L1 L2 : ℝ} (hl : 0 < l) :
    max L1 L2 < hypHexCaseBRenorm l L1 L2 := by
  have hs : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hB1 : 1 < hypHexCaseBCosh l L1 L2 := caseB_cosh_gt_one hl
  have hQpos : 0 < hypHexCaseBQ l L1 L2 := (caseB_Q_gt (l := l) (L1 := L1) (L2 := L2)).1
  have hQmax : Real.cosh (max L1 L2 / 2) ^ 2 < hypHexCaseBQ l L1 L2 :=
    (caseB_Q_gt (l := l) (L1 := L1) (L2 := L2)).2
  have hsqrt : 2 * hypHexCaseBQ l L1 L2 / Real.sinh (l / 2) ^ 2 <
      Real.sqrt (hypHexCaseBCosh l L1 L2 ^ 2 - 1) := by
    rw [Real.lt_sqrt (div_nonneg (by linarith) (sq_nonneg _))]
    unfold hypHexCaseBCosh
    have hdiv : 0 < 2 * hypHexCaseBQ l L1 L2 / Real.sinh (l / 2) ^ 2 :=
      div_pos (by linarith) (sq_pos_of_pos hs)
    nlinarith
  have hexp : Real.exp (max L1 L2) < Real.exp (hypHexCaseBRenorm l L1 L2) := by
    unfold hypHexCaseBRenorm
    rw [Real.exp_sub, show 2 * Real.log (1 / Real.sinh (l / 2)) =
      Real.log ((1 / Real.sinh (l / 2)) ^ 2) by
        rw [Real.log_pow]; ring]
    rw [Real.exp_log (sq_pos_of_pos (one_div_pos.mpr hs))]
    have hmul : Real.exp (hypHexCaseBOrth l L1 L2) / (1 / Real.sinh (l / 2)) ^ 2 =
        Real.exp (hypHexCaseBOrth l L1 L2) * Real.sinh (l / 2) ^ 2 := by
      field_simp
    rw [hmul]
    unfold hypHexCaseBOrth
    rw [exp_arcoshR hB1, add_mul]
    have h1 : hypHexCaseBCosh l L1 L2 * Real.sinh (l / 2) ^ 2 =
        Real.sinh (l / 2) ^ 2 + 2 * hypHexCaseBQ l L1 L2 := by
      unfold hypHexCaseBCosh
      field_simp
    have h2 : 2 * hypHexCaseBQ l L1 L2 <
        Real.sqrt (hypHexCaseBCosh l L1 L2 ^ 2 - 1) * Real.sinh (l / 2) ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hs)).mp hsqrt
    have h3 : Real.exp (max L1 L2) < 4 * Real.cosh (max L1 L2 / 2) ^ 2 := by
      have he : Real.exp (max L1 L2) = Real.exp (max L1 L2 / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      have hc : 2 * Real.cosh (max L1 L2 / 2) =
          Real.exp (max L1 L2 / 2) + Real.exp (-(max L1 L2 / 2)) := by
        rw [Real.cosh_eq]; ring
      have hpos1 : 0 < Real.exp (max L1 L2 / 2) := Real.exp_pos _
      have hpos2 : 0 < Real.exp (-(max L1 L2 / 2)) := Real.exp_pos _
      rw [he]
      nlinarith
    have hs2 : 0 < Real.sinh (l / 2) ^ 2 := sq_pos_of_pos hs
    rw [h1]
    nlinarith
  exact Real.exp_lt_exp.mp hexp

theorem proof_lem_2_1_simple_arc :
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
      4 * Real.log 2 ≤ cuspLenCaseB L1 L2 ∧ max L1 L2 < cuspLenCaseB L1 L2) := by
  constructor
  · intro la lb L M dL hla hlb hL hM hdL
    have hren : L / 2 < hypHexCaseARenorm la lb L := caseA_renorm_gt hla hlb
    have hderiv := caseA_hasDerivAt (L := L) hla hlb
    have hsa : 0 < Real.sinh (la / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hsb : 0 < Real.sinh (lb / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hsinh : Real.cosh (L / 2) / (Real.sinh (la / 2) * Real.sinh (lb / 2)) <
        Real.sinh (hypHexCaseAOrth la lb L) := caseA_sinh_gt hla hlb
    have hshpos : 0 < Real.sinh (hypHexCaseAOrth la lb L) :=
      lt_trans (div_pos (Real.cosh_pos _) (mul_pos hsa hsb)) hsinh
    have hshL : 0 ≤ Real.sinh (L / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    have hk_nonneg : 0 ≤ Real.sinh (L / 2) /
        (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L)) :=
      div_nonneg hshL (by positivity)
    have hk_le : Real.sinh (L / 2) /
        (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L)) ≤
        1 / 2 := by
      have hden_gt : Real.cosh (L / 2) <
          Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L) := by
        have := (div_lt_iff₀ (mul_pos hsa hsb)).mp hsinh
        linarith
      have hsc : Real.sinh (L / 2) < Real.cosh (L / 2) := Real.sinh_lt_cosh _
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hstep1 : dL * (Real.sinh (L / 2) /
        (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L))) ≤
        M * (L / 2) := by
      have h1 : dL * (Real.sinh (L / 2) /
          (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L))) ≤
          (M * L) * (Real.sinh (L / 2) /
          (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L))) :=
        mul_le_mul_of_nonneg_right hdL hk_nonneg
      have h2 : (M * L) * (Real.sinh (L / 2) /
          (2 * Real.sinh (la / 2) * Real.sinh (lb / 2) * Real.sinh (hypHexCaseAOrth la lb L))) ≤
          (M * L) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hk_le (mul_nonneg hM hL)
      linarith
    refine ⟨hren, hderiv, ?_, ?_, ?_, ?_⟩
    · exact le_trans hstep1 (mul_le_mul_of_nonneg_left (le_of_lt hren) hM)
    · intro hMpos
      exact lt_of_le_of_lt hstep1 (mul_lt_mul_of_pos_left hren hMpos)
    · unfold cuspLenCaseA
      have hc : 2 ≤ 2 * Real.cosh (L / 4) := by
        have := Real.one_le_cosh (L / 4)
        linarith
      have hlog : Real.log 2 ≤ Real.log (2 * Real.cosh (L / 4)) :=
        Real.log_le_log (by norm_num) hc
      linarith
    · unfold cuspLenCaseA
      have h2c : Real.exp (L / 4) < 2 * Real.cosh (L / 4) := by
        rw [Real.cosh_eq]
        have := Real.exp_pos (-(L / 4))
        linarith
      have hlog : L / 4 < Real.log (2 * Real.cosh (L / 4)) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h2c
      linarith
  · intro l L1 L2 M dL1 dL2 hl hL1 hL2 hM hdL1 hdL2
    have hren : max L1 L2 < hypHexCaseBRenorm l L1 L2 := caseB_renorm_gt hl
    have hQpos : 0 < hypHexCaseBQ l L1 L2 := (caseB_Q_gt (l := l) (L1 := L1) (L2 := L2)).1
    have hB1 : 1 < hypHexCaseBCosh l L1 L2 := caseB_cosh_gt_one hl
    have hdpos : 0 < hypHexCaseBOrth l L1 L2 := arcoshR_pos hB1
    have htpos : 0 < Real.tanh (hypHexCaseBOrth l L1 L2 / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
    have htlt : Real.tanh (hypHexCaseBOrth l L1 L2 / 2) < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
      exact Real.sinh_lt_cosh _
    have hdQ_le : hypHexCaseBdQ l L1 L2 dL1 dL2 ≤ M * max L1 L2 * hypHexCaseBQ l L1 L2 := by
      unfold hypHexCaseBdQ hypHexCaseBQ
      have hc1 : 0 ≤ (Real.cosh (L1 / 2) + Real.cosh (L2 / 2) * Real.cosh (l / 2)) *
          Real.sinh (L1 / 2) :=
        mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by linarith))
      have hc2 : 0 ≤ (Real.cosh (L2 / 2) + Real.cosh (L1 / 2) * Real.cosh (l / 2)) *
          Real.sinh (L2 / 2) :=
        mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by linarith))
      have hd1 : dL1 ≤ M * max L1 L2 :=
        le_trans hdL1 (mul_le_mul_of_nonneg_left (le_max_left _ _) hM)
      have hd2 : dL2 ≤ M * max L1 L2 :=
        le_trans hdL2 (mul_le_mul_of_nonneg_left (le_max_right _ _) hM)
      have h1 := mul_le_mul_of_nonneg_left hd1 hc1
      have h2 := mul_le_mul_of_nonneg_left hd2 hc2
      have hsc1 : Real.sinh (L1 / 2) ≤ Real.cosh (L1 / 2) := le_of_lt (Real.sinh_lt_cosh _)
      have hsc2 : Real.sinh (L2 / 2) ≤ Real.cosh (L2 / 2) := le_of_lt (Real.sinh_lt_cosh _)
      have hsum : (Real.cosh (L1 / 2) + Real.cosh (L2 / 2) * Real.cosh (l / 2)) *
          Real.sinh (L1 / 2) +
          (Real.cosh (L2 / 2) + Real.cosh (L1 / 2) * Real.cosh (l / 2)) *
          Real.sinh (L2 / 2) ≤
          Real.cosh (L1 / 2) ^ 2 + Real.cosh (L2 / 2) ^ 2 +
            2 * Real.cosh (L1 / 2) * Real.cosh (L2 / 2) * Real.cosh (l / 2) := by
        have hp1 : 0 ≤ Real.cosh (L1 / 2) + Real.cosh (L2 / 2) * Real.cosh (l / 2) := by positivity
        have hp2 : 0 ≤ Real.cosh (L2 / 2) + Real.cosh (L1 / 2) * Real.cosh (l / 2) := by positivity
        nlinarith
      have hMmax : 0 ≤ M * max L1 L2 := mul_nonneg hM (le_trans hL1 (le_max_left _ _))
      nlinarith
    have hstep : Real.tanh (hypHexCaseBOrth l L1 L2 / 2) *
        (hypHexCaseBdQ l L1 L2 dL1 dL2 / hypHexCaseBQ l L1 L2) ≤ M * max L1 L2 := by
      have hq : hypHexCaseBdQ l L1 L2 dL1 dL2 / hypHexCaseBQ l L1 L2 ≤ M * max L1 L2 :=
        (div_le_iff₀ hQpos).mpr hdQ_le
      have h1 := mul_le_mul_of_nonneg_left hq (le_of_lt htpos)
      have hMmax : 0 ≤ M * max L1 L2 := mul_nonneg hM (le_trans hL1 (le_max_left _ _))
      nlinarith
    refine ⟨hren, ?_, ?_, ?_, ?_⟩
    · exact le_trans hstep (mul_le_mul_of_nonneg_left (le_of_lt hren) hM)
    · intro hMpos
      exact lt_of_le_of_lt hstep (mul_lt_mul_of_pos_left hren hMpos)
    · unfold cuspLenCaseB
      have h4 : (4 : ℝ) ≤ 2 * Real.cosh (L1 / 2) + 2 * Real.cosh (L2 / 2) := by
        have := Real.one_le_cosh (L1 / 2)
        have := Real.one_le_cosh (L2 / 2)
        linarith
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hlog := Real.log_le_log (by norm_num) h4
      linarith
    · unfold cuspLenCaseB
      have hgt : Real.exp (max L1 L2 / 2) < 2 * Real.cosh (L1 / 2) + 2 * Real.cosh (L2 / 2) := by
        have hpos1 : 0 < Real.cosh (L1 / 2) := Real.cosh_pos _
        have hpos2 : 0 < Real.cosh (L2 / 2) := Real.cosh_pos _
        have h2c : Real.exp (max L1 L2 / 2) < 2 * Real.cosh (max L1 L2 / 2) := by
          rw [Real.cosh_eq]
          have := Real.exp_pos (-(max L1 L2 / 2))
          linarith
        rcases le_total L1 L2 with hle | hle
        · rw [max_eq_right hle] at h2c ⊢; linarith
        · rw [max_eq_left hle] at h2c ⊢; linarith
      have hlog : max L1 L2 / 2 < Real.log (2 * Real.cosh (L1 / 2) + 2 * Real.cosh (L2 / 2)) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hgt
      linarith

end Earthquake079A
