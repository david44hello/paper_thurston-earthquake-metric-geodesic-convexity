/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Earthquake079A.Defs.HyperbolicCollar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof Module: Hyperbolic-Cosine Arch Shortening and Finite-Boundary Footpoint Cancellation

Lane A (`CoshArchAndRepulsion`): proves `proof_lem_5_1_lift`, `proof_thm_1_4_repulsion`,
and `proof_archShorteningData_nonempty`.
-/

@[expose] public section

namespace Earthquake079A

theorem proof_lem_5_1_lift :
    (∀ R r' : ℝ, 0 < r' → r' < R →
      HasDerivAt (fun m => footpointCircleInt R r' m) (2 * R ^ 2 / (R ^ 2 - r' ^ 2)) 0) ∧
    (∀ a b y r' sinPsi : ℝ, a < 0 → 0 < b → 0 < r' → r' < y → -a * b = y ^ 2 →
      0 < sinPsi → b - a = 2 * y / sinPsi →
      |killingField a b (-r') + killingField a b r'| = (y ^ 2 - r' ^ 2) / y * sinPsi ∧
      |killingField a b (-r') + killingField a b r'| < y * sinPsi) ∧
    (∀ Δs : ℝ, Real.cosh Δs ≤ 2 * Real.cosh 1 → |Δs| < 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R r' hr' hlt
    unfold footpointCircleInt
    have hden : R ^ 2 - r' ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by nlinarith
    have hnum : HasDerivAt (fun m : ℝ => 2 * R ^ 2 * m) (2 * R ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * R ^ 2)
    have hbot : HasDerivAt (fun m : ℝ => R ^ 2 - r' ^ 2 + m ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add (R ^ 2 - r' ^ 2))
    have hdiv := hnum.div hbot hden
    have hEq : (2 * R ^ 2 * (R ^ 2 - r' ^ 2 + (0 : ℝ) ^ 2) - 2 * R ^ 2 * 0 * 0) /
        (R ^ 2 - r' ^ 2 + (0 : ℝ) ^ 2) ^ 2 = 2 * R ^ 2 / (R ^ 2 - r' ^ 2) := by
      have hne : R ^ 2 - r' ^ 2 ≠ 0 := by nlinarith
      field_simp
      ring
    rw [hEq] at hdiv
    exact hdiv
  · intro a b y r' sinPsi ha hb hr' hry hab hsin hba
    have hsum : killingField a b (-r') + killingField a b r' =
        (y ^ 2 - r' ^ 2) / y * sinPsi := by
      unfold killingField
      have hba_ne : b - a ≠ 0 := by linarith
      have hy_pos : 0 < y := lt_trans hr' hry
      have hsin_ne : sinPsi ≠ 0 := ne_of_gt hsin
      have h1 : (-r' - a) * (b - -r') / (b - a) + (r' - a) * (b - r') / (b - a) =
          2 * (-a * b - r' ^ 2) / (b - a) := by
        field_simp
        ring
      rw [h1, hab, hba]
      have hy_ne : y ≠ 0 := ne_of_gt hy_pos
      field_simp
    have hpos : 0 < (y ^ 2 - r' ^ 2) / y * sinPsi := by
      have hy_pos : 0 < y := lt_trans hr' hry
      have hnum : 0 < y ^ 2 - r' ^ 2 := by nlinarith
      exact mul_pos (div_pos hnum hy_pos) hsin
    rw [hsum, abs_of_pos hpos]
    refine ⟨rfl, ?_⟩
    have hy_pos : 0 < y := lt_trans hr' hry
    have hlt : (y ^ 2 - r' ^ 2) / y < y := by
      rw [div_lt_iff₀ hy_pos]
      nlinarith
    exact mul_lt_mul_of_pos_right hlt hsin
  · intro Δs hle
    have hlt2 : 2 * Real.cosh 1 < Real.cosh 2 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have he1 : 2718 / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      have hem1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hem2 : Real.exp (-2) = ((Real.exp 1)⁻¹) ^ 2 := by
        rw [← Real.exp_neg, sq, ← Real.exp_add]; ring_nf
      rw [he2, hem1, hem2]
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      have hinv : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hepos)
      have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr hepos
      have hpoly : 0 < Real.exp 1 ^ 2 - 2 * Real.exp 1 - 2 * (Real.exp 1)⁻¹ + ((Real.exp 1)⁻¹) ^ 2 := by
        have hinv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
          rw [inv_lt_comm₀ hepos (by norm_num)]; linarith
        nlinarith
      linarith
    have hcosh_lt : Real.cosh |Δs| < Real.cosh 2 := by
      rw [Real.cosh_abs]
      exact lt_of_le_of_lt hle hlt2
    by_contra hge
    push Not at hge
    have hmono : Real.cosh 2 ≤ Real.cosh |Δs| := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp 2 ≤ Real.exp |Δs| := Real.exp_le_exp.mpr hge
      have h2 : Real.exp (-|Δs|) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      have hprod1 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
      have hprod2 : Real.exp |Δs| * Real.exp (-|Δs|) = 1 := by rw [← Real.exp_add]; simp
      have hsub1 : Real.exp |Δs| * (Real.exp (-|Δs|) * Real.exp (-2)) = Real.exp (-2) := by
        calc Real.exp |Δs| * (Real.exp (-|Δs|) * Real.exp (-2))
            = (Real.exp |Δs| * Real.exp (-|Δs|)) * Real.exp (-2) := by ring
          _ = 1 * Real.exp (-2) := by rw [hprod2]
          _ = Real.exp (-2) := one_mul _
      have hsub2 : Real.exp 2 * (Real.exp (-|Δs|) * Real.exp (-2)) = Real.exp (-|Δs|) := by
        calc Real.exp 2 * (Real.exp (-|Δs|) * Real.exp (-2))
            = (Real.exp 2 * Real.exp (-2)) * Real.exp (-|Δs|) := by ring
          _ = 1 * Real.exp (-|Δs|) := by rw [hprod1]
          _ = Real.exp (-|Δs|) := one_mul _
      have hdiff : (Real.exp |Δs| + Real.exp (-|Δs|)) - (Real.exp 2 + Real.exp (-2)) =
          (Real.exp |Δs| - Real.exp 2) * (1 - Real.exp (-|Δs|) * Real.exp (-2)) := by
        linarith [show (Real.exp |Δs| - Real.exp 2) * (1 - Real.exp (-|Δs|) * Real.exp (-2)) =
          Real.exp |Δs| - Real.exp 2 - Real.exp |Δs| * (Real.exp (-|Δs|) * Real.exp (-2)) +
            Real.exp 2 * (Real.exp (-|Δs|) * Real.exp (-2)) by ring]
      have hprod_lt : Real.exp (-|Δs|) * Real.exp (-2) ≤ 1 := by
        have ha : Real.exp (-|Δs|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hb : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith [Real.exp_pos (-|Δs|), Real.exp_pos (-2)]
      nlinarith
    linarith

private lemma hasDerivAt_archTwist (delta u : ℝ) (hdelta : 0 < delta) :
    HasDerivAt (fun t => -t / (delta * Real.cosh (t / 2)))
      (archTwistIntegrand delta u) u := by
  have hcpos : 0 < Real.cosh (u / 2) := Real.cosh_pos _
  have hden : delta * Real.cosh (u / 2) ≠ 0 := ne_of_gt (mul_pos hdelta hcpos)
  have hnum : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by
    simpa using (hasDerivAt_id u).div_const 2
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (t / 2)) (Real.sinh (u / 2) * (1 / 2)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (u / 2)).comp u hhalf
  have hbot : HasDerivAt (fun t : ℝ => delta * Real.cosh (t / 2))
      (delta * (Real.sinh (u / 2) * (1 / 2))) u := hcosh.const_mul delta
  have hdiv := hnum.div hbot hden
  have hEq : (-1 * (delta * Real.cosh (u / 2)) - -u * (delta * (Real.sinh (u / 2) * (1 / 2)))) /
      (delta * Real.cosh (u / 2)) ^ 2 = archTwistIntegrand delta u := by
    unfold archTwistIntegrand
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcne : Real.cosh (u / 2) ≠ 0 := ne_of_gt hcpos
    have hdne : delta ≠ 0 := ne_of_gt hdelta
    field_simp
    ring
  rw [hEq] at hdiv
  exact hdiv

private lemma tendsto_log_two_div :
    Filter.Tendsto (fun delta : ℝ => Real.log (2 / delta))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h1 : Filter.Tendsto (fun delta : ℝ => (2 : ℝ) / delta)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hinv : Filter.Tendsto (fun delta : ℝ => delta⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := tendsto_inv_nhdsGT_zero
    have hmul := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hinv
    simpa [div_eq_mul_inv] using hmul
  exact Real.tendsto_log_atTop.comp h1

private lemma tendsto_arch_ratio_neg_eight :
    Filter.Tendsto
      (fun delta => (archRadialCost delta - competitorRadialLower delta) / archLStar delta)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-8)) := by
  have hL_atTop : Filter.Tendsto (fun delta : ℝ => Real.log (2 / delta))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := tendsto_log_two_div
  -- Express the ratio as a function G(L) of L = log(2 / delta) for large L > 4
  let G : ℝ → ℝ := fun L =>
    -(8 * L) / (4 * L + 1) - 6 +
      4 * Real.log (1 + 1 / (4 * L)) -
      2 * Real.log (1 - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) / L)
  have hEq : (fun delta => (archRadialCost delta - competitorRadialLower delta) / archLStar delta)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun delta => G (Real.log (2 / delta))) := by
    filter_upwards [self_mem_nhdsWithin, hL_atTop.eventually_gt_atTop 4] with delta hdelta hL4
    set L := Real.log (2 / delta)
    have hLpos : 0 < L := by linarith
    have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
    have hexp_half : Real.exp (archUStar delta / 2) = 2 * Real.sqrt L := by
      unfold archUStar
      have hsq : Real.exp (Real.log (4 * L) / 2) ^ 2 = (2 * Real.sqrt L) ^ 2 := by
        rw [sq, ← Real.exp_add, show Real.log (4 * L) / 2 + Real.log (4 * L) / 2 =
          Real.log (4 * L) by ring, Real.exp_log (by linarith), mul_pow,
          Real.sq_sqrt (le_of_lt hLpos)]
        ring
      have hpos1 : 0 < Real.exp (Real.log (4 * L) / 2) := Real.exp_pos _
      have hpos2 : 0 < 2 * Real.sqrt L := by positivity
      nlinarith
    have hexp_neg_half : Real.exp (-(archUStar delta / 2)) = 1 / (2 * Real.sqrt L) := by
      rw [Real.exp_neg, hexp_half, inv_eq_one_div]
    have hcosh_u : Real.cosh (archUStar delta / 2) = Real.sqrt L + 1 / (4 * Real.sqrt L) := by
      rw [Real.cosh_eq, hexp_half, hexp_neg_half]
      field_simp
      ring
    have hsinh_u : Real.sinh (archUStar delta / 2) = Real.sqrt L - 1 / (4 * Real.sqrt L) := by
      rw [Real.sinh_eq, hexp_half, hexp_neg_half]
      field_simp
      ring
    have hcosh_pos : 0 < Real.cosh (archUStar delta / 2) := Real.cosh_pos _
    have hlstar_pos : 0 < archLStar delta := mul_pos hdelta hcosh_pos
    have hlstar_ne : archLStar delta ≠ 0 := ne_of_gt hlstar_pos
    have hs_eq : Real.cosh (archUStar delta / 2) = Real.sqrt L * (1 + 1 / (4 * L)) := by
      rw [hcosh_u]
      have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hLpos)
      have hne : Real.sqrt L ≠ 0 := ne_of_gt hsqL
      field_simp
      nlinarith
    have hlog_s : Real.log (Real.cosh (archUStar delta / 2)) =
        (1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L)) := by
      rw [hs_eq, Real.log_mul (ne_of_gt hsqL) (by positivity), Real.log_sqrt (le_of_lt hLpos)]
      ring
    have hL0l : Real.log (2 / archLStar delta) =
        L - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) := by
      unfold archLStar
      have hdiv : 2 / (delta * Real.cosh (archUStar delta / 2)) =
          (2 / delta) / Real.cosh (archUStar delta / 2) := by ring
      have hdiv_pos : 0 < 2 / delta := div_pos (by norm_num) hdelta
      rw [hdiv, Real.log_div (ne_of_gt hdiv_pos) (ne_of_gt hcosh_pos), hlog_s]
    have hL0l_pos : 0 < L - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) := by
      have hlogL : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
      have hlog1 : Real.log (1 + 1 / (4 * L)) ≤ 1 / (4 * L) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (4 * L) by positivity)]
      have h14L : 1 / (4 * L) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hlog_L0l : Real.log (Real.log (2 / archLStar delta)) =
        Real.log L + Real.log (1 - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) / L) := by
      rw [hL0l]
      have hfac : L - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) =
          L * (1 - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) / L) := by
        field_simp
      rw [hfac, Real.log_mul (ne_of_gt hLpos)]
      have : 0 < 1 - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) / L := by
        rw [sub_pos, div_lt_one hLpos]
        linarith
      exact ne_of_gt this
    have harch_div : archRadialCost delta / archLStar delta = 4 * L - (8 * L) / (4 * L + 1) := by
      unfold archRadialCost archLStar
      have hne_d : delta ≠ 0 := ne_of_gt hdelta
      have hne_c : Real.cosh (archUStar delta / 2) ≠ 0 := ne_of_gt hcosh_pos
      have h1 : 4 * delta * L * Real.sinh (archUStar delta / 2) /
          (delta * Real.cosh (archUStar delta / 2)) =
          4 * L * (Real.sinh (archUStar delta / 2) / Real.cosh (archUStar delta / 2)) := by
        field_simp
      rw [h1, hsinh_u, hcosh_u]
      have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hLpos)
      have hne_sq : Real.sqrt L ≠ 0 := ne_of_gt hsqL
      have hne_4L : 4 * L + 1 ≠ 0 := by linarith
      have hne_bot : Real.sqrt L + 1 / (4 * Real.sqrt L) ≠ 0 := by positivity
      field_simp
      nlinarith
    have hcomp_div : competitorRadialLower delta / archLStar delta =
        4 * Real.log (2 / archLStar delta) + 2 * Real.log (Real.log (2 / archLStar delta)) + 6 := by
      unfold competitorRadialLower
      field_simp
    rw [sub_div, harch_div, hcomp_div, hlog_L0l, hL0l]
    dsimp [G]
    ring
  refine Filter.Tendsto.congr' hEq.symm ?_
  have hG : Filter.Tendsto G Filter.atTop (nhds (-8)) := by
    dsimp [G]
    have ht1 : Filter.Tendsto (fun L : ℝ => -(8 * L) / (4 * L + 1)) Filter.atTop (nhds (-2)) := by
      have hrew : (fun L : ℝ => -(8 * L) / (4 * L + 1)) =ᶠ[Filter.atTop]
          (fun L : ℝ => (-8 : ℝ) / (4 + L⁻¹)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
        have hne : L ≠ 0 := ne_of_gt hL
        have hne2 : 4 * L + 1 ≠ 0 := by linarith
        have hne3 : 4 + L⁻¹ ≠ 0 := by positivity
        field_simp
      refine Filter.Tendsto.congr' hrew.symm ?_
      have hden : Filter.Tendsto (fun L : ℝ => (4 : ℝ) + L⁻¹) Filter.atTop (nhds 4) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).add tendsto_inv_atTop_zero
      have hq := (tendsto_const_nhds (x := (-8 : ℝ))).div hden (by norm_num)
      rw [show (-8 : ℝ) / 4 = -2 by norm_num] at hq
      exact hq
    have h14L : Filter.Tendsto (fun L : ℝ => 1 / (4 * L)) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (1 / 4 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hlog14L : Filter.Tendsto (fun L : ℝ => Real.log (1 + 1 / (4 * L)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L : ℝ => 1 + 1 / (4 * L)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h14L
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    have hlogL_div : Filter.Tendsto (fun L : ℝ => Real.log L / L) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      simpa [pow_one, one_mul, add_zero] using h
    have harg_zero : Filter.Tendsto
        (fun L : ℝ => ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) / L)
        Filter.atTop (nhds 0) := by
      have hsplit : ∀ L : ℝ, ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) / L =
          (1 / 2) * (Real.log L / L) + Real.log (1 + 1 / (4 * L)) * L⁻¹ := by
        intro L; ring
      simp_rw [hsplit]
      have ha : Filter.Tendsto (fun L : ℝ => (1 / 2 : ℝ) * (Real.log L / L))
          Filter.atTop (nhds 0) := by simpa using hlogL_div.const_mul (1 / 2 : ℝ)
      have hb : Filter.Tendsto (fun L : ℝ => Real.log (1 + 1 / (4 * L)) * L⁻¹)
          Filter.atTop (nhds 0) := by simpa using hlog14L.mul tendsto_inv_atTop_zero
      simpa using ha.add hb
    have hlog_sub : Filter.Tendsto
        (fun L : ℝ => Real.log (1 - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) / L))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun L : ℝ => 1 - ((1 / 2) * Real.log L + Real.log (1 + 1 / (4 * L))) / L)
          Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub harg_zero
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    have hall := ((ht1.sub (tendsto_const_nhds (x := (6 : ℝ)))).add
      (hlog14L.const_mul 4)).sub (hlog_sub.const_mul 2)
    rw [show (-2 : ℝ) - 6 + 4 * 0 - 2 * 0 = -8 by norm_num] at hall
    exact hall
  exact hG.comp hL_atTop

private lemma tendsto_delta_div_archLStar :
    Filter.Tendsto (fun delta : ℝ => delta / archLStar delta)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hL_atTop : Filter.Tendsto (fun delta : ℝ => Real.log (2 / delta))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := tendsto_log_two_div
  have h1 : Filter.Tendsto (fun L : ℝ => 1 / Real.sqrt L) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun x hx => by
        have := Real.sqrt_le_sqrt hx
        rw [Real.sqrt_sq (le_max_left 0 b)] at this
        exact le_trans (le_max_right 0 b) this⟩
    have hc := tendsto_inv_atTop_zero.comp hsq
    simpa [Function.comp_def, one_div] using hc
  have hbound : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ delta / archLStar delta ∧ delta / archLStar delta ≤ 1 / Real.sqrt (Real.log (2 / delta)) := by
    filter_upwards [self_mem_nhdsWithin, hL_atTop.eventually_gt_atTop 4] with delta hdelta hL4
    set L := Real.log (2 / delta)
    have hLpos : 0 < L := by linarith
    have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
    have hcosh_ge : Real.sqrt L ≤ Real.cosh (archUStar delta / 2) := by
      unfold archUStar
      have hexp : Real.exp (Real.log (4 * L) / 2) = 2 * Real.sqrt L := by
        have hsq : Real.exp (Real.log (4 * L) / 2) ^ 2 = (2 * Real.sqrt L) ^ 2 := by
          rw [sq, ← Real.exp_add, show Real.log (4 * L) / 2 + Real.log (4 * L) / 2 =
            Real.log (4 * L) by ring, Real.exp_log (by linarith), mul_pow,
            Real.sq_sqrt (le_of_lt hLpos)]
          ring
        nlinarith [Real.exp_pos (Real.log (4 * L) / 2)]
      rw [Real.cosh_eq, hexp]
      linarith [Real.exp_pos (-(Real.log (4 * L) / 2))]
    have hEq : delta / archLStar delta = 1 / Real.cosh (archUStar delta / 2) := by
      unfold archLStar
      field_simp [ne_of_gt hdelta, ne_of_gt (Real.cosh_pos _)]
    rw [hEq]
    exact ⟨by positivity, one_div_le_one_div_of_le hsqL hcosh_ge⟩
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
    (h1.comp hL_atTop)

theorem proof_thm_1_4_repulsion :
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
        False)) := by
  have hpart4 : ∀ C_err : ℝ, 0 ≤ C_err →
      ∀ᶠ delta in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (archRadialCost delta - competitorRadialLower delta) +
          (8 / 100) * archLStar delta + C_err * delta ≤ -(79 / 10) * archLStar delta := by
    intro C_err _
    have hsum : Filter.Tendsto
        (fun delta : ℝ =>
          (archRadialCost delta - competitorRadialLower delta) / archLStar delta +
            (8 / 100) + C_err * (delta / archLStar delta))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-792 / 100)) := by
      have h1 := tendsto_arch_ratio_neg_eight.add (tendsto_const_nhds (x := (8 / 100 : ℝ)))
      have h2 := h1.add (tendsto_delta_div_archLStar.const_mul C_err)
      rw [show (-8 : ℝ) + 8 / 100 + C_err * 0 = -792 / 100 by ring] at h2
      exact h2
    have hlt : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (archRadialCost delta - competitorRadialLower delta) / archLStar delta +
          (8 / 100) + C_err * (delta / archLStar delta) < -(79 / 10) :=
      hsum.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt] with delta hdelta h
    have hlpos : 0 < archLStar delta := mul_pos hdelta (Real.cosh_pos _)
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt h) (le_of_lt hlpos)
    have hEq : ((archRadialCost delta - competitorRadialLower delta) / archLStar delta +
        8 / 100 + C_err * (delta / archLStar delta)) * archLStar delta =
        (archRadialCost delta - competitorRadialLower delta) +
          (8 / 100) * archLStar delta + C_err * delta := by
      field_simp [ne_of_gt hlpos]
    linarith
  refine ⟨?_, ?_, tendsto_arch_ratio_neg_eight, hpart4, ?_⟩
  · intro delta uMin uStar hdelta
    refine ⟨fun u => hasDerivAt_archTwist delta u hdelta, ?_⟩
    have hcont : Continuous (archTwistIntegrand delta) := by
      unfold archTwistIntegrand
      apply Continuous.div
      · have htanh : Continuous (fun u : ℝ => Real.tanh (u / 2)) := by
          have : (fun u : ℝ => Real.tanh (u / 2)) = fun u => Real.sinh (u / 2) / Real.cosh (u / 2) := by
            funext u; exact Real.tanh_eq_sinh_div_cosh (u / 2)
          rw [this]
          exact (Real.continuous_sinh.comp (continuous_id.div_const 2)).div
            (Real.continuous_cosh.comp (continuous_id.div_const 2)) (fun u => ne_of_gt (Real.cosh_pos _))
        exact (continuous_id.mul htanh).sub continuous_const
      · exact continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2))
      · intro u; exact ne_of_gt (mul_pos (by linarith) (Real.cosh_pos _))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_archTwist delta u hdelta)
      (hcont.intervalIntegrable uMin uStar)
    rw [hint]
    ring
  · intro delta u hdelta
    have hcpos : 0 < Real.cosh (u / 2) := Real.cosh_pos _
    rw [Real.log_div (by norm_num) (ne_of_gt (mul_pos hdelta hcpos)),
      Real.log_mul (ne_of_gt hdelta) (ne_of_gt hcpos),
      Real.log_div (by norm_num) (ne_of_gt hdelta)]
    ring
  · intro S
    have hev := hpart4 S.errConst S.errConst_nonneg
    have hsmall : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        delta ≤ S.delta0 ∧ delta < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds S.delta0_pos),
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with δ h1 h2
      exact ⟨le_of_lt h1, h2⟩
    have hcomb : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < delta ∧ delta ≤ S.delta0 ∧ delta < 1 ∧
        (archRadialCost delta - competitorRadialLower delta) +
          (8 / 100) * archLStar delta + S.errConst * delta ≤ -(79 / 10) * archLStar delta := by
      filter_upwards [self_mem_nhdsWithin, hsmall, hev] with δ hpos hs h4
      exact ⟨hpos, hs.1, hs.2, h4⟩
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨δ, hδpos, hδle, hδ1, hshort⟩ := hcomb.exists
    have hdiff : S.archTotalLen δ - S.approxLen δ ≤ -(79 / 10) * archLStar δ :=
      le_trans (S.arch_minus_approx δ hδpos hδle) hshort
    refine ⟨⟨δ, hδpos, hδle, hdiff⟩, ?_⟩
    intro D hup hlo
    have h1 := hup δ hδpos hδle
    have h2 := hlo δ hδpos hδle
    have hl_ge : δ ≤ archLStar δ := by
      unfold archLStar
      have := Real.one_le_cosh (archUStar δ / 2)
      nlinarith
    have hδ_le_1000 : δ ≤ 1 / 1000 := le_trans hδle S.delta0_le
    have hpow : 4 * δ ^ 10 < (79 / 10) * δ := by
      have h9 : δ ^ 9 ≤ (1 / 1000 : ℝ) ^ 9 := pow_le_pow_left₀ (le_of_lt hδpos) hδ_le_1000 9
      have h10 : δ ^ 10 = δ * δ ^ 9 := by ring
      rw [h10]
      norm_num at h9
      nlinarith
    linarith

theorem proof_archShorteningData_nonempty : Nonempty ArchShorteningData := by
  refine ⟨{
    approxLen := competitorRadialLower
    archTotalLen := archRadialCost
    delta0 := 1 / 1000
    delta0_pos := by norm_num
    delta0_le := le_rfl
    errConst := 0
    errConst_nonneg := le_rfl
    arch_minus_approx := fun δ hδ _ => by
      have hlpos : 0 < archLStar δ := mul_pos hδ (Real.cosh_pos _)
      linarith
  }⟩

end Earthquake079A
