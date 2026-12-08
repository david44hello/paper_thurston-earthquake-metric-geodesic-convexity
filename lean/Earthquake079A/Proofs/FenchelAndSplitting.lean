/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Earthquake079A.Defs.FenchelDuality
public import Earthquake079A.Defs.HyperbolicCollar

/-!
# Proof Module: Gap Comparison, Collar `ℓ¹`-Splitting, and Symplectic Fenchel Duality

Lane B (`FenchelAndSplitting`): proves `proof_lem_4_3_gap_comp`, `proof_thm_4_5_collar_split`,
`proof_lem_4_6_MS_bound`, `proof_thm_4_7_fenchel`, and `proof_symplecticPolarSystem_nonempty`.
-/

@[expose] public section

namespace Earthquake079A

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

private lemma tanh_sub_tanh (a b : ℝ) :
    Real.tanh b - Real.tanh a = Real.sinh (b - a) / (Real.cosh a * Real.cosh b) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
  have ha : Real.cosh a ≠ 0 := ne_of_gt (Real.cosh_pos a)
  have hb : Real.cosh b ≠ 0 := ne_of_gt (Real.cosh_pos b)
  field_simp

private lemma tanh_lt_tanh {a b : ℝ} (h : a < b) : Real.tanh a < Real.tanh b := by
  have hdiff : 0 < Real.tanh b - Real.tanh a := by
    rw [tanh_sub_tanh]
    exact div_pos (sinh_pos_of_pos (sub_pos.mpr h))
      (mul_pos (Real.cosh_pos a) (Real.cosh_pos b))
  linarith

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_of_pos hx) (Real.cosh_pos x)

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have h : 0 < Real.exp (-x) := Real.exp_pos (-x)
  linarith

theorem proof_lem_4_3_gap_comp :
    (∀ u l g : ℝ, 0 < l → l ≤ 1 / 10 → 8 * l ≤ |u| →
      |u| + l / 2 < g → g < |u| + 7 * l / 2 →
      Real.tanh (|u| / 2) < Real.tanh (|u| / 2 + l / 4) ∧
      Real.tanh (|u| / 2 + l / 4) < Real.tanh (g / 2) ∧
      Real.tanh (g / 2) < Real.tanh (|u| / 2 + 7 * l / 4) ∧
      Real.tanh (|u| / 2 + 7 * l / 4) < Real.tanh (|u| / 2) + 2 * l) ∧
    (∀ x L η ε : ℝ, 0 ≤ L → x ≤ L → |η| ≤ ε → 0 ≤ ε →
      (1 + η) * x ≤ (1 - ε) * x + 2 * ε * L) := by
  constructor
  · intro u l g hl hl10 _hu hgl hgu
    refine ⟨tanh_lt_tanh (by linarith), tanh_lt_tanh (by linarith), tanh_lt_tanh (by linarith), ?_⟩
    have hdiff : Real.tanh (|u| / 2 + 7 * l / 4) - Real.tanh (|u| / 2) ≤
        Real.sinh (7 * l / 4) := by
      rw [tanh_sub_tanh]
      have hsub : |u| / 2 + 7 * l / 4 - |u| / 2 = 7 * l / 4 := by ring
      rw [hsub]
      have h1 : 1 ≤ Real.cosh (|u| / 2) := one_le_cosh_real _
      have h2 : 1 ≤ Real.cosh (|u| / 2 + 7 * l / 4) := one_le_cosh_real _
      have hprod : 1 ≤ Real.cosh (|u| / 2) * Real.cosh (|u| / 2 + 7 * l / 4) := by nlinarith
      have hsinh_nn : 0 ≤ Real.sinh (7 * l / 4) := le_of_lt (sinh_pos_of_pos (by linarith))
      exact div_le_self hsinh_nn hprod
    set h := 7 * l / 4 with hh_def
    have hh_pos : 0 < h := by linarith
    have hh_le : h ≤ 7 / 40 := by linarith
    have h1mh_pos : 0 < 1 - h := by linarith
    have hexp_neg : 1 - h ≤ Real.exp (-h) := by
      have := Real.add_one_le_exp (-h)
      linarith
    have hexp_pos : Real.exp h ≤ (1 - h)⁻¹ := by
      rw [← inv_inv (Real.exp h), ← Real.exp_neg]
      exact inv_anti₀ h1mh_pos hexp_neg
    have hsinh_le : Real.sinh h ≤ ((1 - h)⁻¹ - (1 - h)) / 2 := by
      rw [Real.sinh_eq]
      linarith
    have hbound : ((1 - h)⁻¹ - (1 - h)) / 2 < 2 * l := by
      have hkey : (1 - h)⁻¹ - (1 - h) = h * (2 - h) / (1 - h) := by
        field_simp
        ring
      rw [hkey, div_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · intro x L η ε hL hxL hη hε
    have hη_lo : -ε ≤ η := (abs_le.mp hη).1
    have hη_hi : η ≤ ε := (abs_le.mp hη).2
    nlinarith

theorem proof_thm_4_5_collar_split (S : SymplecticPolarSystem) :
    ∀ (vX : S.V) (dl dtheta l C8 normS : ℝ),
      0 < l → l ≤ 1 / 10 → 0 ≤ C8 → C8 * l ^ 2 ≤ 1 →
      (∀ w : S.V, S.normTh w ≤ 1 → (1 - C8 * l ^ 2) * S.pairing w vX ≤ normS) →
      (∀ w : S.V, S.normTh w ≤ 1 →
        (1 - C8 * l ^ 2) * S.pairing w vX + 2 * Real.log (2 / l) * |dl| + l ^ 2 * dtheta ≤ normS) →
      (1 - C8 * l ^ 2) * S.normE vX ≤ normS ∧
      (1 - C8 * l ^ 2) * S.normE vX + 2 * Real.log (2 / l) * |dl| + l ^ 2 * dtheta ≤ normS := by
  intro vX dl dtheta l C8 normS _hl _hl10 _hC8 _hC8l h1 h2
  obtain ⟨w, hw_le, hw_eq⟩ := S.polar_attained vX
  exact ⟨hw_eq ▸ h1 w hw_le, hw_eq ▸ h2 w hw_le⟩

theorem proof_lem_4_6_MS_bound :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (H : V → ℝ → ℝ) (MS : ℝ),
      IsJointlyConvex H → IsPosHomog1 H → H 0 1 ≤ MS →
      ∀ v s1 s2, 0 ≤ s1 → s1 ≤ s2 → H v s2 ≤ H v s1 + MS * (s2 - s1)) ∧
    (∀ (S : SymplecticPolarSystem) (v : S.V) (s1 s2 : ℝ),
      0 ≤ s1 → s1 ≤ s2 → S.Heff v s2 ≤ S.Heff v s1 + S.MS * (s2 - s1)) := by
  have hgen : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (H : V → ℝ → ℝ) (MS : ℝ),
      IsJointlyConvex H → IsPosHomog1 H → H 0 1 ≤ MS →
      ∀ v s1 s2, 0 ≤ s1 → s1 ≤ s2 → H v s2 ≤ H v s1 + MS * (s2 - s1) := by
    intro V _ _ H MS hconv hhom hMS v s1 s2 hs1 hs12
    set d := s2 - s1 with hd_def
    have hd : 0 ≤ d := sub_nonneg.mpr hs12
    have hstep := hconv (1 / 2) (1 / 2) ((2 : ℝ) • v) 0 (2 * s1) (2 * d)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
    have hv_eq : (1 / 2 : ℝ) • ((2 : ℝ) • v) + (1 / 2 : ℝ) • (0 : V) = v := by
      rw [smul_smul, smul_zero, add_zero]
      norm_num
    have hs_eq : (1 / 2 : ℝ) * (2 * s1) + (1 / 2 : ℝ) * (2 * d) = s2 := by
      rw [hd_def]; ring
    rw [hv_eq, hs_eq] at hstep
    have h1 : H ((2 : ℝ) • v) (2 * s1) = 2 * H v s1 := hhom 2 v s1 (by norm_num) hs1
    have h2 : H 0 (2 * d) = (2 * d) * H 0 1 := by
      have := hhom (2 * d) 0 1 (by linarith) (by norm_num)
      simpa using this
    rw [h1, h2] at hstep
    nlinarith
  refine ⟨hgen, ?_⟩
  intro S v s1 s2 hs1 hs12
  let : AddCommGroup S.V := S.instAddCommGroup
  let : Module ℝ S.V := S.instModule
  exact hgen S.V S.Heff S.MS S.Heff_convex S.Heff_homog S.Heff_zero_one_le v s1 s2 hs1 hs12

theorem proof_thm_4_7_fenchel :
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
        (2 * C7 * S.MStar) * l / Real.tanh (u / 2) * s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ ω normTh h0 hStar hω _hnorm_nn hnorm_smul hrad v s M hs hopen w hw
    by_contra hgt
    push Not at hgt
    set Δ := ω w v + s * h0 w - M with hΔ_def
    have hΔ_pos : 0 < Δ := sub_pos.mpr hgt
    set A := ω w v + s * h0 w - s * hStar
    set r := 1 - min (1 / 2) (Δ / (2 * (|A| + 1))) with hr_def
    have hmin_pos : 0 < min (1 / 2) (Δ / (2 * (|A| + 1))) :=
      lt_min (by norm_num) (div_pos hΔ_pos (by positivity))
    have hmin_le_half : min (1 / 2) (Δ / (2 * (|A| + 1))) ≤ 1 / 2 := min_le_left _ _
    have hmin_le_ratio : min (1 / 2) (Δ / (2 * (|A| + 1))) ≤ Δ / (2 * (|A| + 1)) :=
      min_le_right _ _
    have hr_nn : 0 ≤ r := by linarith
    have hr_lt : r < 1 := by linarith
    have hnorm_rw : normTh (r • w) < 1 := by
      rw [hnorm_smul r w hr_nn]
      nlinarith
    have hleM : ω (r • w) v + s * h0 (r • w) ≤ M := hopen (r • w) hnorm_rw
    have hrad_w : r * h0 w + (1 - r) * hStar ≤ h0 (r • w) := hrad r w hr_nn (le_of_lt hr_lt) hw
    have hlin : r * (ω w v + s * h0 w) + (1 - r) * (s * hStar) ≤ M := by
      have h1 : ω (r • w) v = r * ω w v := hω r w v
      have h2 : s * (r * h0 w + (1 - r) * hStar) ≤ s * h0 (r • w) :=
        mul_le_mul_of_nonneg_left hrad_w hs
      linarith
    have h1mr : (1 - r) * A ≤ Δ / 2 := by
      have hA_le : A ≤ |A| + 1 := by linarith [le_abs_self A]
      have h1mr_nn : 0 ≤ 1 - r := by linarith
      have hmul : (1 - r) * (|A| + 1) ≤ Δ / 2 := by
        have hpos : (0 : ℝ) < |A| + 1 := by positivity
        have hstep : 1 - r ≤ Δ / (2 * (|A| + 1)) := by linarith
        have := mul_le_mul_of_nonneg_right hstep (le_of_lt hpos)
        calc (1 - r) * (|A| + 1)
            ≤ Δ / (2 * (|A| + 1)) * (|A| + 1) := this
          _ = Δ / 2 := by field_simp
      nlinarith
    have hident : r * (ω w v + s * h0 w) + (1 - r) * (s * hStar) =
        ω w v + s * h0 w - (1 - r) * A := by
      simp only [A]; ring
    linarith
  · intro S v s1 s2 hs1 hs12
    let : AddCommGroup S.V := S.instAddCommGroup
    constructor
    · apply S.Heff_is_sup v s1 (S.Heff v s2) hs1
      intro w hw
      have h0_nn : 0 ≤ S.h0 w := S.h0_nonneg w hw
      calc S.pairing w v + s1 * S.h0 w
          ≤ S.pairing w v + s2 * S.h0 w := by nlinarith
        _ ≤ S.Heff v s2 := S.Heff_ge_dual v s2 w (le_trans hs1 hs12) hw
    · apply max_le
      · obtain ⟨w, hw, hweq⟩ := S.polar_attained v
        have h0_nn : 0 ≤ S.h0 w := S.h0_nonneg w hw
        have hdual := S.Heff_ge_dual v s1 w hs1 hw
        nlinarith
      · have hzero_le : S.normTh 0 ≤ 1 := by rw [S.normTh_zero]; norm_num
        have hdual := S.Heff_ge_dual v s1 0 hs1 hzero_le
        rw [S.pairing_zero_left, zero_add, S.h0_zero] at hdual
        have hlog := S.hStar_ge
        nlinarith
  · intro S v s u l C7 CS Htilde hs hl hu hC7 h3C7l h4C7 hHt hMStar hHeff_nn
    have ht_pos : 0 < Real.tanh (u / 2) := tanh_pos_of_pos (by linarith)
    have ht_lt1 : Real.tanh (u / 2) < 1 := tanh_lt_one (u / 2)
    have hs_le : s ≤ s / Real.tanh (u / 2) := le_div_iff₀ ht_pos |>.mpr (by nlinarith)
    have hsub := proof_lem_4_6_MS_bound.2 S v s (s / Real.tanh (u / 2)) hs hs_le
    have hdiff_eq : s / Real.tanh (u / 2) - s = (1 / Real.tanh (u / 2) - 1) * s := by ring
    rw [hdiff_eq] at hsub
    have h1m_pos : 0 < 1 - 3 * C7 * l := by linarith
    have hcomb : (1 - 3 * C7 * l) * Htilde ≤
        S.Heff v s + S.MS * ((1 / Real.tanh (u / 2) - 1) * s) +
          C7 * S.MStar * l * s / Real.tanh (u / 2) := by linarith
    have hC7l_pos : 0 < C7 * l := mul_pos hC7 hl
    have hinv_le1 : (1 - 3 * C7 * l)⁻¹ ≤ 1 + CS * l := by
      rw [inv_le_iff_one_le_mul₀ h1m_pos]
      have h1 : 1 ≤ (1 - 3 * C7 * l) * (1 + 4 * C7 * l) := by nlinarith
      have h2 : (1 - 3 * C7 * l) * (1 + 4 * C7 * l) ≤ (1 - 3 * C7 * l) * (1 + CS * l) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt h1m_pos)
        nlinarith
      linarith
    have hinv_le2 : (1 - 3 * C7 * l)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1m_pos]
      linarith
    have hinv_pos : 0 ≤ (1 - 3 * C7 * l)⁻¹ := inv_nonneg.mpr (le_of_lt h1m_pos)
    have hstep := mul_le_mul_of_nonneg_left hcomb hinv_pos
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1m_pos), one_mul] at hstep
    have hterm2_nn : 0 ≤ S.MS * ((1 / Real.tanh (u / 2) - 1) * s) := by
      have h1t : 0 ≤ 1 / Real.tanh (u / 2) - 1 := by
        rw [sub_nonneg, one_le_div ht_pos]
        exact le_of_lt ht_lt1
      have hMS := le_of_lt S.MS_pos
      exact mul_nonneg hMS (mul_nonneg h1t hs)
    have hterm3_nn : 0 ≤ C7 * S.MStar * l * s / Real.tanh (u / 2) := by
      exact div_nonneg (by positivity) (le_of_lt ht_pos)
    have ht1 : (1 - 3 * C7 * l)⁻¹ * S.Heff v s ≤ (1 + CS * l) * S.Heff v s :=
      mul_le_mul_of_nonneg_right hinv_le1 hHeff_nn
    have ht2 : (1 - 3 * C7 * l)⁻¹ * (S.MS * ((1 / Real.tanh (u / 2) - 1) * s)) ≤
        2 * S.MS * (1 / Real.tanh (u / 2) - 1) * s := by
      have := mul_le_mul_of_nonneg_right hinv_le2 hterm2_nn
      linarith
    have ht3 : (1 - 3 * C7 * l)⁻¹ * (C7 * S.MStar * l * s / Real.tanh (u / 2)) ≤
        (2 * C7 * S.MStar) * l / Real.tanh (u / 2) * s := by
      have := mul_le_mul_of_nonneg_right hinv_le2 hterm3_nn
      calc (1 - 3 * C7 * l)⁻¹ * (C7 * S.MStar * l * s / Real.tanh (u / 2))
          ≤ 2 * (C7 * S.MStar * l * s / Real.tanh (u / 2)) := this
        _ = (2 * C7 * S.MStar) * l / Real.tanh (u / 2) * s := by ring
    linarith

theorem proof_symplecticPolarSystem_nonempty : Nonempty SymplecticPolarSystem := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  exact ⟨{
    V := ℝ
    instAddCommGroup := inferInstance
    instModule := inferInstance
    pairing := fun _ _ => 0
    pairing_linear_left := fun _ _ _ => by ring
    pairing_zero_left := fun _ => rfl
    normTh := fun _ => 0
    normE := fun _ => 0
    normTh_nonneg := fun _ => le_rfl
    normTh_zero := rfl
    normTh_smul := fun _ _ _ => by ring
    normE_nonneg := fun _ => le_rfl
    polar_upper := fun _ _ _ => le_rfl
    polar_attained := fun _ => ⟨0, by norm_num, rfl⟩
    h0 := fun _ => 2 * Real.log 2
    hStar := 2 * Real.log 2
    MStar := 2 * Real.log 2
    hStar_ge := le_rfl
    h0_nonneg := fun _ _ => by linarith
    h0_le_MStar := fun _ _ => le_rfl
    h0_radial := fun r _ _ _ _ => by linarith
    h0_zero := rfl
    Heff := fun _ s => (2 * Real.log 2) * s
    MS := 2
    MS_pos := by norm_num
    Heff_convex := fun a b _ _ s1 s2 _ _ _ _ _ => by linarith
    Heff_homog := fun t _ s _ _ => by ring
    Heff_zero_one_le := by linarith
    Heff_ge_dual := fun _ s _ _ _ => by linarith
    Heff_is_sup := fun v s M _ hM => by
      have h0 := hM 0 (by norm_num)
      linarith
  }⟩

end Earthquake079A
