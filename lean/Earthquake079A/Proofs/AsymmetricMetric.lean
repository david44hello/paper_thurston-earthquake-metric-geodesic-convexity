/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Earthquake079A.Defs.AsymmetricMetric
public import Earthquake079A.Defs.HyperbolicCollar
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Proof Module: Convergence-Symmetry, Hysteresis, Slice Balls, Quotient Metric, and Geodesics

Lane B (`AsymmetricMetric`): proves `proof_thm_1_2_conv_sym`, `proof_lem_3_1_modulus`,
`proof_lem_3_2_slice`, `proof_lem_3_3_hysteresis`, `proof_lem_3_4_quotient_compact`,
`proof_lem_3_5_onesided`, `proof_cor_3_6_interior_reduction`, `proof_thm_1_3_existence`,
`proof_thm_1_1_convexity`, `proof_equivariantAugSpace_nonempty`, and
`proof_hysteresisCurveData_nonempty`.
-/

@[expose] public section

namespace Earthquake079A

private lemma tendsto_zero_of_nonneg_of_le_tendsto_zero {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ≤ g n)
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) :=
  squeeze_zero hf hfg hg

private lemma extract_subseq_ge {f : ℕ → ℝ} {ε : ℝ}
    (h : ∀ N : ℕ, ∃ n ≥ N, ε ≤ f n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ε ≤ f (ψ k) := by
  let step : ℕ → ℕ := fun m => Classical.choose (h m)
  have hstep : ∀ m, m ≤ step m ∧ ε ≤ f (step m) := fun m => Classical.choose_spec (h m)
  let ψ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step (prev + 1))
  refine ⟨ψ, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    exact Nat.lt_of_succ_le (hstep (ψ k + 1)).1
  · intro k
    cases k with
    | zero => exact (hstep 0).2
    | succ k => exact (hstep (ψ k + 1)).2

private lemma thm_1_2_forward (E : EquivariantAugSpace) (p q : ℕ → E.X) :
    Filter.Tendsto (fun n => E.de.dist (p n) (q n)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n => @dist E.X E.instMetric.toDist (p n) (q n))
        Filter.atTop (nhds 0) := by
  let : MetricSpace E.X := E.instMetric
  let : Group E.G := E.instGroup
  let : MulAction E.G E.X := E.instAction
  constructor
  · intro hde
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (p n) (q n) := by
      intro N
      obtain ⟨n, hn, hge⟩ := hfreq N
      refine ⟨n, hn, ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hge
    obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extract_subseq_ge hfreq'
    obtain ⟨φ, x0, g, hφ_mono, hlift⟩ := E.quotient_lift (p ∘ ψ)
    let p' : ℕ → E.X := fun k => g k • p (ψ (φ k))
    let q' : ℕ → E.X := fun k => g k • q (ψ (φ k))
    have hde_sub : Filter.Tendsto (fun k => E.de.dist (p' k) (q' k)) Filter.atTop (nhds 0) := by
      have hcomp := hde.comp (hψ_mono.comp hφ_mono).tendsto_atTop
      refine hcomp.congr fun k => ?_
      exact (E.isom_e (g k) (p (ψ (φ k))) (q (ψ (φ k)))).symm
    have hde_x0_q' : Filter.Tendsto (fun k => E.de.dist x0 (q' k)) Filter.atTop (nhds 0) := by
      have hsum : Filter.Tendsto (fun k => E.C1 * dist (p' k) x0 + E.de.dist (p' k) (q' k))
          Filter.atTop (nhds 0) := by
        simpa using (hlift.const_mul E.C1).add hde_sub
      refine tendsto_zero_of_nonneg_of_le_tendsto_zero (fun k => E.de.dist_nonneg _ _) (fun k => ?_) hsum
      have htri := E.de.dist_triangle x0 (p' k) (q' k)
      have hup := E.coarse_upper x0 (p' k)
      have hsym : dist x0 (p' k) = dist (p' k) x0 := dist_comm _ _
      rw [hsym] at hup
      linarith
    have hq'_x0 : Filter.Tendsto (fun k => dist (q' k) x0) Filter.atTop (nhds 0) :=
      E.fixed_base_conv x0 q' hde_x0_q'
    have hp'_q' : Filter.Tendsto (fun k => dist (p' k) (q' k)) Filter.atTop (nhds 0) := by
      have hsum : Filter.Tendsto (fun k => dist (p' k) x0 + dist (q' k) x0)
          Filter.atTop (nhds 0) := by
        simpa using hlift.add hq'_x0
      refine tendsto_zero_of_nonneg_of_le_tendsto_zero (fun _ => dist_nonneg) (fun k => ?_) hsum
      calc dist (p' k) (q' k)
          ≤ dist (p' k) x0 + dist x0 (q' k) := dist_triangle _ _ _
        _ = dist (p' k) x0 + dist (q' k) x0 := by rw [dist_comm x0 (q' k)]
    rw [Metric.tendsto_atTop] at hp'_q'
    obtain ⟨K, hK⟩ := hp'_q' ε hε
    have hlt := hK K le_rfl
    have hge := hψ_ge (φ K)
    have hisom : dist (p' K) (q' K) = dist (p (ψ (φ K))) (q (ψ (φ K))) :=
      E.isom_wp (g K) _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hisom] at hlt
    linarith
  · intro hdwp
    have hmul : Filter.Tendsto (fun n => E.C1 * dist (p n) (q n)) Filter.atTop (nhds 0) := by
      simpa using hdwp.const_mul E.C1
    exact tendsto_zero_of_nonneg_of_le_tendsto_zero
      (fun n => E.de.dist_nonneg _ _) (fun n => E.coarse_upper _ _) hmul

theorem proof_thm_1_2_conv_sym (E : EquivariantAugSpace) :
    (∀ p q : ℕ → E.X,
      (Filter.Tendsto (fun n => E.de.dist (p n) (q n)) Filter.atTop (nhds 0) ↔
        Filter.Tendsto (fun n => @dist E.X E.instMetric.toDist (p n) (q n))
          Filter.atTop (nhds 0)) ∧
      (Filter.Tendsto (fun n => @dist E.X E.instMetric.toDist (p n) (q n))
          Filter.atTop (nhds 0) ↔
        Filter.Tendsto (fun n => E.de.dist (q n) (p n)) Filter.atTop (nhds 0))) ∧
    IsConvergenceSymmetric E.de.dist := by
  let : MetricSpace E.X := E.instMetric
  have hpair : ∀ p q : ℕ → E.X,
      (Filter.Tendsto (fun n => E.de.dist (p n) (q n)) Filter.atTop (nhds 0) ↔
        Filter.Tendsto (fun n => dist (p n) (q n)) Filter.atTop (nhds 0)) ∧
      (Filter.Tendsto (fun n => dist (p n) (q n)) Filter.atTop (nhds 0) ↔
        Filter.Tendsto (fun n => E.de.dist (q n) (p n)) Filter.atTop (nhds 0)) := by
    intro p q
    refine ⟨thm_1_2_forward E p q, ?_⟩
    have hcomm : (fun n => dist (p n) (q n)) = (fun n => dist (q n) (p n)) := by
      funext n; exact dist_comm _ _
    rw [hcomm]
    exact (thm_1_2_forward E q p).symm
  refine ⟨hpair, ?_⟩
  intro p q
  exact (hpair p q).1.trans (hpair p q).2

theorem proof_lem_3_1_modulus :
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
        (∀ p q : E.X, @dist E.X E.instMetric.toDist p q ≤ ω (E.de.dist p q))) := by
  have hgen : ∀ (X : Type) (de dwp : X → X → ℝ) (D1 D2 : ℝ),
      0 < D1 → 0 ≤ D2 →
      (∀ p q, 0 ≤ de p q) → (∀ p q, 0 ≤ dwp p q) →
      (∀ p q, D1 * dwp p q - D2 ≤ de p q) →
      (∀ p q : ℕ → X,
        Filter.Tendsto (fun n => de (p n) (q n)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => dwp (p n) (q n)) Filter.atTop (nhds 0)) →
      ∃ ω : ℝ → ℝ, MonotoneOn ω (Set.Ici 0) ∧ (∀ δ ≥ 0, 0 ≤ ω δ) ∧
        Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        (∀ p q, dwp p q ≤ ω (de p q)) := by
    intro X de dwp D1 D2 hD1 hD2 hde_nn hdwp_nn hcoarse hconv
    let S : ℝ → Set ℝ := fun δ => {0} ∪ {r : ℝ | ∃ p q : X, de p q ≤ δ ∧ r = dwp p q}
    let ω : ℝ → ℝ := fun δ => sSup (S δ)
    have hSne : ∀ δ, (S δ).Nonempty := fun δ => ⟨0, Or.inl rfl⟩
    have hSbdd : ∀ δ, 0 ≤ δ → BddAbove (S δ) := by
      intro δ hδ
      refine ⟨(δ + D2) / D1, ?_⟩
      rintro r (rfl | ⟨p, q, hle, rfl⟩)
      · exact div_nonneg (by linarith) (le_of_lt hD1)
      · have h1 := hcoarse p q
        rw [le_div_iff₀ hD1]
        linarith
    have hmono : MonotoneOn ω (Set.Ici 0) := by
      intro δ1 hδ1 δ2 hδ2 h12
      apply csSup_le_csSup (hSbdd δ2 hδ2) (hSne δ1)
      rintro r (rfl | ⟨p, q, hle, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨p, q, le_trans hle h12, rfl⟩
    have hnn : ∀ δ ≥ 0, 0 ≤ ω δ := fun δ hδ => le_csSup (hSbdd δ hδ) (Or.inl rfl)
    have hdom : ∀ p q, dwp p q ≤ ω (de p q) := by
      intro p q
      exact le_csSup (hSbdd (de p q) (hde_nn p q)) (Or.inr ⟨p, q, le_rfl, rfl⟩)
    have htend : Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hexN : ∃ N : ℕ, ω (1 / ((N : ℝ) + 1)) < ε := by
        by_contra hall
        push Not at hall
        have hexpq : ∀ n : ℕ, ∃ pq : X × X,
            de pq.1 pq.2 ≤ 1 / ((n : ℝ) + 1) ∧ ε / 2 < dwp pq.1 pq.2 := by
          intro n
          have hlt : ε / 2 < ω (1 / ((n : ℝ) + 1)) := by
            have := hall n
            linarith
          obtain ⟨r, hrS, hrr⟩ := exists_lt_of_lt_csSup (hSne _) hlt
          rcases hrS with rfl | ⟨p, q, hle, rfl⟩
          · linarith
          · exact ⟨(p, q), hle, hrr⟩
        let p : ℕ → X := fun n => (Classical.choose (hexpq n)).1
        let q : ℕ → X := fun n => (Classical.choose (hexpq n)).2
        have hde_seq : Filter.Tendsto (fun n => de (p n) (q n)) Filter.atTop (nhds 0) :=
          tendsto_zero_of_nonneg_of_le_tendsto_zero
            (fun n => hde_nn (p n) (q n))
            (fun n => (Classical.choose_spec (hexpq n)).1)
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hdwp_seq := hconv p q hde_seq
        rw [Metric.tendsto_atTop] at hdwp_seq
        obtain ⟨K, hK⟩ := hdwp_seq (ε / 2) (by linarith)
        have h1 := hK K le_rfl
        have h2 := (Classical.choose_spec (hexpq K)).2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdwp_nn _ _)] at h1
        linarith
      obtain ⟨N, hN⟩ := hexN
      refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
      intro δ hδ_pos hδ_lt
      have hδ0 : 0 < δ := hδ_pos
      have hδ_le : δ ≤ 1 / ((N : ℝ) + 1) := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ_lt
        exact le_of_lt hδ_lt
      have hN_nn : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
      have hω_le : ω δ ≤ ω (1 / ((N : ℝ) + 1)) :=
        hmono (le_of_lt hδ0) hN_nn hδ_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn δ (le_of_lt hδ0))]
      linarith
    exact ⟨ω, hmono, hnn, htend, hdom⟩
  refine ⟨hgen, ?_⟩
  intro E
  let : MetricSpace E.X := E.instMetric
  exact hgen E.X E.de.dist dist E.D1 E.D2 E.D1_pos E.D2_nonneg
    E.de.dist_nonneg (fun _ _ => dist_nonneg) E.coarse_lower
    (fun p q h => (proof_thm_1_2_conv_sym E).1 p q |>.1.mp h)

theorem proof_lem_3_2_slice :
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
        @SMul.smul E.G E.X E.instAction.toSMul g w = w) := by
  have hgen : ∀ (X G : Type) [MetricSpace X] [Group G] [MulAction G X] (w : X),
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ g : ℕ → G, Filter.Tendsto (fun k => dist (g k • w) w) Filter.atTop (nhds 0) →
        ∃ K : ℕ, ∀ k ≥ K, g k • w = w) →
      ∃ r > 0, ∀ (g : G) (u v : X),
        dist u w < r → dist v w < r → g • u = v → g • w = w := by
    intro X G _ _ _ w hisom hdisc
    by_contra hno
    push Not at hno
    have hex : ∀ k : ℕ, ∃ guv : G × X × X,
        dist guv.2.1 w < 1 / ((k : ℝ) + 1) ∧
        dist guv.2.2 w < 1 / ((k : ℝ) + 1) ∧
        guv.1 • guv.2.1 = guv.2.2 ∧
        guv.1 • w ≠ w := by
      intro k
      obtain ⟨g, u, v, hu, hv, hgu, hne⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨(g, u, v), hu, hv, hgu, hne⟩
    let g : ℕ → G := fun k => (Classical.choose (hex k)).1
    let u : ℕ → X := fun k => (Classical.choose (hex k)).2.1
    let v : ℕ → X := fun k => (Classical.choose (hex k)).2.2
    have htend : Filter.Tendsto (fun k => dist (g k • w) w) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * (1 / ((k : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      refine tendsto_zero_of_nonneg_of_le_tendsto_zero (fun _ => dist_nonneg) (fun k => ?_) h2
      have hsp := Classical.choose_spec (hex k)
      have hgu : g k • u k = v k := hsp.2.2.1
      have hu_lt : dist (u k) w < 1 / ((k : ℝ) + 1) := hsp.1
      have hv_lt : dist (v k) w < 1 / ((k : ℝ) + 1) := hsp.2.1
      have h1 : dist (g k • w) (v k) = dist w (u k) := by
        rw [← hgu, hisom]
      have htri := dist_triangle (g k • w) (v k) w
      rw [h1, dist_comm w (u k)] at htri
      linarith
    obtain ⟨K, hK⟩ := hdisc g htend
    exact (Classical.choose_spec (hex K)).2.2.2 (hK K le_rfl)
  refine ⟨hgen, ?_⟩
  intro E w
  let : MetricSpace E.X := E.instMetric
  let : Group E.G := E.instGroup
  let : MulAction E.G E.X := E.instAction
  exact hgen E.X E.G w E.isom_wp (fun g h => E.orbit_discrete g w w h)

theorem proof_lem_3_3_hysteresis (H : HysteresisCurveData) :
    1 + H.additions + H.removals ≤
      1 + H.N + Nat.floor (2 * (H.N : ℝ) * (H.L + 1) / H.c0) := by
  have hsum : H.c0 * ((H.additions : ℝ) + (H.removals : ℝ) - (H.N : ℝ)) ≤
      2 * (H.N : ℝ) * (H.L + 1) := by
    linarith [H.add_cost, H.rem_cost]
  have hdiv : (H.additions : ℝ) + (H.removals : ℝ) - (H.N : ℝ) ≤
      2 * (H.N : ℝ) * (H.L + 1) / H.c0 := by
    rw [le_div_iff₀ H.c0_pos]
    linarith
  by_cases hlt : H.additions + H.removals ≤ H.N
  · omega
  · push Not at hlt
    have hnat : ((H.additions + H.removals - H.N : ℕ) : ℝ) ≤
        2 * (H.N : ℝ) * (H.L + 1) / H.c0 := by
      rw [Nat.cast_sub (le_of_lt hlt), Nat.cast_add]
      exact hdiv
    have hfl : H.additions + H.removals - H.N ≤
        Nat.floor (2 * (H.N : ℝ) * (H.L + 1) / H.c0) :=
      Nat.le_floor hnat
    omega

theorem proof_lem_3_4_quotient_compact :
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
        (quotientDist T u v = 0 ↔ ∃ h : T, u = (h : E.G) • v)) := by
  have hgen : ∀ (X G : Type) [MetricSpace X] [Group G] [MulAction G X] (T : Subgroup G),
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ (g : ℕ → T) (q y : X),
        Filter.Tendsto (fun k => dist ((g k : G) • q) y) Filter.atTop (nhds 0) →
        ∃ K : ℕ, ∀ k ≥ K, (g k : G) • q = y) →
      ∀ u v z : X,
        0 ≤ quotientDist T u v ∧
        quotientDist T u v = quotientDist T v u ∧
        quotientDist T u z ≤ quotientDist T u v + quotientDist T v z ∧
        quotientDist T u v ≤ dist u v ∧
        (quotientDist T u v = 0 ↔ ∃ h : T, u = (h : G) • v) := by
    intro X G _ _ _ T hisom hdisc u v z
    have : Nonempty T := ⟨⟨1, T.one_mem⟩⟩
    have hbdd : ∀ a b : X, BddBelow (Set.range fun h : T => dist a ((h : G) • b)) := by
      intro a b
      refine ⟨0, ?_⟩
      rintro _ ⟨h, rfl⟩
      exact dist_nonneg
    have hnn : 0 ≤ quotientDist T u v := le_ciInf fun _ => dist_nonneg
    have hsym_le : ∀ a b : X, quotientDist T a b ≤ quotientDist T b a := by
      intro a b
      apply le_ciInf
      intro h
      have h1 : quotientDist T a b ≤ dist a (((h⁻¹ : T) : G) • b) :=
        ciInf_le (hbdd a b) h⁻¹
      have h2 : dist a (((h⁻¹ : T) : G) • b) = dist ((h : G) • a) b := by
        rw [← hisom (h : G) a (((h⁻¹ : T) : G) • b)]
        congr 1
        change (h : G) • ((h : G)⁻¹ • b) = b
        exact smul_inv_smul (h : G) b
      rw [h2, dist_comm] at h1
      exact h1
    have hsym : quotientDist T u v = quotientDist T v u :=
      le_antisymm (hsym_le u v) (hsym_le v u)
    have htri : quotientDist T u z ≤ quotientDist T u v + quotientDist T v z := by
      have hstep : ∀ h1 : T, quotientDist T u z - dist u ((h1 : G) • v) ≤ quotientDist T v z := by
        intro h1
        apply le_ciInf
        intro h2
        have hle : quotientDist T u z ≤ dist u (((h1 * h2 : T) : G) • z) :=
          ciInf_le (hbdd u z) (h1 * h2)
        have hmul : (((h1 * h2 : T) : G) • z) = (h1 : G) • ((h2 : G) • z) :=
          mul_smul (h1 : G) (h2 : G) z
        rw [hmul] at hle
        have hd := dist_triangle u ((h1 : G) • v) ((h1 : G) • ((h2 : G) • z))
        rw [hisom (h1 : G) v ((h2 : G) • z)] at hd
        linarith
      have hstep2 : quotientDist T u z - quotientDist T v z ≤ quotientDist T u v := by
        apply le_ciInf
        intro h
        linarith [hstep h]
      linarith
    have h1lip : quotientDist T u v ≤ dist u v := by
      calc quotientDist T u v
          ≤ dist u (((1 : T) : G) • v) := ciInf_le (hbdd u v) (1 : T)
        _ = dist u v := by simp
    have hdef : quotientDist T u v = 0 ↔ ∃ h : T, u = (h : G) • v := by
      constructor
      · intro hzero
        have hex : ∀ k : ℕ, ∃ h : T, dist ((h : G) • v) u < 1 / ((k : ℝ) + 1) := by
          intro k
          have hlt : quotientDist T u v < 1 / ((k : ℝ) + 1) := by
            rw [hzero]; positivity
          obtain ⟨h, hh⟩ := (ciInf_lt_iff (hbdd u v)).mp hlt
          exact ⟨h, by rwa [dist_comm]⟩
        let g : ℕ → T := fun k => Classical.choose (hex k)
        have htend : Filter.Tendsto (fun k => dist ((g k : G) • v) u) Filter.atTop (nhds 0) :=
          tendsto_zero_of_nonneg_of_le_tendsto_zero
            (fun _ => dist_nonneg)
            (fun k => le_of_lt (Classical.choose_spec (hex k)))
            tendsto_one_div_add_atTop_nhds_zero_nat
        obtain ⟨K, hK⟩ := hdisc g v u htend
        exact ⟨g K, (hK K le_rfl).symm⟩
      · rintro ⟨h, rfl⟩
        apply le_antisymm _ hnn
        calc quotientDist T ((h : G) • v) v
            ≤ dist ((h : G) • v) ((h : G) • v) := ciInf_le (hbdd _ _) h
          _ = 0 := dist_self _
    exact ⟨hnn, hsym, htri, h1lip, hdef⟩
  refine ⟨hgen, ?_⟩
  intro E T
  let : MetricSpace E.X := E.instMetric
  let : Group E.G := E.instGroup
  let : MulAction E.G E.X := E.instAction
  exact hgen E.X E.G T E.isom_wp (fun g q y h => E.orbit_discrete (fun k => (g k : E.G)) q y h)

theorem proof_lem_3_5_onesided
    {X : Type} (d : X → X → ℝ) (η : ℝ → X) (a b L : ℝ)
    (_hab : a ≤ b)
    (hself : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hcont : ∀ s ∈ Set.Icc a b, ContinuousOn (fun u => d (η s) (η u)) (Set.Icc s b))
    (hloc : ∀ t ∈ Set.Ico a b, ∃ h0 > 0, ∀ h, 0 < h → h ≤ min h0 (b - t) →
      d (η t) (η (t + h)) ≤ L * h) :
    ∀ s t, a ≤ s → s ≤ t → t ≤ b → d (η s) (η t) ≤ L * (t - s) := by
  intro s t has hst htb
  have hfor : ∀ ε > 0, d (η s) (η t) ≤ (L + ε) * (t - s) := by
    intro ε hε
    let f : ℝ → ℝ := fun u => d (η s) (η u) - (L + ε) * (u - s)
    let E : Set ℝ := Set.Icc s t ∩ f ⁻¹' Set.Iic 0
    have hsE : s ∈ E := by
      refine ⟨⟨le_rfl, hst⟩, ?_⟩
      change d (η s) (η s) - (L + ε) * (s - s) ≤ 0
      rw [hself]
      ring_nf
      exact le_rfl
    have hEne : E.Nonempty := ⟨s, hsE⟩
    have hEbdd : BddAbove E := ⟨t, fun u hu => hu.1.2⟩
    have hf_cont : ContinuousOn f (Set.Icc s t) := by
      have h1 : ContinuousOn (fun u => d (η s) (η u)) (Set.Icc s t) :=
        (hcont s ⟨has, le_trans hst htb⟩).mono (Set.Icc_subset_Icc_right htb)
      have h2 : ContinuousOn (fun u => (L + ε) * (u - s)) (Set.Icc s t) :=
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      exact h1.sub h2
    have hEclosed : IsClosed E :=
      hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set uStar := sSup E with huStar_def
    have huStar_mem : uStar ∈ E := hEclosed.csSup_mem hEne hEbdd
    have huStar_le : uStar ≤ t := csSup_le hEne (fun u hu => hu.1.2)
    have huStar_eq : uStar = t := by
      by_contra hne
      have hlt : uStar < t := lt_of_le_of_ne huStar_le hne
      have huStar_Ico : uStar ∈ Set.Ico a b :=
        ⟨le_trans has huStar_mem.1.1, lt_of_lt_of_le hlt htb⟩
      obtain ⟨h0, hh0_pos, hh0⟩ := hloc uStar huStar_Ico
      set h := min h0 (t - uStar) with hh_def
      have hh_pos : 0 < h := lt_min hh0_pos (sub_pos.mpr hlt)
      have hh_le : h ≤ min h0 (b - uStar) :=
        le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
      have hstep := hh0 h hh_pos hh_le
      have hmem : uStar + h ∈ E := by
        refine ⟨⟨by linarith [huStar_mem.1.1], by linarith [min_le_right h0 (t - uStar)]⟩, ?_⟩
        change d (η s) (η (uStar + h)) - (L + ε) * (uStar + h - s) ≤ 0
        have hprev : d (η s) (η uStar) ≤ (L + ε) * (uStar - s) := by
          have := huStar_mem.2
          change d (η s) (η uStar) - (L + ε) * (uStar - s) ≤ 0 at this
          linarith
        have htri' := htri (η s) (η uStar) (η (uStar + h))
        nlinarith
      have hle_sup : uStar + h ≤ uStar := le_csSup hEbdd hmem
      linarith
    rw [huStar_eq] at huStar_mem
    have hres := huStar_mem.2
    change d (η s) (η t) - (L + ε) * (t - s) ≤ 0 at hres
    linarith
  by_cases heq : s = t
  · subst heq
    rw [hself]
    ring_nf
    exact le_rfl
  · have hlt : s < t := lt_of_le_of_ne hst heq
    by_contra hgt
    push Not at hgt
    have hε : 0 < (d (η s) (η t) - L * (t - s)) / (2 * (t - s)) :=
      div_pos (sub_pos.mpr hgt) (by linarith)
    have hbound := hfor _ hε
    have hts : t - s ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have hcalc : (L + (d (η s) (η t) - L * (t - s)) / (2 * (t - s))) * (t - s) =
        (L * (t - s) + d (η s) (η t)) / 2 := by
      field_simp
      ring
    linarith

theorem proof_cor_3_6_interior_reduction
    {X : Type} [PseudoMetricSpace X] (de : AsymmetricMetric X)
    (γ : ℝ → X) (L K : ℝ) (_hL : 0 ≤ L) (_hK : 0 ≤ K)
    (hgeod : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → de.dist (γ s) (γ t) = t - s)
    (hbilip : ∀ s t, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L →
      dist (γ s) (γ t) ≤ K * de.dist (γ s) (γ t)) :
    (∀ s t, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L → dist (γ s) (γ t) ≤ K * |t - s|) ∧
    (∀ t h, 0 ≤ t → 0 < h → t + h ≤ L → de.dist (γ t) (γ (t + h)) / h = 1) := by
  constructor
  · intro s t hs hsL ht htL
    rcases le_total s t with hst | hts
    · have h1 := hbilip s t hs hsL ht htL
      rw [hgeod s t hs hst htL] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact h1
    · have h1 := hbilip t s ht htL hs hsL
      rw [dist_comm (γ t) (γ s), hgeod t s ht hts hsL] at h1
      have habs : |t - s| = s - t := by
        rw [abs_of_nonpos (sub_nonpos.mpr hts)]
        ring
      rw [habs]
      exact h1
  · intro t h ht hh hthL
    rw [hgeod t (t + h) ht (by linarith) hthL]
    have hne : h ≠ 0 := ne_of_gt hh
    field_simp
    ring

theorem proof_thm_1_3_existence (E : EquivariantAugSpace) :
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
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → E.de.dist (γ s) (γ t) = L * (t - s)) := by
  constructor
  · intro m g q y htend
    have hK : ∀ i : Fin m, ∃ K : ℕ, ∀ k ≥ K,
        @SMul.smul E.G E.X E.instAction.toSMul (g i k) (q i) = y i :=
      fun i => E.orbit_discrete (g i) (q i) (y i) (htend i)
    let K : Fin m → ℕ := fun i => Classical.choose (hK i)
    refine ⟨Finset.univ.sup K, fun i => ?_⟩
    exact Classical.choose_spec (hK i) (Finset.univ.sup K) (Finset.le_sup (f := K) (Finset.mem_univ i))
  · intro γ L _hL h01 hlip s t hs hst ht1
    have hle := hlip s t hs hst ht1
    have h0s := hlip 0 s le_rfl hs (le_trans hst ht1)
    have ht1' := hlip t 1 (le_trans hs hst) ht1 le_rfl
    have htri1 := E.de.dist_triangle (γ 0) (γ s) (γ 1)
    have htri2 := E.de.dist_triangle (γ s) (γ t) (γ 1)
    linarith

theorem proof_thm_1_1_convexity (E : EquivariantAugSpace) :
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
        @dist E.X E.instMetric.toDist (γL s) (γL t) ≤ K * |t - s|) := by
  let : MetricSpace E.X := E.instMetric
  intro γ L K P hL hK h01 hlip hbilip havoid
  dsimp only
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨?_, ?_, ?_⟩
    · intro u _ _
      simpa using havoid 0 le_rfl (by norm_num)
    · intro s t hs hst ht0
      have hs0 : s = 0 := le_antisymm (le_trans hst ht0) hs
      have ht0' : t = 0 := le_antisymm ht0 (le_trans hs hst)
      subst hs0; subst ht0'
      simpa using E.de.dist_self (γ 0)
    · intro s t hs hs0 ht ht0
      have hs' : s = 0 := le_antisymm hs0 hs
      have ht' : t = 0 := le_antisymm ht0 ht
      subst hs'; subst ht'
      simp
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hexact := (proof_thm_1_3_existence E).2 γ L hL h01 hlip
    have havoidL : ∀ u, 0 ≤ u → u ≤ L → ¬ P (if L = 0 then γ 0 else γ (u / L)) := by
      intro u hu huL
      simp only [hL0, ↓reduceIte]
      exact havoid (u / L) (div_nonneg hu (le_of_lt hLpos)) ((div_le_one hLpos).mpr huL)
    have hgeodL : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        E.de.dist (if L = 0 then γ 0 else γ (s / L)) (if L = 0 then γ 0 else γ (t / L)) = t - s := by
      intro s t hs hst htL
      simp only [hL0, ↓reduceIte]
      have hs0 : 0 ≤ s / L := div_nonneg hs (le_of_lt hLpos)
      have hst' : s / L ≤ t / L := div_le_div_of_nonneg_right hst (le_of_lt hLpos)
      have ht1 : t / L ≤ 1 := (div_le_one hLpos).mpr htL
      rw [hexact (s / L) (t / L) hs0 hst' ht1]
      field_simp
    have hbilipL : ∀ s t, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L →
        dist (if L = 0 then γ 0 else γ (s / L)) (if L = 0 then γ 0 else γ (t / L)) ≤
          K * E.de.dist (if L = 0 then γ 0 else γ (s / L)) (if L = 0 then γ 0 else γ (t / L)) := by
      intro s t hs hsL ht htL
      simp only [hL0, ↓reduceIte]
      have hs0 : 0 ≤ s / L := div_nonneg hs (le_of_lt hLpos)
      have hs1 : s / L ≤ 1 := (div_le_one hLpos).mpr hsL
      have ht0 : 0 ≤ t / L := div_nonneg ht (le_of_lt hLpos)
      have ht1 : t / L ≤ 1 := (div_le_one hLpos).mpr htL
      exact hbilip (t / L) ht0 ht1 (havoid (t / L) ht0 ht1) (s / L) hs0 hs1 (havoid (s / L) hs0 hs1)
    exact ⟨havoidL, hgeodL,
      (proof_cor_3_6_interior_reduction E.de (fun u => if L = 0 then γ 0 else γ (u / L))
        L K hL hK hgeodL hbilipL).1⟩

theorem proof_equivariantAugSpace_nonempty : Nonempty EquivariantAugSpace := by
  let instGrp : Group Unit := {
    mul := fun _ _ => ()
    one := ()
    inv := fun _ => ()
    mul_assoc := fun _ _ _ => rfl
    one_mul := fun _ => rfl
    mul_one := fun _ => rfl
    inv_mul_cancel := fun _ => rfl
  }
  let instAct : MulAction Unit Unit := {
    smul := fun _ _ => ()
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl
  }
  exact ⟨{
    X := Unit
    instMetric := inferInstance
    G := Unit
    instGroup := instGrp
    instAction := instAct
    isom_wp := fun _ _ _ => rfl
    de := {
      dist := fun _ _ => 0
      dist_nonneg := fun _ _ => le_rfl
      dist_self := fun _ => rfl
      dist_triangle := fun _ _ _ => by norm_num
    }
    isom_e := fun _ _ _ => rfl
    C1 := 1
    D1 := 1
    D2 := 0
    C1_pos := by norm_num
    D1_pos := by norm_num
    D2_nonneg := le_rfl
    coarse_upper := fun _ _ => by simp
    coarse_lower := fun _ _ => by simp
    quotient_lift := fun _ => ⟨id, (), fun _ => (), strictMono_id, by simp⟩
    fixed_base_conv := fun _ _ _ => by simp
    fixed_base_conv_rev := fun _ _ _ => by simp
    orbit_discrete := fun _ _ _ _ => ⟨0, fun _ _ => rfl⟩
  }⟩

theorem proof_hysteresisCurveData_nonempty : Nonempty HysteresisCurveData :=
  ⟨{
    N := 1
    N_pos := by norm_num
    L := 0
    L_nonneg := le_rfl
    c0 := 1
    c0_pos := by norm_num
    additions := 0
    removals := 0
    add_cost := by norm_num
    rem_cost := by norm_num
  }⟩

end Earthquake079A
