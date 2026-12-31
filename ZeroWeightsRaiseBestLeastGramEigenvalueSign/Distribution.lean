/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Limits
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Peak
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The probability law defined by the profile

A Stieltjes measure realizes the proposed tails. Convergence on the
half-open intervals suffices for convergence in distribution.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Set

theorem profile_law {a : ℝ} (ha : deriv M a = 0) :
    ∃ Q : ProbabilityMeasure ℝ, (Q : Measure ℝ) (Ioi a) = 1 ∧
      ∀ t, a ≤ t → (Q : Measure ℝ).real (Ioi t) = M t / M a := by
  have hm : StrictAntiOn M (Ici a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) M_differentiable.continuous.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hp := weighted_anti (show a < x from hx)
    rw [show weighted a = 0 by simp [weighted, ha]] at hp
    exact neg_of_mul_neg_right hp (Real.exp_pos _).le
  let F : StieltjesFunction ℝ := {
    toFun := fun t => -(M (max a t) / M a)
    mono' := fun x y h => neg_le_neg (div_le_div_of_nonneg_right
      (hm.antitoneOn (le_max_left a x) (le_max_left a y) (max_le_max_left _ h)) (M_pos a).le)
    right_continuous' := fun t => ((M_differentiable.continuous.comp
      (continuous_const.max continuous_id)).div_const (M a)).neg.continuousWithinAt }
  have hbot : Tendsto F atBot (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot a] with t ht
    change -1 = -(M (max a t) / M a)
    rw [max_eq_left ht, div_self (M_pos a).ne']
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := (M_decay.div_const (M a)).neg
    rw [zero_div, neg_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop a] with t ht
    change -(M t / M a) = -(M (max a t) / M a)
    rw [max_eq_right ht]
  refine ⟨⟨F.measure, ⟨by rw [F.measure_univ hbot htop]; norm_num⟩⟩, ?_, ?_⟩
  · change F.measure (Ioi a) = 1
    rw [F.measure_Ioi htop]
    simp [F, div_self (M_pos a).ne']
  · intro t ht
    change (F.measure (Ioi t)).toReal = _
    rw [F.measure_Ioi htop]
    simp [F, max_eq_right ht, ENNReal.toReal_ofReal (div_nonneg (M_pos t).le (M_pos a).le)]

theorem weak_of_tails (μ : ℕ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (h : ∀ t, Tendsto (fun n => (μ n : Measure ℝ).real (Ioi t)) atTop
      (𝓝 ((Q : Measure ℝ).real (Ioi t)))) : Tendsto μ atTop (𝓝 Q) := by
  apply (isPiSystem_Ioc (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨x,y,_,rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    exact ⟨Ioc a c, ⟨a,c,ha.trans hc,rfl⟩, Ioc_mem_nhds ha hc,
      fun z hz => hs ⟨hz.1,hz.2.trans_lt hcb⟩⟩
  · rintro _ ⟨x,y,hxy,rfl⟩
    have he (P : ProbabilityMeasure ℝ) : (P : Measure ℝ).real (Ioi x) -
        (P : Measure ℝ).real (Ioi y) = (P : Measure ℝ).real (Ioc x y) := by
      rw [← measureReal_sdiff (Ioi_subset_Ioi (show x ≤ y from le_of_lt hxy)) measurableSet_Ioi]
      congr 1
      ext z
      simp
    have ht := (h x).sub (h y)
    simp_rw [he] at ht
    simpa using ht

theorem distribution_of_tails {a : ℝ} (Q : ProbabilityMeasure ℝ)
    (hQ : ∀ t, a ≤ t → (Q : Measure ℝ).real (Ioi t) = M t / M a)
    (ν : (n : ℕ) → Layer n {-1, 0, 1})
    (h : ∀ t, a ≤ t →
      Tendsto (fun n : ℕ => (ν n).P.real
        {ω | t < ((ν n).nnz ω - (n : ℝ) / 2) / Real.sqrt (n : ℝ)})
        atTop (𝓝 (M t / M a))) :
    TendstoInDistribution (Ω := fun n => (ν n).Ω) (m := fun n => (ν n).mΩ)
      (fun n ω => ((ν n).nnz ω - (n : ℝ) / 2) / Real.sqrt (n : ℝ))
      atTop (id : ℝ → ℝ) (fun n => (ν n).P) (Q : Measure ℝ) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (ν n).P.real {ω | ε < |(ν n).nnz ω / (n : ℝ) - 1 / 2|})
        atTop (𝓝 0) := by
  let X := fun n ω => ((ν n).nnz ω - (n : ℝ) / 2) / Real.sqrt (n : ℝ)
  have hm (n) : Measurable (X n) := ((ν n).nnz_measurable.sub_const _).div_const _
  refine ⟨⟨fun n => (hm n).aemeasurable, measurable_id.aemeasurable, ?_⟩,
    concentration_of_tails ν a (M_pos a).ne' h⟩
  apply weak_of_tails
  intro t
  change Tendsto (fun n => ((ν n).P.map (X n)).real (Ioi t)) atTop
    (𝓝 (((Q : Measure ℝ).map id).real (Ioi t)))
  simp_rw [map_measureReal_apply (hm _) measurableSet_Ioi, Measure.map_id]
  rcases le_total a t with ht|ht
  · rw [hQ t ht]
    exact h t ht
  have h1 := h a le_rfl
  rw [div_self (M_pos a).ne'] at h1
  have hu {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) :
      μ.real s ≤ 1 := (measureReal_mono (μ := μ) (subset_univ s)).trans_eq probReal_univ
  have he : (Q : Measure ℝ).real (Ioi t) = 1 := by
    apply le_antisymm (hu _ _)
    rw [← div_self (M_pos a).ne', ← hQ a le_rfl]
    exact measureReal_mono (Ioi_subset_Ioi ht)
  rw [he]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => measureReal_mono (preimage_mono (Ioi_subset_Ioi ht))) (fun n => hu _ _)

end ReluCube
