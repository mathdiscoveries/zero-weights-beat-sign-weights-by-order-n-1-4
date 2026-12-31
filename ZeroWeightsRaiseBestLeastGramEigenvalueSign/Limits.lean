/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Definitions
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Consequences of the scaled limits and the strict tail formula

The ratio uses only the two scalar limits. For concentration the right
tail of the profile can be bounded directly by a Gaussian.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


theorem ratio_of_limits (C : ℝ)
    (hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) * U n {-1, 0, 1}) atTop (𝓝 C))
    (hS : Tendsto (fun n : ℕ => (n : ℝ) * U n {-1, 1}) atTop (𝓝 (2 / Real.pi))) :
    Tendsto (fun n : ℕ => (U n {-1, 0, 1} / U n {-1, 1}) / (n : ℝ) ^ (1 / 4 : ℝ))
        atTop (𝓝 (Real.pi * C / 2)) := by
  rw [show Real.pi * C / 2 = C / (2 / Real.pi) by rw [div_div_eq_mul_div]; ring]
  apply (hT.div hS (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = n := by
    rw [← Real.rpow_add hp]
    norm_num
  simp only [Pi.div_apply, div_eq_mul_inv, _root_.mul_inv_rev]
  have hx : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ)⁻¹ = ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    field_simp
    exact he
  simp only [div_eq_mul_inv] at hx
  rw [← hx]
  ring

theorem M_nonneg (t : ℝ) : 0 ≤ M t := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le

theorem M_decay : Tendsto M atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-2 * t ^ 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (-b)] with t ht hb
    nlinarith
  have hh := he.mul_const (M 0)
  rw [zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall M_nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  by_cases h : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * Real.exp (-2 * (t + s) ^ 2))
      (Set.Ioi 0)
  · have hi := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) two_pos
      (show (-1 : ℝ) < -(1 / 2) by norm_num)
    unfold M
    simp only [zero_add]
    rw [← integral_const_mul]
    apply setIntegral_mono_on h (hi.const_mul _) measurableSet_Ioi
    intro s hs
    rw [mul_left_comm (Real.exp _), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hs) _)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (show 0 ≤ s from le_of_lt hs)])
  · have hz : M t = 0 := integral_undef h
    rw [hz]
    exact mul_nonneg (Real.exp_pos _).le (M_nonneg 0)

theorem Layer.nnz_measurable {n : ℕ} {A : Set ℝ} (ν : Layer n A) : Measurable ν.nnz := by
  classical
  have he : ν.nnz = fun ω => ∑ i, if ν.w ω i ≠ 0 then (1 : ℝ) else 0 := by
    funext ω
    have hs : {i | ν.w ω i ≠ 0} = (↑(Finset.univ.filter (fun i => ν.w ω i ≠ 0)) : Set (Fin n)) :=
      by ext; simp
    rw [Layer.nnz, hs, Set.ncard_coe_finset, ← Finset.sum_filter]
    simp
  rw [he]
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).comp ν.w_meas)
    measurable_const).compl measurable_const measurable_const

/-- The concentration conclusion uses only two fixed thresholds at a time. -/
theorem concentration_of_tails (ν : (n : ℕ) → Layer n {-1,0,1})
    (a : ℝ) (ha : M a ≠ 0)
    (h : ∀ t, a ≤ t →
      Tendsto (fun n : ℕ => (ν n).P.real
        {ω | t < ((ν n).nnz ω - (n : ℝ) / 2) / Real.sqrt (n : ℝ)})
        atTop (𝓝 (M t / M a))) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ν n).P.real {ω | ε < |(ν n).nnz ω / (n : ℝ) - 1 / 2|})
      atTop (𝓝 0) := by
  let A := fun n (t : ℝ) => {ω | t < ((ν n).nnz ω - (n : ℝ) / 2) / Real.sqrt (n : ℝ)}
  have hm (n) : MeasurableSet (A n a) :=
    measurableSet_lt measurable_const
      (((ν n).nnz_measurable.sub_const _).div_const _)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hM := M_decay.div_const (M a)
  rw [zero_div] at hM
  obtain ⟨b, hab, hb⟩ := ((eventually_ge_atTop a).and
    (hM.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have h1 := h a le_rfl
  rw [div_self ha] at h1
  have h2 := h b hab
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hs.eventually (eventually_ge_atTop (-a / ε)),
    hs.eventually (eventually_ge_atTop (b / ε)),
    h1.eventually (lt_mem_nhds (show 1 - δ/2 < 1 by linarith)),
    h2.eventually (gt_mem_nhds hb)] with n hn hna hnb hla hlb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr := Real.sqrt_pos.2 hn'
  have hin : {ω | ε < |(ν n).nnz ω / (n : ℝ) - 1 / 2|} ⊆ (A n a)ᶜ ∪ A n b := by
    intro ω hω
    change ε < |(ν n).nnz ω / (n : ℝ) - 1 / 2| at hω
    have he : ((ν n).nnz ω - (n : ℝ) / 2) / Real.sqrt (n : ℝ) =
        ((ν n).nnz ω / (n : ℝ) - 1 / 2) * Real.sqrt (n : ℝ) := by
      rw [div_eq_iff hr.ne', mul_assoc, Real.mul_self_sqrt hn'.le]
      field_simp
    simp only [A, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, he]
    rcases lt_abs.mp hω with hω|hω
    · exact Or.inr (((div_le_iff₀ hε).mp hnb).trans_lt
        (by rw [mul_comm]; exact mul_lt_mul_of_pos_right hω hr))
    · left
      have := mul_lt_mul_of_pos_right hω hr
      nlinarith [(div_le_iff₀ hε).mp hna]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono hin).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  rw [probReal_compl_eq_one_sub (hm n)]
  change 1 - δ/2 < (ν n).P.real (A n a) at hla
  change (ν n).P.real (A n b) < δ/2 at hlb
  linarith

end ReluCube
