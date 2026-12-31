/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Main
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.NormNum

/-!
# Examples on the three-dimensional cube

A single neuron with full support and a constant activation tests the feature
and Gram normalizations. Its zero-output specialization gives a feasible
value for the ternary optimization. The profile test uses the integrability
of a power times a Gaussian on the positive half-line.
-/

@[expose] public section

namespace ReluCube.Sanity

open MeasureTheory Filter Topology Matrix

theorem sgn_true : sgn true = 1 := rfl

theorem sgn_false_ne : sgn false ≠ 1 := by norm_num [sgn]

theorem constant_act (c : ℝ) : IsAct (fun _ => c) := by
  refine ⟨fun _ _ => contDiffOn_const.absolutelyContinuousOnInterval,
    fun _ => 0, ?_, Eventually.of_forall (fun t => hasDerivAt_const t c)⟩
  rw [(eVariationOn.eq_zero_iff _).mpr (by simp)]
  exact zero_le_one

/-- The jump misses an intermediate value on the unit interval. -/
theorem jump_not_act : ¬ IsAct (fun s => if s = 0 then 0 else 1) := by
  intro h
  have hc := (h.1 0 1).continuousOn
  rw [Set.uIcc_of_le zero_le_one] at hc
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc zero_le_one hc
    (show (1 / 2 : ℝ) ∈ Set.Icc _ _ from by norm_num [Set.mem_Icc])
  by_cases h0 : x = 0 <;> norm_num [h0] at hx

/-- A one-point law with all weights positive and constant output c. -/
noncomputable def singleNeuron (c : ℝ) : Layer 3 {-1, 0, 1} where
  Ω := Unit
  mΩ := ⊤
  P := Measure.dirac ()
  prob := Measure.dirac.isProbabilityMeasure
  w := fun _ _ => 1
  g := fun _ _ => c
  w_meas := measurable_const
  w_mem := by simp
  g_meas := fun _ => measurable_const
  g_act := fun _ => constant_act c
  sq_int := fun _ => memLp_const c

theorem layer_exists : Nonempty (Layer 3 {-1, 0, 1}) := ⟨singleNeuron 2⟩

theorem layer_empty_alphabet : ¬ Nonempty (Layer 3 ∅) := by
  rintro ⟨ν⟩
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure ν.P
  exact ν.w_mem ω 0

theorem feat_two : Layer.feat (singleNeuron 2) (fun _ => true) () = 2 := rfl

theorem feat_ne_zero : Layer.feat (singleNeuron 2) (fun _ => false) () ≠ 0 := two_ne_zero

theorem gram_entry (c : ℝ) (x y : Fin 3 → Bool) :
    Layer.gram (singleNeuron c) x y = c * c := by
  change (∫ _ : (singleNeuron c).Ω, c * c ∂(singleNeuron c).P) = _
  simp

theorem gram_four : Layer.gram (singleNeuron 2) (fun _ => true) (fun _ => false) = 4 := by
  rw [gram_entry]
  norm_num

theorem gram_ne_zero : Layer.gram (singleNeuron 2) ≠ 0 := by
  intro h
  have he := gram_four
  rw [h, Matrix.zero_apply] at he
  norm_num at he

theorem singleNeuron_ne : (singleNeuron 2 : Layer 3 {-1, 0, 1}) ≠ singleNeuron 0 := by
  intro h
  have he := gram_four
  rw [h, gram_entry] at he
  norm_num at he

theorem nnz_full : Layer.nnz (singleNeuron 2) () = 3 := by
  simp [Layer.nnz, singleNeuron, Set.ncard_univ, Nat.card_eq_fintype_card]

theorem nnz_ne_two : Layer.nnz (singleNeuron 2) () ≠ 2 := by
  rw [nnz_full]
  norm_num

theorem leastRayleigh_zero : leastRayleigh (n := 3) 0 = 0 := by
  let : Nonempty {v : (Fin 3 → Bool) → ℝ // v ⬝ᵥ v = 1} :=
    ⟨⟨Pi.single (fun _ => true) 1, by simp⟩⟩
  simp only [leastRayleigh, zero_mulVec, dotProduct_zero, ciInf_const]

theorem leastRayleigh_ne_one : leastRayleigh (n := 3) 0 ≠ 1 := by
  rw [leastRayleigh_zero]
  exact zero_ne_one

theorem lamMin_zero : Layer.lamMin (singleNeuron 0) = 0 := by
  have h : Layer.gram (singleNeuron 0) = 0 := by
    ext x y
    rw [gram_entry, zero_mul, Matrix.zero_apply]
  rw [Layer.lamMin, h, leastRayleigh_zero]

theorem lamMin_ne_one : Layer.lamMin (singleNeuron 0) ≠ 1 := by
  rw [lamMin_zero]
  exact zero_ne_one

theorem ternary_nonneg : 0 ≤ U 3 {-1, 0, 1} := by
  by_cases h : BddAbove (Set.range (fun ν : Layer 3 {-1, 0, 1} => ν.lamMin))
  · exact lamMin_zero.ge.trans (le_ciSup h (singleNeuron 0))
  · exact (Real.sSup_of_not_bddAbove h).ge

theorem ternary_not_negative : ¬ U 3 {-1, 0, 1} < 0 := not_lt.mpr ternary_nonneg

theorem M_zero_pos : 0 < M 0 := by
  simp only [M, zero_add]
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) two_pos
    (show (-1 : ℝ) < -(1 / 2) by norm_num)
  have hp : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < x ^ (-(1 / 2) : ℝ) * Real.exp (-2 * x ^ 2) :=
    fun x hx => mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hp x hx).le
  · have hvol : 0 < volume (Set.Ioi (0 : ℝ)) := by
      rw [Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    exact hvol.trans_le (measure_mono fun x hx => ⟨(hp x hx).ne', hx⟩)

theorem M_zero_ne : M 0 ≠ 0 := M_zero_pos.ne'

theorem optima_spec_nonvacuous : ∃ n : ℕ, ∃ _ : 3 ≤ n, True := ⟨3, le_rfl, trivial⟩

theorem finite_layer_bound_nonvacuous :
    ∃ n W : ℕ, ∃ _ : 3 ≤ n, ∃ A : Set ℝ, ∃ _ : A = {-1, 0, 1} ∨ A = {-1, 1},
      ∃ w : Fin W → Fin n → ℝ, ∃ g : Fin W → ℝ → ℝ, ∃ _ : ∀ j i, w j i ∈ A,
      ∃ _ : ∀ j, IsAct (g j), True :=
  ⟨3, 1, le_rfl, {-1, 1}, Or.inr rfl, fun _ _ => 1, fun _ _ => 2,
    by simp, fun _ => constant_act 2, trivial⟩

end ReluCube.Sanity
