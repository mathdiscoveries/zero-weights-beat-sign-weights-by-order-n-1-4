/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Activations and variation

The fundamental theorem for absolutely continuous functions controls the
error after removing an affine part. The slope of a translated ReLU has
only one jump.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

/-- All translated ReLUs are admissible, and adding an arbitrary affine
function preserves admissibility. -/
theorem activation_rules :
    (∀ b : ℝ, IsAct (fun s => max 0 (s - b))) ∧
    ∀ g : ℝ → ℝ, IsAct g → ∀ a c : ℝ, IsAct (fun s => a + c * s + g s) := by
  constructor
  · intro b
    let h : ℝ → ℝ := fun x => if b < x then 1 else 0
    refine ⟨fun a c => ?_, h, ?_, ?_⟩
    · have hl : LipschitzWith 1 (fun s : ℝ => max 0 (s - b)) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        simp only [Real.dist_eq, NNReal.coe_one, one_mul]
        have hx := le_abs_self (x - y)
        have hy := neg_le_abs (x - y)
        rw [abs_le]
        simp only [max_def]
        split_ifs <;> constructor <;> linarith [abs_nonneg (x - y)]
      exact hl.lipschitzOnWith.absolutelyContinuousOnInterval
    · have hm : MonotoneOn h Set.univ := by
        intro x _ y _ hxy
        dsimp [h]
        split_ifs <;> first | norm_num1; done | linarith
      rw [eVariationOn.eq_biSup_inter_Icc]
      refine iSup_le fun p => iSup_le fun hp => ?_
      rw [hm.eVariationOn_eq hp.1 hp.2.1]
      dsimp [h]
      split_ifs <;> norm_num
    · have hne : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
      filter_upwards [hne] with x hx
      rcases hx.lt_or_gt with hl | hl
      · simp only [h, ite_eq_right (not_lt.mpr hl.le)]
        apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hl] with y hy using max_eq_left (sub_nonpos.mpr hy.le)
      · simp only [h, ite_eq_left hl]
        apply ((hasDerivAt_id' x).sub_const b).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hl] with y hy using max_eq_right (sub_nonneg.mpr hy.le)
  · rintro g ⟨ha, h, hv, hd⟩ a c
    refine ⟨fun x y => ?_, fun t => c + h t, ?_, ?_⟩
    · apply AbsolutelyContinuousOnInterval.fun_add _ (ha x y)
      exact ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    · simpa only [eVariationOn, edist_add_left] using hv
    · filter_upwards [hd] with t ht
      simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul c).const_add a).fun_add ht

/-- A common slope can be removed before testing against vectors
orthogonal to the affine features. -/
theorem IsAct.affine_error {g : ℝ → ℝ} (hg : IsAct g) :
    ∃ c : ℝ, ∀ t, |g t - g 0 - t * c| ≤ |t| := by
  obtain ⟨ha, h, hv, hd⟩ := hg
  refine ⟨h 0, fun t => ?_⟩
  have hi : ∀ᵐ x : ℝ, x ∈ Set.uIoc 0 t → ‖deriv g x - h 0‖ ≤ 1 := by
    filter_upwards [hd] with x hx
    intro _
    rw [hx.deriv, ← dist_eq_norm]
    have hb : BoundedVariationOn h Set.univ := (hv.trans_lt ENNReal.one_lt_top).ne
    exact (hb.dist_le (Set.mem_univ x) (Set.mem_univ 0)).trans
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hv)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const_ae hi
  rw [intervalIntegral.integral_sub (ha 0 t).intervalIntegrable_deriv intervalIntegrable_const,
    (ha 0 t).integral_deriv_eq_sub, intervalIntegral.integral_const] at he
  simpa using he

end ReluCube
