/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Definitions
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith

/-!
# Positive Gaussian moments and differentiation under the integral

On a bounded parameter interval a single integrable function controls
the derivative of each shifted Gaussian moment of order greater than −1.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


noncomputable section

/-- Integrand of the moment of order a, with translation t. -/
def momentFn (a t s : ℝ) : ℝ := s ^ a * Real.exp (-2 * (t+s)^2)

/-- Partial derivative in the translation parameter. -/
def momentDiff (a t s : ℝ) : ℝ := -4 * (t+s) * momentFn a t s

/-- The moment of order a over the positive half-line. -/
def moment (a t : ℝ) : ℝ := ∫ s in Set.Ioi (0 : ℝ), momentFn a t s

private def envelope (a R s : ℝ) := Real.exp R * (s ^ a * Real.exp (-(1/2) * s^2))

private theorem envelope_int {a : ℝ} (ha : -1 < a) (R : ℝ) :
    IntegrableOn (envelope a R) (Set.Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq one_half_pos ha).const_mul _

private theorem envelope_bound (a t s R : ℝ) (hs : 0 < s) (ht : t ^ 2 ≤ R) :
    |momentFn a t s| ≤ envelope a R s ∧ |momentDiff a t s| ≤ 4 * envelope a R s := by
  have hp := Real.rpow_pos_of_pos hs a
  have hm : 0 < momentFn a t s := mul_pos hp (Real.exp_pos _)
  have hG : -(t+s)^2 ≤ R + -(1/2) * s^2 := by nlinarith [sq_nonneg (2*t+s)]
  have h1 : |t+s| ≤ Real.exp ((t+s)^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (|t+s| - 1), sq_abs (t+s)]
  rw [momentDiff, abs_mul, abs_mul, abs_of_pos hm, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4)]
  unfold envelope momentFn
  rw [mul_left_comm (Real.exp R), ← Real.exp_add]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hp.le
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t+s)])
  · rw [mul_assoc 4, mul_left_comm |t+s|]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

theorem moment_int {a : ℝ} (ha : -1 < a) (t : ℝ) :
    IntegrableOn (momentFn a t) (Set.Ioi 0) := by
  apply Integrable.mono' (envelope_int ha (t^2))
  · unfold momentFn
    exact (show Measurable (fun s : ℝ => s ^ a * Real.exp (-2 * (t+s)^2)) by
      fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs]
  exact (envelope_bound a t s _ hs le_rfl).1

theorem M_pos (t : ℝ) : 0 < M t := by
  have hi := moment_int (a := -(1/2)) (by norm_num) t
  have hp : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < momentFn (-(1/2)) t s :=
    fun _ hs => mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (hp s hs).le
  · have hvol : 0 < volume (Set.Ioi (0 : ℝ)) := by
      rw [Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    exact hvol.trans_le (measure_mono fun s hs => ⟨(hp s hs).ne', hs⟩)

theorem moment_derivative {a : ℝ} (ha : -1 < a) (t : ℝ) :
    IntegrableOn (momentDiff a t) (Set.Ioi 0) ∧
    HasDerivAt (moment a) (∫ s in Set.Ioi (0 : ℝ), momentDiff a t s) t := by
  let R := t^2 + 1
  have hR : {x : ℝ | x ^ 2 < R} ∈ 𝓝 t :=
    (continuousAt_id.pow 2).preimage_mem_nhds (gt_mem_nhds (by unfold R; simp))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := momentFn a) (F' := momentDiff a) hR
    (Eventually.of_forall fun x => (moment_int ha x).aestronglyMeasurable)
    (moment_int ha t) ?_ ?_ ((envelope_int ha R).const_mul 4) ?_
  · apply Measurable.aestronglyMeasurable
    unfold momentDiff momentFn
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro x hx
    rw [Real.norm_eq_abs]
    exact (envelope_bound a x s R hs (le_of_lt hx)).2
  · apply Eventually.of_forall
    intro s x _
    have hx := ((((hasDerivAt_id' x).add_const s).pow 2).const_mul (-2 : ℝ)).exp
    unfold momentDiff momentFn
    convert hx.const_mul (s ^ a) using 1
    simp
    ring

theorem M_differentiable : Differentiable ℝ M :=
  fun t => (moment_derivative (a := -(1/2)) (by norm_num) t).2.differentiableAt

/-- Split the first moment out of the integrand after differentiating. -/
theorem M_deriv (t : ℝ) : deriv M t = -4 * (t * M t + moment (1/2) t) := by
  change deriv (moment (-(1/2))) t = _
  rw [(moment_derivative (a := -(1/2)) (by norm_num) t).2.deriv]
  have hi := (moment_int (a := -(1/2)) (by norm_num) t).const_mul t
  have hj := moment_int (a := 1/2) (by norm_num) t
  change _ = -4 * (t * moment (-(1/2)) t + moment (1/2) t)
  unfold moment
  rw [← integral_const_mul, ← integral_add hi hj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have he : s ^ (1/2 : ℝ) = s ^ (-(1/2) : ℝ) * s := by
    rw [← Real.rpow_add_one (ne_of_gt (show 0 < s from hs))]
    norm_num
  unfold momentDiff
  simp only [momentFn, he]
  ring

theorem momentFn_decay (a t : ℝ) : Tendsto (momentFn a t) atTop (𝓝 0) := by
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg one_half_pos a).tendsto_zero_of_tendsto
    (Real.tendsto_exp_atBot.comp <| tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr one_half_pos))
  have hu := h.const_mul (Real.exp (t^2))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact (le_abs_self _).trans (envelope_bound a t s _ hs le_rfl).1

end
end ReluCube
