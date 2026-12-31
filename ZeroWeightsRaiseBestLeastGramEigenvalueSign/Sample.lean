/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Profile
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Profile evaluation by substitution and truncation

The substitution s = u² removes the endpoint singularity from the
profile and its derivative. Beyond u = 2 an exponential majorant
controls both tails at the chosen argument.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


namespace Sample

noncomputable section

/-- Left endpoint of the proposed interval for the peak. -/
def b : ℝ := -0.382476

/-- Integrands after the change of variable, for powers zero and one. -/
def F (e : ℕ) (u : ℝ) := 2 * (b + u^2)^e * Real.exp (-2*(b + u^2)^2)

theorem profile : M b = ∫ u in Set.Ioi (0:ℝ), F 0 u := by
  unfold M
  rw [← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  have h : (u ^ (2:ℝ)) ^ (-(1/2):ℝ) = u⁻¹ := by
    rw [← Real.rpow_mul hu'.le]
    norm_num
    exact Real.rpow_neg_one _
  rw [smul_eq_mul, h]
  norm_num [F, Real.rpow_two]
  field_simp

theorem slope : deriv M b = -4 * ∫ u in Set.Ioi (0:ℝ), F 1 u := by
  change deriv (moment (-(1/2))) b = _
  rw [(moment_derivative (a := -(1/2)) (by norm_num) b).2.deriv,
    ← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  have h : (u ^ (2:ℝ)) ^ (-(1/2):ℝ) = u⁻¹ := by
    rw [← Real.rpow_mul hu'.le]
    norm_num
    exact Real.rpow_neg_one _
  unfold momentDiff momentFn
  rw [smul_eq_mul, h]
  norm_num [F, Real.rpow_two]
  field_simp

theorem envelope {e : ℕ} (he : e ≤ 1) {u : ℝ} (hu : 2 < u) :
    ‖F e u‖ ≤ 2 * Real.exp (-20) * Real.exp (-u) := by
  let x := b + u^2
  have hx : 3.61 ≤ x := by unfold x b; nlinarith
  have hp : 0 < x := by linarith
  have h1 : x^e ≤ Real.exp x := by
    have h := Real.add_one_le_exp x
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl <;> norm_num <;> linarith
  have h2 : x + -2*x^2 ≤ -20 + -u := by
    have hx' : u + 1.61 ≤ x := by unfold x b; nlinarith
    nlinarith [sq_nonneg (x - 3.61)]
  change ‖2 * x^e * Real.exp (-2*x^2)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr h2

theorem tail {e : ℕ} (he : e ≤ 1) :
    |(∫ u in Set.Ioi (0:ℝ), F e u) - ∫ u in (0:ℝ)..2, F e u| ≤ 0.000000001 := by
  have hi := (integrableOn_exp_neg_Ioi 2).const_mul (2 * Real.exp (-20))
  have hc : Continuous (F e) := by unfold F; fun_prop
  have hm : ∀ᵐ u ∂volume.restrict (Set.Ioi (2:ℝ)),
      ‖F e u‖ ≤ 2 * Real.exp (-20) * Real.exp (-u) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hu => envelope he hu
  have hf : IntegrableOn (F e) (Set.Ioi 2) :=
    hi.mono' hc.aestronglyMeasurable hm
  rw [← intervalIntegral.integral_interval_add_Ioi' (hc.intervalIntegrable 0 2) hf,
    add_sub_cancel_left, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hi hm).trans
  rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← Real.exp_add,
    show (-20:ℝ) + -2 = -(22 * 1) by norm_num, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  have h : (2.7:ℝ)^22 ≤ Real.exp (22 * 1) := by
    have hh := Real.exp_nat_mul 1 22
    norm_num only [Nat.cast_ofNat] at hh
    rw [mul_one, hh]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  linarith

end
end Sample
end ReluCube
