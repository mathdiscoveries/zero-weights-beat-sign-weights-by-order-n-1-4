/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Abel
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Limits

/-!
# The density on the decreasing branch of the profile

The Abel potential of the density majorizes the Gaussian. On and to
the right of the critical point the two sides agree.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Set
noncomputable section

/-- Density candidate obtained by cutting the negative derivative off at a. -/
def density (a : ℝ) := (Ioi a).indicator (fun t => -deriv M t / M a)

private theorem right_sign {a t : ℝ} (ha : deriv M a = 0) (ht : a < t) :
    deriv M t ≤ 0 := by
  have h := weighted_anti ht
  rw [weighted, weighted, ha, mul_zero] at h
  exact (neg_of_mul_neg_right h (Real.exp_pos _).le).le

theorem density_nonneg {a : ℝ} (ha : deriv M a = 0) (t : ℝ) : 0 ≤ density a t := by
  by_cases ht : a < t
  · rw [density, indicator_of_mem (mem_Ioi.mpr ht)]
    exact div_nonneg (neg_nonneg.mpr (right_sign ha ht)) (M_pos _).le
  rw [density, indicator_of_notMem (mt mem_Ioi.mp ht)]

theorem density_tail {a t : ℝ} (ha : deriv M a = 0) (ht : a ≤ t) :
    (∫ u in Ioi t, density a u) = M t / M a := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos' (a := t)
    (fun u _ => (M_differentiable u).hasDerivAt)
    (fun u hu => right_sign ha (ht.trans_lt hu)) M_decay
  rw [show (∫ u in Ioi t, density a u) = ∫ u in Ioi t, -deriv M u / M a from
    setIntegral_congr_fun measurableSet_Ioi fun u hu =>
      indicator_of_mem (mem_Ioi.mpr (ht.trans_lt hu)) _,
    integral_div, integral_neg, h, zero_sub, neg_neg]

theorem density_total {a : ℝ} (ha : deriv M a = 0) : (∫ u, density a u) = 1 := by
  have h := density_tail ha le_rfl
  rw [div_self (M_pos a).ne'] at h
  rw [← h]
  unfold density
  rw [integral_indicator measurableSet_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => (indicator_of_mem hu (fun t => -deriv M t / M a)).symm

theorem density_abel {a : ℝ} (ha : deriv M a = 0) (x : ℝ) :
    let V := ∫ s in Ioi (0:ℝ), s^(-(1/2):ℝ) * density a (x+s)
    Real.pi * Real.exp (-2*x^2) / M a ≤ V ∧
      (a ≤ x → V = Real.pi * Real.exp (-2*x^2) / M a) := by
  let f := fun s : ℝ => s^(-(1/2):ℝ) * (-deriv M (x+s))
  let J := {s : ℝ | a < x+s}
  have hm : MeasurableSet J := measurableSet_lt measurable_const (by fun_prop)
  have hi : IntegrableOn f (Ioi 0) := by
    by_contra hn
    have h := abel x
    change (∫ s in Ioi 0, f s) = _ at h
    rw [integral_undef hn] at h
    exact (mul_pos Real.pi_pos (Real.exp_pos _)).ne h
  have he (s : ℝ) : s^(-(1/2):ℝ) * density a (x+s) = J.indicator f s / M a := by
    by_cases hs : a < x+s
    · rw [density, indicator_of_mem (mem_Ioi.mpr hs), indicator_of_mem (show s ∈ J from hs)]
      exact (mul_div_assoc _ _ _).symm
    rw [density, indicator_of_notMem (mt mem_Ioi.mp hs), indicator_of_notMem (show s ∉ J from hs)]
    simp
  dsimp only
  simp_rw [he]
  rw [integral_div, ← abel]
  constructor
  · apply div_le_div_of_nonneg_right _ (M_pos a).le
    refine integral_mono_ae hi (hi.indicator hm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    by_cases h : s ∈ J
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    have hl : x+s ≤ a := le_of_not_gt h
    have hp := weighted_anti.antitone hl
    rw [weighted, weighted, ha, mul_zero] at hp
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (le_of_lt hs) _)
      (neg_nonpos.mpr (nonneg_of_mul_nonneg_right hp (Real.exp_pos _)))
  · intro hx
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs =>
      indicator_of_mem (show s ∈ J from hx.trans_lt (lt_add_of_pos_right x hs)) _

end
end ReluCube
