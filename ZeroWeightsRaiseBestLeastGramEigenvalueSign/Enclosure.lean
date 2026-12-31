/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Peak
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Propagation of pointwise enclosures to the maximum

The decreasing weighted derivative controls the distance from a sample
point to the maximum as well as the possible gain in height.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


theorem peak_enclosure {a : ℝ} (ha : deriv M a = 0)
    (hl : 1.809917 < M (-0.382476)) (hu : M (-0.382476) < 1.8099179)
    (hd : 0 < deriv M (-0.382476)) (he : deriv M (-0.382476) < 0.0000022) :
    -0.382476 < a ∧ a < -0.382475 ∧ 1.809917 < M a ∧ M a < 1.809918 := by
  let b : ℝ := -0.382476
  have hw : weighted a = 0 := by simp [weighted, ha]
  have hw' : 0 < weighted b := mul_pos (Real.exp_pos _) hd
  have hba : b < a := lt_of_not_ge fun h =>
    hw'.not_ge ((weighted_anti.antitone h).trans_eq hw)
  have hex : Real.exp (2*b^2) ≤ 1.5 := by
    have h := Real.add_one_le_exp (-(2*b^2))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    unfold b at h ⊢
    linarith [Real.exp_pos (2*(-0.382476)^2)]
  have hw2 : weighted b < 0.0000033 :=
    (mul_lt_mul_of_pos_left he (Real.exp_pos _)).trans_le (by
      change Real.exp (2*b^2) * 0.0000022 ≤ _
      linarith)
  have hm : StrictMonoOn M (Set.Iic a) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) M_differentiable.continuous.continuousOn
    intro x hx
    rw [interior_Iic] at hx
    have hp : 0 < weighted x := hw ▸ weighted_anti (show x < a from hx)
    exact pos_of_mul_pos_right hp (Real.exp_pos _).le
  have hc : Differentiable ℝ weighted := fun t => (weighted_deriv t).differentiableAt
  obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_slope weighted hba hc.continuous.continuousOn
    hc.differentiableOn
  rw [(weighted_deriv x).deriv, hw, eq_div_iff (sub_pos.mpr hba).ne'] at hx'
  have hmx := hm (show b ∈ Set.Iic a from hba.le) (show x ∈ Set.Iic a from hx.2.le) hx.1
  have h1 : 1 ≤ Real.exp (2*x^2) := Real.one_le_exp (by positivity)
  change 1.809917 < M b at hl
  change M b < 1.8099179 at hu
  have hder : -2 * Real.exp (2*x^2) * M x ≤ -3.6 :=
    by
      have hlx : 1.8 ≤ Real.exp (2*x^2) * M x :=
        ((show (1.8:ℝ) ≤ 1.809917 by norm_num).trans (hl.trans hmx).le).trans
          (le_mul_of_one_le_left (M_pos x).le h1)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonpos_left hlx (by norm_num : (-2:ℝ) ≤ 0)).trans (by norm_num)
  have hr : a - b < 0.000001 := by
    have hh := mul_le_mul_of_nonneg_right hder (sub_nonneg.mpr hba.le)
    rw [hx'] at hh
    by_contra! h
    have hq := hh.trans (mul_le_mul_of_nonpos_left h (by norm_num))
    linarith only [hw2,hq]
  refine ⟨hba, by unfold b at hr; linarith,
    hl.trans (hm (show b ∈ Set.Iic a from hba.le) le_rfl hba), ?_⟩
  obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_slope M hba M_differentiable.continuous.continuousOn
    M_differentiable.differentiableOn
  have hdy : 0 < deriv M y := pos_of_mul_pos_right
    (show 0 < weighted y from hw ▸ weighted_anti hy.2) (Real.exp_pos _).le
  have hl' : deriv M y ≤ weighted y :=
    le_mul_of_one_le_left hdy.le (Real.one_le_exp (by positivity))
  have hdy' := (hl'.trans_lt (weighted_anti hy.1)).trans hw2
  rw [eq_div_iff (sub_pos.mpr hba).ne'] at hy'
  have hh := mul_le_mul hdy'.le hr.le (sub_nonneg.mpr hba.le) (by norm_num)
  rw [hy'] at hh
  linarith only [hu, hh]

theorem constant_enclosure {m : ℝ} (hl : 1.809917 < m) (hu : m < 1.809918) :
    0.276255 < 1 / (2 * m) ∧ 1 / (2 * m) < 0.276256 ∧
    0.43394 < Real.pi * (1 / (2 * m)) / 2 ∧
    Real.pi * (1 / (2 * m)) / 2 < 0.43395 := by
  have hp : 0 < 2*m := by linarith
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp, ← mul_div_assoc, mul_one, div_div,
    lt_div_iff₀ (mul_pos hp two_pos), div_lt_iff₀ (mul_pos hp two_pos)]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith [Real.pi_gt_d6]
  · linarith [Real.pi_lt_d6]

end ReluCube
