/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Grid

/-!
# Scaling of the finite degree test

Normalize the factor in each summand and the support bound separately.
Their quotient contributes a factor of π after division by the dimension.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real
noncomputable section

theorem degree_limit {a : ℕ → ℕ} (ha : Tendsto (fun n => (a n:ℝ)/(n:ℝ)) atTop (𝓝 (1/4:ℝ))) :
    Tendsto (fun n => degreeFactor (a n)/(n:ℝ)^2/√(n:ℝ)) atTop (𝓝 (√π/4)) := by
  have hk := kernel_rescale a tendsto_natCast_atTop_atTop (by norm_num) ha
  have ho := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (((ha.add ho).const_mul 4).mul ((ha.const_mul 2).add ho)).div hk (by positivity)
  rw [show (4:ℝ)*(1/4+0)*(2*(1/4)+0)/(1/√π/√(1/4)) = √π/4 by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show √(4:ℝ)=2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)] ; norm_num]
    field_simp
    ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, degreeFactor]
  have := binKernel_pos (a n)
  field_simp

theorem cap_limit (t : ℝ) :
    Tendsto (fun n => windowCap (startIndex t n) (spanPairs n)*√(n:ℝ)/(n:ℝ)^2)
      atTop (𝓝 (1/(4*√π))) := by
  have ha := pair_limit (start_limit t)
  have hk := kernel_rescale _ tendsto_natCast_atTop_atTop (by norm_num) ha
  have hf := (ha.add (span_limit.const_mul 325)).const_mul 2
  have ho (r : ℝ) := (tendsto_const_nhds (x := r)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (((hf.add (ho 1)).mul (hf.add (ho 3))).div_const 2).mul hk
  rw [show (2:ℝ)*(1/4+325*0)+0 = 1/2 by norm_num,
    show (1:ℝ)/2*(1/2)/2*(1/√π/√(1/4)) = 1/(4*√π) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show √(4:ℝ)=2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)] ; norm_num]
      field_simp
      ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [windowCap]
  field_simp

theorem offset_kernel {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => √(√(n:ℝ))*binKernel (pairOffset s n+1)) atTop
      (𝓝 (1/√π/√(s/2))) := by
  apply kernel_rescale _ root_top (by positivity)
  have h := (grid_limit hs).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop root_top)
  rw [add_zero] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_div] using h


/-- Contribution of the j-th pair to the normalized test. -/
def charge (t : ℝ) (n j : ℕ) : ℝ :=
  let a := startIndex t n + j
  binKernel (j+1) * (degreeFactor a *
    (frequency n (2*a+2)+frequency n (2*a+3))) /
    windowCap (startIndex t n) (spanPairs n) / (n:ℝ)^(3/4:ℝ)

theorem three_quarters {x : ℝ} (hx : 0 < x) : x^(3/4:ℝ) = √x * √(√x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  norm_num

theorem charge_limit (t : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => √(n:ℝ)/2*charge t n (pairOffset s n)) atTop
      (𝓝 (2*(s^(-(1/2):ℝ)*exp (-2*(t+s)^2)))) := by
  have ha := grid_pair_limit t hs
  have h := (((degree_limit (pair_limit ha)).div (cap_limit t) (by positivity)).mul
    (offset_kernel hs)).mul ((shift_limit ha 2).add (shift_limit ha 3))
  have he : √π/4 / (1/(4*√π)) * (1/√π/√(s/2)) *
      (√(2/π)*exp (-2*(t+s)^2)+√(2/π)*exp (-2*(t+s)^2)) / 2 =
      2*(s^(-(1/2):ℝ)*exp (-2*(t+s)^2)) := by
    rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hs.le,
      Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    norm_num [Real.sq_sqrt]
  rw [← he]
  apply (h.div_const 2).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := windowCap_pos (startIndex t n) (spanPairs n)
  simp only [Pi.div_apply, charge, three_quarters (show 0 < (n:ℝ) by positivity)]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

end
end ReluCube
