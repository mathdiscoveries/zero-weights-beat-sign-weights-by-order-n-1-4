/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Allocation
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Scale
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Cells

/-!
# Local limit of the transformed demand

The left edge may vary with n as long as its displacement converges.
This includes the moving indices at which the inverse weights sum to
the transformed demand.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real
noncomputable section

/-- Normalized summand in the cost of one parity. -/
def price (n p a j : ℕ) := binKernel j * demand n p (a+j) / (n:ℝ)^(3/4:ℝ)

theorem price_eq {n : ℕ} (hn : 0 < n) (p a j : ℕ) :
    √(n:ℝ)/2*price n p a j =
      2*(√(√(n:ℝ))*binKernel j)*(√(n:ℝ)*frequency n (2*(a+j)+2+p)) /
      (√(n:ℝ)*binKernel (a+j+1))^2 := by
  rw [price, demand, three_quarters (by positivity)]
  have := binKernel_pos (a+j+1)
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem price_limit {a : ℕ → ℕ} {x : ℝ}
    (ha : Tendsto (fun n => displacement n (2*a n)) atTop (𝓝 x))
    (p : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => √(n:ℝ)/2*price n p (a n) (pairOffset s n)) atTop
      (𝓝 (momentFn (-(1/2)) x s)) := by
  have hd : Tendsto (fun n => displacement n (2*(a n + pairOffset s n)))
      atTop (𝓝 (x+s)) := by
    have h := ha.add ((grid_limit hs).const_mul 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    apply h.congr'
    filter_upwards with n
    simp only [displacement, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hr : Tendsto (fun n => (↑(a n + pairOffset s n+1:ℕ):ℝ)/n) atTop (𝓝 (1/4:ℝ)) := by
    have h := (pair_limit hd).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop)
    rw [add_zero] at h
    simpa only [Nat.cast_succ, add_div] using h
  have hk := kernel_rescale _ root_top (by positivity) (grid_limit hs)
  have hq := kernel_rescale _ tendsto_natCast_atTop_atTop (by norm_num) hr
  have h := ((hk.const_mul 2).mul (shift_limit hd (2+p))).div (hq.pow 2) (by positivity)
  have he : 2*(1/√π/√(s/2))*(√(2/π)*exp (-2*(x+s)^2))/(1/√π/√(1/4))^2 =
      momentFn (-(1/2)) x s := by
    rw [momentFn, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hs.le,
      Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),
      Real.sqrt_one, show √(4:ℝ)=2 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
    field_simp
    norm_num [Real.sq_sqrt]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, price_eq hn, Nat.add_assoc]

theorem price_bound {s : ℝ} (hs : 0 < s) (n : ℕ) :
    √(√(n:ℝ))*binKernel (pairOffset s n) ≤ 2/√s := by
  let j := pairOffset s n
  have he : s*√(n:ℝ)/2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj := binKernel_pos j
  have hl : binKernel j ≤ 1 := by simpa using binKernel_anti.antitone (Nat.zero_le j)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he.le (sq_nonneg (binKernel j)),
    kernel_square j, pow_le_pow_left₀ hj.le hl 2]

end
end ReluCube
