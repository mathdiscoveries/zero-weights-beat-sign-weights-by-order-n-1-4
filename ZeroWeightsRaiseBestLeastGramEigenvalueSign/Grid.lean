/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Gaussian
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Uniform

/-!
# Degree pairs on the square root scale

Place the first pair strictly above the prescribed support threshold.
On this pairOffset the normalized kernel has an inverse square root limit.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real
noncomputable section

theorem root_top : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem kernel_limit :
    Tendsto (fun m : ℕ => √(m:ℝ) * binKernel m) atTop (𝓝 (1/√π)) := by
  have ht : Tendsto (fun m : ℕ => 2*m) atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [eventually_ge_atTop k] with m hm
    omega
  have h := (middle_limit.comp ht).div_const (√2)
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2), div_right_comm, div_self
    (by positivity : √(2:ℝ) ≠ 0)] at h
  apply h.congr'
  filter_upwards with m
  simp only [Function.comp_apply, middle, binKernel, Nat.centralBinom, Nat.cast_mul,
    Nat.cast_ofNat, show 2*m/2 = m by omega, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  field_simp

theorem kernel_rescale (a : ℕ → ℕ) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {c : ℝ} (hc : 0 < c) (ha : Tendsto (fun n => (a n:ℝ)/f n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => √(f n)*binKernel (a n)) atTop (𝓝 (1/√π/√c)) := by
  have ht : Tendsto a atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (ha.pos_mul_atTop hc hf).congr'
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  apply ((kernel_limit.comp ht).div ha.sqrt (by positivity)).congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop 0)] with n hn hm
  simp only [Pi.div_apply, Function.comp_apply, Real.sqrt_div (Nat.cast_nonneg _)]
  field_simp

/-- Grid index at the left of the test window. -/
def startIndex (t : ℝ) (n : ℕ) := ⌊(n:ℝ)/4 + t*√(n:ℝ)/2⌋₊

/-- Offset of the pair containing a displacement s from the left edge. -/
def pairOffset (s : ℝ) (n : ℕ) := ⌊s*√(n:ℝ)/2⌋₊

theorem grid_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (pairOffset s n:ℝ) / √(n:ℝ)) atTop (𝓝 (s/2)) := by
  have ht : Tendsto (fun n : ℕ => s*√(n:ℝ)/2) atTop atTop := by
    simp_rw [mul_div_right_comm]
    exact root_top.const_mul_atTop (by positivity)
  have h := (tendsto_nat_floor_div_atTop.comp ht).mul_const (s/2)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, pairOffset]
  field_simp

theorem start_limit (t : ℝ) :
    Tendsto (fun n : ℕ => displacement n (2*startIndex t n)) atTop (𝓝 t) := by
  have ht := (root_top.atTop_div_const (by norm_num : (0:ℝ)<2)).eventually
    (eventually_ge_atTop (-t))
  have h := (tendsto_const_nhds (x := t) (f := (atTop : Filter ℕ))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop root_top)
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  all_goals
    filter_upwards [ht, eventually_gt_atTop 0] with n htn hn
    have he : 0 ≤ (n:ℝ)/4+t*√(n:ℝ)/2 := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n:ℝ)]
    have h1 := Nat.floor_le he
    have h2 := Nat.lt_floor_add_one ((n:ℝ)/4+t*√(n:ℝ)/2)
    simp only [displacement, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    unfold startIndex
    linarith

theorem pair_limit {a : ℕ → ℕ} {t : ℝ}
    (ha : Tendsto (fun n => displacement n (2*a n)) atTop (𝓝 t)) :
    Tendsto (fun n => (a n:ℝ)/(n:ℝ)) atTop (𝓝 (1/4:ℝ)) := by
  have h := (fraction_limit _ ha).div_const 2
  norm_num at h
  apply h.congr'
  filter_upwards with n
  ring

theorem grid_pair_limit (t : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => displacement n (2*(startIndex t n + pairOffset s n))) atTop (𝓝 (t+s)) := by
  have h := (start_limit t).add ((grid_limit hs).const_mul 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  apply h.congr'
  filter_upwards with n
  simp only [displacement, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring


/-- A window whose length on the displacement scale tends to infinity. -/
def spanPairs (n : ℕ) := ⌊√(n:ℝ) * √(√(n:ℝ))⌋₊

theorem offset_mem (s : ℝ) : ∀ᶠ n in atTop, pairOffset s n < spanPairs n := by
  filter_upwards [root_top.eventually (eventually_ge_atTop 1),
    (tendsto_sqrt_atTop.comp root_top).eventually (eventually_ge_atTop (|s|/2+2))]
    with n hn h
  simp only [Function.comp_apply] at h
  have h1 := Nat.floor_le (show 0 ≤ |s| *√(n:ℝ)/2 by positivity)
  have h2 := Nat.lt_floor_add_one (√(n:ℝ) * √(√(n:ℝ)))
  have h3 : ⌊|s| *√(n:ℝ)/2⌋₊ < spanPairs n := by
    unfold spanPairs
    exact_mod_cast (show (⌊|s| *√(n:ℝ)/2⌋₊:ℝ) < ⌊√(n:ℝ) * √(√(n:ℝ))⌋₊ by nlinarith)
  exact lt_of_le_of_lt (Nat.floor_mono (by gcongr; exact le_abs_self s)) h3

theorem span_limit : Tendsto (fun n : ℕ => (spanPairs n:ℝ)/n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_sqrt_atTop.comp root_top)) (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, spanPairs]
  refine (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)).trans ?_
  field_simp
  rw [Real.sq_sqrt (by positivity), ← sq, Real.sq_sqrt (by positivity)]

theorem shift_limit {a : ℕ → ℕ} {x : ℝ}
    (ha : Tendsto (fun n => displacement n (2*a n)) atTop (𝓝 x)) (r : ℕ) :
    Tendsto (fun n : ℕ => √(n:ℝ)*frequency n (2*a n+r)) atTop (𝓝 (√(2/π)*exp (-2*x^2))) := by
  simp only [frequency, ← mul_div_assoc]
  apply gaussian_limit
  have h := ha.add ((tendsto_const_nhds (x := (r:ℝ))).div_atTop root_top)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with n
  simp only [displacement, Nat.cast_add]
  ring

end
end ReluCube
