/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Binomial
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.SignLimit

/-!
# The binomial profile on the square root scale

The Wallis limit handles the central coefficient in both parities.
Exponential bounds on successive ratios recover the profile away
from the middle.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real
noncomputable section

/-- Signed displacement in units of the square root of the row index. -/
def displacement (n d : ℕ) := ((d:ℝ) - n/2) / √(n:ℝ)

theorem middle_limit :
    Tendsto (fun m : ℕ => √(m:ℝ) * middle m / 2^m) atTop (𝓝 (√(2/π))) := by
  have ht : Tendsto (fun m : ℕ => 2*m+2) atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [eventually_ge_atTop k] with m hm
    omega
  have h := (wallis_limit (fun n : ℕ => n/4) (by intro n; omega)).comp ht
  have he : Tendsto (fun m : ℕ => (m:ℝ) / ((m:ℝ)+1)) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub h0
    rw [sub_zero] at h1
    apply h1.congr'
    filter_upwards with m
    field_simp
    ring
  have hh := he.mul h
  rw [one_mul] at hh
  apply hh.sqrt.congr'
  filter_upwards with m
  simp only [Function.comp_apply, show (2*m+2)/4 = (m+1)/2 by omega, ← wallis_middle,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hm : 0 ≤ middle m := by unfold middle; positivity
  conv_rhs => rw [← Real.sqrt_sq (show 0 ≤ √(m:ℝ) * middle m / 2^m by positivity)]
  congr 1
  rw [div_pow, mul_pow (√(m:ℝ)), Real.sq_sqrt (Nat.cast_nonneg _), pow_add,
    mul_comm 2 m, pow_mul]
  field_simp

theorem offset_limit (d : ℕ → ℕ) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => displacement n (d n)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => offset n (d n) / (n:ℝ)) atTop (𝓝 (x^2)) := by
  have hm : Tendsto (fun n : ℕ => ((((n/2 : ℕ):ℝ) - n/2)^2) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      (fun n : ℕ => by positivity) fun n : ℕ => div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : (2:ℝ) * ((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have h2 : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  have h := (hx.pow 2).sub hm
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [offset, displacement, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), sub_div]

theorem fraction_limit (d : ℕ → ℕ) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => displacement n (d n)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (d n:ℝ) / n) atTop (𝓝 (1/2:ℝ)) := by
  have h := (hx.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).add
    (tendsto_const_nhds (x := (1/2:ℝ)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [displacement, Function.comp_apply, div_div, ← sq,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

private theorem half_limit (d : ℕ → ℕ) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => displacement n (d n)) atTop (𝓝 x))
    (hd : ∀ᶠ n in atTop, n/2 ≤ d n ∧ d n ≤ n) :
    Tendsto (fun n : ℕ => √(n:ℝ) * n.choose (d n) / 2^n)
      atTop (𝓝 (√(2/π) * exp (-2*x^2))) := by
  have ho := (offset_limit d hx).neg
  have hr := fraction_limit d hx
  have hl : Tendsto (fun n : ℕ => ((n:ℝ) - d n + 1) / n) atTop (𝓝 (1/2:ℝ)) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hr).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [show (1:ℝ)-1/2+0 = 1/2 by norm_num] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div, sub_div, div_self (by positivity : (n:ℝ) ≠ 0)]
  have h (f : ℕ → ℝ) (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 (1/2:ℝ))) :
      Tendsto (fun n : ℕ => √(n:ℝ) * middle n / 2^n * exp (-(offset n (d n))/f n))
        atTop (𝓝 (√(2/π)*exp (-2*x^2))) := by
    have hm := middle_limit.mul (ho.div hf (by norm_num)).rexp
    rw [show -(x^2)/(1/2:ℝ) = -2*x^2 by ring] at hm
    apply hm.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply, ← neg_div, div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h (fun n : ℕ => (n:ℝ) - d n + 1) hl) (h (fun n : ℕ => (d n:ℝ)) hr) ?_ ?_
  · filter_upwards [hd] with n hn
    have hp : (d n : ℝ) ≤ n := by exact_mod_cast hn.2
    have he := (choose_window n (d n) hn.1 hn.2 ((n:ℝ)-d n+1) (d n) (by linarith) le_rfl le_rfl).1
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
  · filter_upwards [hd] with n hn
    have hp : (d n : ℝ) ≤ n := by exact_mod_cast hn.2
    have he := (choose_window n (d n) hn.1 hn.2 ((n:ℝ)-d n+1) (d n) (by linarith) le_rfl le_rfl).2
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

theorem gaussian_limit (d : ℕ → ℕ) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => displacement n (d n)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => √(n:ℝ) * n.choose (d n) / 2^n)
      atTop (𝓝 (√(2/π) * exp (-2*x^2))) := by
  have hd : ∀ᶠ n in atTop, d n ≤ n := by
    filter_upwards [(fraction_limit d hx).eventually (gt_mem_nhds (by norm_num : (1/2:ℝ)<1)),
      eventually_gt_atTop 0] with n hn hn'
    have hh := (div_lt_one (by positivity : (0:ℝ)<n)).mp hn
    exact_mod_cast hh.le
  let e := fun n : ℕ => max (d n) (n-d n)
  have he : Tendsto (fun n : ℕ => displacement n (e n)) atTop (𝓝 |x|) := by
    apply hx.abs.congr'
    filter_upwards [hd] with n hn
    rw [displacement, displacement, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    unfold e
    rw [Nat.cast_max, Nat.cast_sub hn, ← max_sub_sub_right, abs_eq_max_neg,
      show -((d n:ℝ)-n/2) = n - (d n:ℝ) - n/2 by ring]
  have hh := half_limit e he (by filter_upwards [hd] with n hn; unfold e; constructor <;> omega)
  rw [sq_abs] at hh
  apply hh.congr'
  filter_upwards [hd] with n hn
  have hc : n.choose (e n) = n.choose (d n) := by
    unfold e
    rcases le_total (n-d n) (d n) with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h, Nat.choose_symm hn]
  rw [hc]

theorem gaussian_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d ≤ n,
      √(n:ℝ) * n.choose d / 2^n ≤ C * exp (-(displacement n d)^2) := by
  refine ⟨(√(2/π)+1) * exp 1, by positivity, ?_⟩
  filter_upwards [middle_limit.eventually (gt_mem_nhds
    (show √(2/π) < √(2/π)+1 by linarith)), eventually_ge_atTop 1] with n hn hp
  intro d hd
  let e := max d (n-d)
  have he : e ≤ n := by unfold e; omega
  have hc : n.choose e = n.choose d := by
    unfold e
    rcases le_total (n-d) d with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h, Nat.choose_symm hd]
  have hs : ((e:ℝ)-n/2)^2 = ((d:ℝ)-n/2)^2 := by
    unfold e
    rcases le_total (n-d) d with h|h
    · rw [max_eq_left h]
    rw [max_eq_right h, Nat.cast_sub hd]
    ring
  have hm := (choose_window n e (by unfold e; omega) he 1 (n:ℝ) one_pos
    (by have ha : (e:ℝ) ≤ n := by exact_mod_cast he
        linarith) (by exact_mod_cast he)).2
  rw [hc] at hm
  have hg : -(offset n e)/(n:ℝ) ≤ 1 + (-(displacement n d)^2) := by
    have h1 : (2:ℝ) * ((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have h2 : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast hp
    have h4 : (((n/2:ℕ):ℝ) - n/2)^2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
    rw [offset, hs, displacement, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hn' : 0 < (n:ℝ) := by linarith
    field_simp
    linarith
  calc
    _ ≤ √(n:ℝ) * middle n / 2^n * exp (-(offset n e)/(n:ℝ)) := by
      rw [div_mul_eq_mul_div, mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul hn.le (exp_le_exp.mpr hg) (exp_pos _).le (by positivity)

end
end ReluCube
