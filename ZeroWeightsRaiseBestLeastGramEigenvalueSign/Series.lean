/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Sample

/-!
# Finite Taylor approximation on the compact interval

The complex exponential series estimate also applies to large negative
real arguments. The resulting polynomial moments obey a two-term
integration by parts recurrence.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


namespace Sample
open Finset
noncomputable section

/-- Twice the integral of a monomial in the shifted square. -/
def J (m : ℕ) : ℝ := ∫ u in (0:ℝ)..2, 2 * (b+u^2)^m

theorem J_zero : J 0 = 4 := by norm_num [J]

theorem J_step (m : ℕ) :
    (2 * (m+1 : ℝ) + 1) * J (m+1) =
      4 * (b+4)^(m+1) + 2 * (m+1 : ℝ) * b * J m := by
  let G := fun u : ℝ => 2*u * (b+u^2)^(m+1)
  let H := fun u : ℝ => (2 * (m+1 : ℝ) + 1) * (2 * (b+u^2)^(m+1)) -
      (2 * (m+1 : ℝ) * b) * (2 * (b+u^2)^m)
  have hd (u : ℝ) : HasDerivAt G (H u) u := by
    have h := ((hasDerivAt_id' u).const_mul (2:ℝ)).mul
      ((((hasDerivAt_id' u).pow 2).const_add b).pow (m+1))
    unfold G H
    convert h using 1
    simp
    ring
  have hc : Continuous H := by unfold H; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 2) (fun u _ => hd u) (hc.intervalIntegrable _ _)
  have hi (n : ℕ) (c : ℝ) : IntervalIntegrable (fun u : ℝ => c*(2*(b+u^2)^n)) volume 0 2 :=
    (by fun_prop : Continuous (fun u : ℝ => c*(2*(b+u^2)^n))).intervalIntegrable _ _
  unfold H G at h
  rw [intervalIntegral.integral_sub (hi _ _) (hi _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul (2 * (m+1 : ℝ) * b)] at h
  norm_num only [zero_mul, mul_zero, sub_zero, show (2:ℝ)^2 = 4 by norm_num,
    show (2:ℝ)*2 = 4 by norm_num] at h
  unfold J
  linarith

/-- Exact integral of the first n terms of the exponential series, including the factor 2. -/
def partialSum (e n : ℕ) := ∑ i ∈ range n, ((-2:ℝ)^i / i.factorial) * J (2*i+e)

theorem partialSum_succ (e n : ℕ) :
    partialSum e (n+1) = partialSum e n + ((-2:ℝ)^n / n.factorial) * J (2*n+e) :=
  sum_range_succ _ _

private theorem real_series (x : ℝ) (hx : |x| ≤ 27) :
    |Real.exp x - ∑ i ∈ range 96, x^i / i.factorial| ≤ 0.000000000001 := by
  have hxc : ‖(x : ℂ)‖ / ((96:ℕ).succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith
  have h : |Real.exp x - ∑ i ∈ range 96, x^i / i.factorial| ≤ |x|^96 / (96:ℕ).factorial * 2 := by
    convert Complex.exp_bound' hxc using 1 <;> norm_cast
  apply h.trans
  apply le_trans (b := (27:ℝ)^96 / (96:ℕ).factorial * 2)
  · gcongr
  · norm_num [Nat.factorial]

theorem series_error {e : ℕ} (he : e ≤ 1) :
    |(∫ u in Set.Ioi (0:ℝ), F e u) - partialSum e 96| ≤ 0.000000002 := by
  let f := fun (i : ℕ) (u : ℝ) => ((-2:ℝ)^i / i.factorial) * (2*(b+u^2)^(2*i+e))
  let g := fun u : ℝ => ∑ i ∈ range 96, f i u
  have hi (i : ℕ) (_ : i ∈ range 96) : IntervalIntegrable (f i) volume 0 2 :=
    (by unfold f; fun_prop : Continuous (f i)).intervalIntegrable _ _
  have hg : Continuous g := by unfold g f; fun_prop
  have hf : Continuous (F e) := by unfold F; fun_prop
  have h (u : ℝ) (hu : u ∈ Set.uIoc (0:ℝ) 2) :
      ‖F e u - g u‖ ≤ 0.00000000001 := by
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hu
    let x := b + u^2
    have hx : |x| ≤ 3.62 := by
      unfold x b
      rw [abs_le]
      constructor <;> nlinarith [hu.1,hu.2]
    have hx' : |-2*x^2| ≤ 27 := by
      rw [abs_mul, abs_pow]
      norm_num
      have hx2 := sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 3.62) |>.mpr hx
      rw [sq_abs] at hx2
      linarith
    have hx'' : |2*x^e| ≤ 8 := by
      rw [abs_mul, abs_pow]
      rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl <;> norm_num; linarith
    have heq : g u = (2*x^e) * ∑ i ∈ range 96, (-2*x^2)^i / i.factorial := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold f x
      rw [pow_add, pow_mul, mul_pow]
      ring
    rw [Real.norm_eq_abs, heq]
    change |2*x^e * Real.exp (-2*x^2) - _| ≤ _
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul hx'' (real_series _ hx') (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const h
  have heq : (∫ u in (0:ℝ)..2, g u) = partialSum e 96 := by
    unfold g
    rw [intervalIntegral.integral_finsetSum hi]
    apply sum_congr rfl
    intro i _
    exact intervalIntegral.integral_const_mul _ _
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    heq, Real.norm_eq_abs] at hh
  norm_num at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add (tail he) hh).trans (by norm_num))

end
end Sample
end ReluCube
