/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Binomial
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# A finite Abel kernel

Two copies of the normalized central binomial row convolve to the
constant one. A one-step shift pays for the neighboring degree at
the endpoint of a support.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

/-- Normalized central binomial coefficient. -/
noncomputable def binKernel (j : ℕ) : ℝ := Nat.centralBinom j / (4:ℝ)^j

@[simp] theorem binKernel_zero : binKernel 0 = 1 := by simp [binKernel]

theorem binKernel_pos (j : ℕ) : 0 < binKernel j :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)

theorem binKernel_step (j : ℕ) :
    ((j:ℝ)+1) * binKernel (j+1) = ((j:ℝ)+1/2) * binKernel j := by
  have he : ((j:ℝ)+1) * Nat.centralBinom (j+1) =
      2 * (2*(j:ℝ)+1) * Nat.centralBinom j := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold binKernel
  rw [pow_succ, ← mul_div_assoc, he]
  ring

theorem binKernel_anti : StrictAnti binKernel := by
  apply strictAnti_nat_of_succ_lt
  intro i
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (i:ℝ)+1 by positivity)
  rw [binKernel_step]
  exact mul_lt_mul_of_pos_right (by linarith) (binKernel_pos i)

private theorem double_moment (m : ℕ) :
    2 * (∑ j ∈ range (m+1), (j:ℝ)*binKernel j*binKernel (m-j)) =
      (m:ℝ) * ∑ j ∈ range (m+1), binKernel j * binKernel (m-j) := by
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← sum_range_reflect (fun i => (i:ℝ)*binKernel i*binKernel (m-i)) (m+1)]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := by simpa using hj
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hj', Nat.cast_sub hj']
  ring

theorem binKernel_convolution (m : ℕ) :
    ∑ j ∈ range (m+1), binKernel j * binKernel (m-j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := double_moment (m+1)
    rw [sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero] at h
    simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_succ, binKernel_step] at h
    simp only [
      add_mul, sum_add_distrib, mul_assoc (1/2:ℝ), ← mul_sum, ih] at h
    have hm := double_moment m
    rw [ih] at hm
    apply mul_left_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity)
    linarith only [h, hm]

theorem binKernel_shift (m : ℕ) :
    ∑ j ∈ range (m+1), binKernel (j+1) * binKernel (m-j-1) ≤ 1 := by
  have h := binKernel_convolution m
  rw [sum_range_succ, Nat.sub_self, Nat.zero_sub, binKernel_zero, mul_one]
  rw [sum_range_succ', binKernel_zero, one_mul, Nat.sub_zero] at h
  simp only [← Nat.sub_sub] at h
  exact (add_le_add le_rfl (binKernel_anti (Nat.lt_succ_self m)).le).trans h.le

end ReluCube
