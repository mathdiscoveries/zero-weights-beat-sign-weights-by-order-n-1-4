/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Convolution

/-!
# Finite Abel inversion

Two applications of the upper triangular transform give ordinary
summation. Taking the positive part of the first differences of
the transformed demands therefore gives a feasible majorant.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

/-- One-sided sum with the central binomial kernel and exclusive upper endpoint n. -/
noncomputable def abelSum (n : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ j ∈ range (n-a), binKernel j * f (a+j)

theorem abelSum_step {n a : ℕ} (ha : a ≤ n) (f : ℕ → ℝ) :
    abelSum (n+1) f a = abelSum n f a + binKernel (n-a) * f n := by
  rw [abelSum, show n+1-a=n-a+1 by omega, sum_range_succ, Nat.add_sub_of_le ha]
  rfl

theorem abelSum_twice (n : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    abelSum n (abelSum n f) a = ∑ j ∈ range (n-a), f (a+j) := by
  induction n with
  | zero => simp [abelSum]
  | succ n ih =>
    by_cases ha : a ≤ n
    · have hs : abelSum n (abelSum (n+1) f) a =
          abelSum n (abelSum n f) a +
            (∑ j ∈ range (n-a), binKernel j * binKernel (n-a-j)) * f n := by
        unfold abelSum at *
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hj' : j < n-a := mem_range.mp hj
        have h := abelSum_step (show a+j ≤ n by omega) f
        unfold abelSum at h
        rw [h, ← Nat.sub_sub]
        ring
      rw [abelSum_step ha, hs, ih, abelSum_step (le_refl n),
        show n+1-a=n-a+1 by omega, sum_range_succ (f := fun j => f (a+j)),
        Nat.add_sub_of_le ha]
      have h := binKernel_convolution (n-a)
      rw [sum_range_succ, Nat.sub_self, binKernel_zero, mul_one] at h
      rw [show abelSum n f n = 0 by simp [abelSum], Nat.sub_self, binKernel_zero]
      linear_combination (f n) * h
    · simp [abelSum, show n+1-a=0 by omega]

theorem abelSum_diff (n : ℕ) (f : ℕ → ℝ) (hn : f n = 0) (a : ℕ) :
    abelSum n (fun i => f i - f (i+1)) a =
      abelSum n f a - abelSum n f (a+1) := by
  by_cases ha : a < n
  · unfold abelSum
    simp only [mul_sub, sum_sub_distrib, add_right_comm a _ 1]
    congr 1
    rw [show n-a=n-(a+1)+1 by omega, sum_range_succ, Nat.add_sub_of_le ha,
      hn, mul_zero, add_zero]
  · simp [abelSum, show n-a=0 by omega, show n-(a+1)=0 by omega]

theorem abelSum_inverse {n a : ℕ} (ha : a < n) (f : ℕ → ℝ) :
    abelSum n (fun i => abelSum n f i - abelSum n f (i+1)) a = f a := by
  rw [abelSum_diff n _ (by simp [abelSum]), abelSum_twice, abelSum_twice,
    show n-a=n-(a+1)+1 by omega, sum_range_succ']
  simp only [Nat.add_zero, ← Nat.add_assoc, add_right_comm a _ 1]
  ring

theorem abelSum_majorant {n a : ℕ} (ha : a < n) (f : ℕ → ℝ) :
    f a ≤ abelSum n (fun i => max 0 (abelSum n f i - abelSum n f (i+1))) a := by
  refine (abelSum_inverse ha f).symm.le.trans ?_
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (binKernel_pos j).le

end ReluCube
