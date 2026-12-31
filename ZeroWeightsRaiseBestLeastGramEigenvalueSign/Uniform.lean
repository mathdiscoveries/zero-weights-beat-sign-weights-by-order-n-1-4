/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Window

/-!
# Uniform finite support test

For a window of N paired degrees, use the full convolution bound out to
325N steps from the starting index. Beyond that point monotonicity of
the kernel and its square bound absorb the larger support factor.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

theorem kernel_sum (N : ℕ) :
    ∑ j ∈ range N, binKernel j = 2*(N:ℝ)*binKernel N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, mul_assoc 2 ((N:ℝ)+1), binKernel_step]
    ring

theorem kernel_square (N : ℕ) : (N:ℝ)*binKernel N^2 ≤ 1 := by
  have h := binKernel_convolution N
  calc
    _ ≤ ((N:ℝ)+1)*binKernel N^2 := by nlinarith [sq_nonneg (binKernel N)]
    _ = ∑ _j ∈ range (N+1), binKernel N * binKernel N := by simp [sq]
    _ ≤ _ := by
      rw [← h]
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      exact mul_le_mul (binKernel_anti.antitone (by omega))
        (binKernel_anti.antitone (Nat.sub_le _ _)) (binKernel_pos _).le (binKernel_pos _).le

theorem short_sum (N : ℕ) :
    (∑ j ∈ range N, binKernel (j+1)) * (9 * binKernel (324*N)) ≤ 1 := by
  have h : ∑ j ∈ range N, binKernel (j+1) ≤ 2*(N:ℝ)*binKernel N := by
    rw [← kernel_sum]
    exact sum_le_sum fun j _ => (binKernel_anti (Nat.lt_succ_self j)).le
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num) (binKernel_pos _).le)).trans ?_
  have h1 := kernel_square (324*N)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
    (sq_nonneg (binKernel N - 18*binKernel (324*N)))
  linarith only [h1, h2, kernel_square N]

/-- Support-independent bound for a window beginning at A with N degree pairs,
when A is positive and the support is at most 6A. -/
def windowCap (A N : ℕ) :=
  ((2*((A:ℝ)+325*N)+1)*(2*((A:ℝ)+325*N)+3)/2) * binKernel A

theorem windowCap_pos (A N : ℕ) : 0 < windowCap A N :=
  mul_pos (by positivity) (binKernel_pos _)

theorem factor_bound {m A N : ℕ} {r : ℝ} (ha : A ≤ m) (hr : 1 ≤ r)
    (hm : (m:ℝ) ≤ r*((A:ℝ)+325*N)) :
    supportFactor m ≤ r^2 * windowCap A N := by
  rw [show supportFactor m = ((2*(m:ℝ)+1)*(2*m+3)/2)*binKernel m by
    unfold supportFactor
    field_simp]
  unfold windowCap
  rw [← mul_assoc, sq, ← mul_div_assoc, mul_mul_mul_comm r r]
  refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul
    (by linarith) (by linarith) (by positivity) (by nlinarith)) (by norm_num))
    (binKernel_anti.antitone ha) (binKernel_pos _).le ?_
  have : 0 < r := by linarith
  positivity

theorem uniform_window {A k : ℕ} (hA : 0 < A) (hk : k ≤ 6*A)
    (N : ℕ) {g : ℝ → ℝ} (hg : IsAct g) :
    window A N (fun d => mass k d g) ≤ windowCap A N := by
  by_cases he : k < 2*A+2
  · rw [window_zero he]
    exact (windowCap_pos A N).le
  let m := (k-2)/2
  have hm : k=2*m+2 ∨ k=2*m+3 := by unfold m; omega
  have ha : A ≤ m := by omega
  by_cases hs : m ≤ A+325*N
  · refine (window_bound hA hm N hg).trans ?_
    have h := factor_bound (N := N) ha (le_refl (1:ℝ)) (by
      rw [one_mul]
      exact_mod_cast hs)
    simpa using h
  have h3 : supportFactor m ≤ 9*windowCap A N := by
    have h := factor_bound (N := N) ha (show (1:ℝ) ≤ 3 by norm_num) (by
      exact_mod_cast (show m ≤ 3*(A+325*N) by omega))
    norm_num at h
    exact h
  refine le_trans ?_ (mul_le_of_le_one_right (windowCap_pos A N).le (short_sum N))
  rw [mul_left_comm, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  refine mul_le_mul_of_nonneg_left ((pair_estimate hg hm (show 0 < A+j by omega)
    (by omega)).trans ?_) (binKernel_pos _).le
  rw [← mul_assoc, mul_comm (windowCap _ _)]
  exact mul_le_mul h3 (binKernel_anti.antitone (by omega)) (binKernel_pos _).le
    (mul_nonneg (by norm_num) (windowCap_pos _ _).le)

theorem Layer.support_tail {n : ℕ} (ν : Layer n {-1,0,1}) {A : ℕ} (hA : 0 < A)
    (hn : n ≤ 6*A) (N : ℕ) :
    window A N (frequency n) * ν.lamMin ≤
      ν.P.real {ω | (↑(2*A+2:ℕ) : ℝ) ≤ ν.nnz ω} * windowCap A N :=
  ν.tail_test A N _ fun _ _ hk _ hg => uniform_window hA (hk.trans hn) N hg

end
end ReluCube
