/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Projection

/-!
# Reversal of the coefficient vectors

Convolution at the central index computes the inner product up to
a parity sign. Neighboring vectors have opposite reversal symmetries.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset Polynomial

theorem counts_mul {k l a b : ℕ} (ha : a ≤ k) (hb : b ≤ l) :
    counts k a * counts l b = counts (k+l) (a+b) := by
  unfold counts
  rw [show k+l-(a+b) = k-a+(l-b) by omega, pow_add, pow_add]
  ring

theorem counts_reflect {m a : ℕ} (ha : a ≤ m) :
    reflect m (counts m a) = C ((-1:ℝ)^a) * counts m a := by
  induction m generalizing a with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp [counts]
  | succ m ih =>
    cases a with
    | zero =>
      rw [← counts_mul (show 0 ≤ m by omega) (show 0 ≤ 1 by omega),
        reflect_mul _ _ (counts_degree (by omega)) (counts_degree (by omega)), ih (by omega)]
      have he : reflect 1 (counts 1 0) = counts 1 0 := by
        simp only [counts, pow_zero, one_mul, Nat.sub_zero, pow_one, reflect_add, reflect_one_X,
          reflect_one, map_one]
        ring
      rw [he, mul_assoc]
    | succ a =>
      rw [← counts_mul (show a ≤ m by omega) (show 1 ≤ 1 by omega),
        reflect_mul _ _ (counts_degree (by omega)) (counts_degree (by omega)), ih (by omega)]
      have he : reflect 1 (counts 1 1) = -counts 1 1 := by
        simp only [counts, pow_one, Nat.sub_self, pow_zero, mul_one, reflect_add, reflect_one_X,
          reflect_one, reflect_neg, map_neg, map_one]
        ring
      rw [he, pow_succ, map_mul, map_neg, map_one]
      ring

theorem counts_inner {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    (counts (2*m) (a+b)).coeff m =
      (-1:ℝ)^b * ∑ i ∈ range (m+1), (counts m a).coeff i * (counts m b).coeff i := by
  rw [two_mul, ← counts_mul ha hb, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := congrArg (fun p : ℝ[X] => p.coeff i) (counts_reflect hb)
  simp only [coeff_reflect, revAt_le (Nat.le_of_lt_succ (mem_range.mp hi)), coeff_C_mul] at h
  rw [h, mul_left_comm]

theorem counts_orthogonal {m a : ℕ} (ha : a < m) :
    ∑ i ∈ range (m+1), (counts m a).coeff i * (counts m (a+1)).coeff i = 0 := by
  have h := counts_inner ha.le ha
  rw [add_comm a (a+1), counts_inner ha ha.le, pow_succ] at h
  simp_rw [mul_comm ((counts m (a+1)).coeff _) ((counts m a).coeff _)] at h
  apply mul_left_cancel₀ (show (-1:ℝ)^a ≠ 0 by simp)
  rw [mul_zero]
  linarith only [h]

theorem counts_central {m a : ℕ} (ha : a ≤ m) :
    (counts (2*m) (2*a)).coeff m = (-1:ℝ)^a * sizeSq m (counts m a) := by
  rw [show 2*a = a+a by omega, counts_inner ha ha]
  simp only [sizeSq, sq]

theorem counts_size_pos {m a : ℕ} (_ha : a ≤ m) :
    0 < sizeSq m (counts m a) := by
  unfold sizeSq
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨0, mem_range.mpr (by omega), ?_⟩
  rw [coeff_zero_eq_eval_zero]
  simp [counts]
  positivity

theorem adjacent_counts {m a l b : ℕ} (ha : a < m) (hb : b ≤ l) (j : ℕ) :
    (counts (m+l) (a+b)).coeff j ^ 2 / sizeSq m (counts m a) +
      (counts (m+l) (a+b+1)).coeff j ^ 2 / sizeSq m (counts m (a+1)) ≤
        sizeSq l (counts l b) := by
  have h := coefficient_pair _ _ _ (counts_degree hb) (counts_degree ha.le)
    (counts_degree ha) (counts_size_pos ha.le) (counts_size_pos ha) (counts_orthogonal ha) j
  rw [counts_mul ha.le hb, counts_mul ha hb, show a+1+b = a+b+1 by omega] at h
  exact h

end ReluCube
