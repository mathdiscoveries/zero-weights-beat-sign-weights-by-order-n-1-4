/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Interpolation
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Signed counts for hinge coefficients

We index by the number of positive signs, so the factor for a difference
is X − 1. Taking two differences before counting gives the single
coefficient in the generating function argument of Lemma 1.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Polynomial Finset

/-- Generating polynomial for the transform, indexed from the negative end of the grid. -/
noncomputable def counts (k d : ℕ) : ℝ[X] :=
  (X + C (-1)) ^ d * (X + C 1) ^ (k-d)

theorem counts_degree {k d : ℕ} (hd : d ≤ k) : (counts k d).natDegree ≤ k := by
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_pow_le ..) (natDegree_pow_le ..)).trans
  simp only [natDegree_X_add_C, mul_one]
  omega

private theorem advance {k : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ k) (b : Bool) (g : ℝ → ℝ) :
    (∑ i ∈ range (k+1), p.coeff i * stepOp b g (grid k i)) =
      ∑ i ∈ range (k+2), ((X + C (if b then -1 else 1)) * p).coeff i * g (grid (k+1) i) := by
  have hp' := coeff_eq_zero_of_natDegree_lt (show p.natDegree < k+1 by omega)
  have hu (i : ℕ) : 1 + grid k i = grid (k+1) (i+1) := by simp [grid]; ring
  have hl (i : ℕ) : -1 + grid k i = grid (k+1) i := by simp [grid]; ring
  simp only [stepOp, hu, hl, add_mul, coeff_add, coeff_C_mul, mul_add, sum_add_distrib]
  congr 1
  · conv_rhs => rw [sum_range_succ']
    simp only [coeff_X_mul, coeff_X_mul_zero, zero_mul, add_zero]
  · rw [sum_range_succ (fun i => ((if b then -1 else 1) * p.coeff i) * g (grid (k+1) i))]
    rw [hp', mul_zero, zero_mul, add_zero]
    exact sum_congr rfl fun i _ => by ring

theorem transform_counts (k d : ℕ) (hd : d ≤ k) (g : ℝ → ℝ) :
    transform k d g = ∑ i ∈ range (k+1), (counts k d).coeff i * g (grid k i) := by
  induction k generalizing d g with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hd
    simp [transform, grid, counts]
  | succ k ih =>
    cases d with
    | zero =>
      rw [transform_sum (Nat.zero_le k), ih _ (Nat.zero_le k),
        advance _ (counts_degree (Nat.zero_le k))]
      simp [counts, pow_succ']
    | succ d =>
      have h := Nat.le_of_succ_le_succ hd
      rw [transform_succ, ih _ h, advance _ (counts_degree h)]
      simp only [counts, Nat.succ_sub_succ_eq_sub, ↓reduceIte, pow_succ' _ d, mul_assoc]

theorem hinge_coefficient {k d j : ℕ} (hd : d ≤ k) (hj : j ≤ k) :
    transform (k+2) (d+2) (hinge k j) = 2 * (counts k d).coeff j := by
  rw [transform_succ, transform_succ, transform_counts _ _ hd]
  simp only [hinge_steps, mul_ite, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_iff, hj,
    ↓reduceIte]
  exact mul_comm _ _

end ReluCube
