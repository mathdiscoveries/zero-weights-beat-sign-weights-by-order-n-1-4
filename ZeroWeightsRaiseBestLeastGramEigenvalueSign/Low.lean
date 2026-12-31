/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Mass
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.SignLower

/-!
# Low degrees of the unbiased ReLU

The first difference has constant even part. Summing it determines
the linear coefficient and gives a lower bound on the mean.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


private theorem even_part (k : ℕ) (g : ℝ → ℝ) (c : ℝ)
    (hc : ∀ t, g t + g (-t) = 2*c) : transform k 0 g = 2^k * c := by
  induction k generalizing g c with
  | zero =>
    have h := hc 0
    rw [neg_zero] at h
    simp [transform]
    linarith
  | succ k ih =>
    rw [transform_sum (Nat.zero_le k), ih _ (2*c), pow_succ, mul_assoc]
    intro t
    have h := hc (1+t)
    have h' := hc (-1+t)
    rw [show -(1+t) = -1 + -t by ring] at h
    rw [show -(-1+t) = 1 + -t by ring] at h'
    simp only [stepOp, Bool.false_eq_true, ↓reduceIte, one_mul]
    linarith

theorem low_mass (k : ℕ) :
    1/4 ≤ mass (k+1) 0 (fun t => max 0 (t-0)) ∧
    mass (k+1) 1 (fun t => max 0 (t-0)) = ((k:ℝ)+1)/4 := by
  let g := fun t : ℝ => max 0 (t-0)
  have he : transform (k+1) 1 g = 2^k := by
    rw [transform_succ, even_part k _ 1, mul_one]
    intro t
    simp only [stepOp, ↓reduceIte, neg_one_mul, g, sub_zero]
    simp only [max_def]
    split_ifs <;> linarith
  have hp : (4:ℝ)^(k+1) = (2^k)^2 * 4 := by
    rw [pow_succ, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have ht := transform_dom (Nat.succ_pos k) (g := g) (fun t => le_max_left _ _)
  change 1/4 ≤ mass (k+1) 0 g ∧ mass (k+1) 1 g = _
  unfold mass
  rw [he, hp, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
    Nat.cast_add, Nat.cast_one]
  rw [he, abs_of_pos (by positivity)] at ht
  constructor
  · have hs := pow_le_pow_left₀ (by positivity) ht 2
    field_simp
    linarith
  · field_simp

end ReluCube
