/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Reversal

/-!
# Joint transform bound for arbitrary admissible activations

Apply the orthogonal coefficient estimate to each hinge and average
with the absolute secant changes. The common factor has l variables.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

private theorem jump_sq {g : ℝ → ℝ} (hg : IsAct g) {k d : ℕ} (hd : d ≤ k) :
    transform (k+2) (d+2) g ^ 2 ≤ ∑ i ∈ range (k+1),
      |jump g (-((k : ℝ)+2)) i| * (4 * (counts k d).coeff i ^ 2) := by
  let a := jump g (-((k : ℝ)+2))
  rw [transform_hinges k d hd]
  have hp (i : ℕ) (_ : i ∈ range (k+1)) :
      0 ≤ |a i| * (4 * (counts k d).coeff i ^ 2) := by positivity
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => abs_nonneg (a i)) hp ?_).trans
    (mul_le_of_le_one_left (sum_nonneg hp) (hg.jump_bound _ _))
  intro i hi
  rw [hinge_coefficient hd (by simpa using hi)]
  change (a i * _)^2 ≤ |a i| * (|a i| * _)
  rw [← mul_assoc |a i| |a i|, ← sq, sq_abs, mul_pow]
  exact le_of_eq (by ring)

theorem adjacent_transform {g : ℝ → ℝ} (hg : IsAct g) {m a l b : ℕ}
    (ha : a < m) (hb : b ≤ l) :
    transform (m+l+2) (a+b+2) g ^ 2 / sizeSq m (counts m a) +
      transform (m+l+2) (a+b+1+2) g ^ 2 / sizeSq m (counts m (a+1)) ≤
        4 * sizeSq l (counts l b) := by
  let w := fun i => |jump g (-(((m+l:ℕ) : ℝ)+2)) i|
  have hw : ∑ i ∈ range (m+l+1), w i ≤ 1 := hg.jump_bound _ _
  refine (add_le_add (div_le_div_of_nonneg_right
    (jump_sq hg (show a+b ≤ m+l by omega)) (counts_size_pos ha.le).le)
    (div_le_div_of_nonneg_right (jump_sq hg (show a+b+1 ≤ m+l by omega))
      (counts_size_pos ha).le)).trans ?_
  rw [sum_div, sum_div, ← sum_add_distrib]
  apply le_trans _ (mul_le_of_le_one_left (show 0 ≤ 4*sizeSq l (counts l b) from
    mul_nonneg (by norm_num) (counts_size_pos hb).le) hw)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (adjacent_counts ha hb i)
    (show 0 ≤ 4*w i from mul_nonneg (by norm_num) (abs_nonneg _))
  unfold w at *
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end ReluCube
