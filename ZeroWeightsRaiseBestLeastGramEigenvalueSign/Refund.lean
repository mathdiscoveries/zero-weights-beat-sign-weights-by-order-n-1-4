/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Penalty
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Cost

/-!
# Cost of the translated test

Each translated weight is at most the corresponding Abel weight.
Comparison with the two parity demands bounds the amount removed.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

private theorem pair_cost {A a N : ℕ} (ha : A ≤ a) (ha' : a ≤ A+N) (n p : ℕ) :
    degreeFactor a * frequency n (2*a+2+p) ≤ windowCap A N * demand n p a := by
  have hh := factor_bound (m := a) (N := N) ha (le_refl (1:ℝ))
    (by rw [one_mul]; exact_mod_cast (show a ≤ A+325*N by omega))
  simp only [one_pow, one_mul] at hh
  have h : ((a:ℝ)+1)*(2*a+1)*binKernel a ≤ supportFactor a :=
    le_mul_of_one_le_left (mul_nonneg (by positivity) (binKernel_pos a).le)
      (by rw [le_div_iff₀ (by positivity)]; linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.trans hh) (demand_nonneg n p a))
  have hp := binKernel_pos a
  have hq := binKernel_pos (a+1)
  have hr := pow_le_pow_left₀ hq.le (binKernel_anti (Nat.lt_succ_self a)).le 2
  unfold degreeFactor demand
  refine le_trans (b := ((a:ℝ)+1)*(2*a+1)*binKernel a *
    (4*frequency n (2*a+2+p)/binKernel a^2)) (le_of_eq (by field_simp)) ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by unfold frequency; positivity) (by positivity) hr) (by positivity)

private theorem cost_extra (n p a N : ℕ) :
    ∑ j ∈ range N, binKernel j * demand n p (a+j) ≤ cost n p a := by
  unfold cost abelSum
  rcases le_total N (lengthFor n p-a) with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h)
      fun j _ _ => mul_nonneg (binKernel_pos _).le (demand_nonneg _ _ _)

  apply le_of_eq
  symm
  apply sum_subset (range_mono h)
  intro j _ hj
  rw [mem_range, lengthFor] at hj
  simp [demand, frequency, Nat.choose_eq_zero_of_lt (show n < 2*(a+j)+2+p by omega)]

private theorem discount_cost {B D : ℕ} (hB : B < D) (n p A N : ℕ) :
    ∑ j ∈ range N, discount B D j * demand n p (A+j) ≤ cost n p (A+B) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show N ≤ B+N by omega)) (fun j _ _ =>
      mul_nonneg (discount_nonneg _ _ _) (demand_nonneg _ _ _))) ?_
  rw [sum_range_add, sum_eq_zero (s := range B) (by
    intro j hj
    have := mem_range.mp hj
    simp [discount, show ¬ D ≤ j by omega]), zero_add]
  refine le_trans ?_ (cost_extra n p (A+B) N)
  refine sum_le_sum fun j _ => ?_
  rw [← add_assoc]
  apply mul_le_mul_of_nonneg_right _ (demand_nonneg _ _ _)
  unfold discount
  split
  · simp
  exact (binKernel_pos _).le

theorem refund_bound {B D : ℕ} (hB : B < D) (n A N : ℕ) :
    testSum (discount B D) A N (frequency n) ≤
      windowCap A N * (cost n 0 (A+B) + cost n 1 (A+B)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (discount_cost hB n 0 A N) (discount_cost hB n 1 A N)) (windowCap_pos A N).le)
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h : A+j ≤ A+N := by have := mem_range.mp hj; omega
  rw [← mul_add, mul_left_comm (windowCap _ _)]
  apply mul_le_mul_of_nonneg_left _ (discount_nonneg _ _ _)
  rw [mul_add, mul_add (windowCap _ _)]
  exact add_le_add (pair_cost (Nat.le_add_right A j) h n 0) (pair_cost (Nat.le_add_right A j) h n 1)

end
end ReluCube
