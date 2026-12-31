/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Inversion

/-!
# Normalization of the finite majorant

Decreasing ratios of translates force the first differences of
the Abel transform to change sign at most once, from negative
to nonnegative. The positive part then telescopes.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

private theorem first_difference {n a : ℕ} (ha : a < n) (f : ℕ → ℝ) :
    abelSum n f a - abelSum n f (a+1) =
      f a - ∑ j ∈ range (n-(a+1)), (binKernel j - binKernel (j+1)) * f (a+1+j) := by
  unfold abelSum
  rw [show n-a=n-(a+1)+1 by omega, sum_range_succ']
  simp only [Nat.add_zero, binKernel_zero, one_mul, sub_mul, sum_sub_distrib,
    ← Nat.add_assoc, add_right_comm a _ 1]
  ring

theorem after_drop {n : ℕ} {f : ℕ → ℝ} (hp : ∀ i < n, 0 < f i)
    (hr : ∀ a b j, a ≤ b → b+j < n → f a * f (b+j) ≤ f b * f (a+j))
    {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (hd : abelSum n f (a+1) ≤ abelSum n f a) :
    abelSum n f (b+1) ≤ abelSum n f b := by
  have ha := hab.trans_lt hb
  rw [← sub_nonneg, first_difference ha, sub_nonneg] at hd
  rw [← sub_nonneg, first_difference hb, sub_nonneg]
  apply le_of_mul_le_mul_left _ (hp a ha)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hd (hp b hb).le).trans_eq (mul_comm _ _))
  rw [mul_sum, mul_sum]
  refine (sum_le_sum (s := range (n-(b+1))) (g := fun j =>
    f b * ((binKernel j - binKernel (j+1)) * f (a+1+j))) ?_).trans ?_
  · intro j hj
    have hj' := mem_range.mp hj
    rw [mul_left_comm, mul_left_comm (f b)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (binKernel_anti (Nat.lt_succ_self _)).le)
    rw [Nat.add_assoc, Nat.add_assoc a]
    exact hr a b (1+j) hab (by omega)
  · apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro j hj _
    have hj' := mem_range.mp hj
    exact mul_nonneg (hp b hb).le (mul_nonneg
      (sub_nonneg.mpr (binKernel_anti (Nat.lt_succ_self _)).le) (hp _ (by omega)).le)

theorem abelSum_total {n : ℕ} {f : ℕ → ℝ} (hp : ∀ i < n, 0 < f i)
    (hr : ∀ a b j, a ≤ b → b+j < n → f a * f (b+j) ≤ f b * f (a+j)) :
    ∃ a ≤ n, (∑ i ∈ range n, max 0 (abelSum n f i - abelSum n f (i+1))) =
      abelSum n f a := by
  let L := abelSum n f
  let q := fun i => max 0 (L i - L (i+1))
  have ht : ∀ k a, a+k=n → ∃ b ≤ n, (∑ j ∈ range k, q (a+j)) = L b := by
    intro k
    induction k with
    | zero =>
      intro a _
      exact ⟨n, le_rfl, by simp [L, abelSum]⟩
    | succ k ih =>
      intro a ha
      by_cases hd : L (a+1) ≤ L a
      · refine ⟨a, by omega, ?_⟩
        calc
          _ = ∑ j ∈ range (k+1), (L (a+j) - L (a+(j+1))) := by
            refine sum_congr rfl fun j hj => ?_
            have hj' := mem_range.mp hj
            rw [← Nat.add_assoc]
            exact max_eq_right (sub_nonneg.mpr
              (after_drop hp hr (Nat.le_add_right a j) (by omega) hd))
          _ = L a := by
            rw [sum_sub_distrib, sum_range_succ', sum_range_succ (f := fun j => L (a+(j+1)))]
            simp only [ha, Nat.add_zero, show L n = 0 by simp [L, abelSum]]
            ring
      · obtain ⟨b,hb,h⟩ := ih (a+1) (by omega)
        refine ⟨b,hb,?_⟩
        rw [sum_range_succ', Nat.add_zero,
          show q a = 0 from max_eq_left (sub_nonpos.mpr (le_of_not_ge hd)), add_zero]
        simpa only [← Nat.add_assoc, add_right_comm a _ 1] using h
  simpa only [Nat.zero_add] using ht n 0 (Nat.zero_add n)

end ReluCube
