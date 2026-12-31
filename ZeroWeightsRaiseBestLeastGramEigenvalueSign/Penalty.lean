/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Discount

/-!
# A support penalty above the test threshold

A nonnegative weighted test can be integrated against the layer law.
Removing the translated kernel reduces the pointwise upper bound for
supports sufficiently far to the right.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

/-- The window with arbitrary coefficients on the pairs. -/
def testSum (w : ℕ → ℝ) (A N : ℕ) (v : ℕ → ℝ) :=
  ∑ j ∈ range N, w j * (degreeFactor (A+j) *
    (v (2*(A+j)+2) + v (2*(A+j)+3)))

theorem test_sub (C : ℝ) (w : ℕ → ℝ) (A N : ℕ) (v : ℕ → ℝ) :
    testSum (fun j => C*binKernel (j+1)-w j) A N v =
      C*window A N v - testSum w A N v := by
  simp only [testSum, window, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

theorem test_nonneg {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (A N : ℕ)
    {v : ℕ → ℝ} (hv : ∀ d, 0 ≤ v d) : 0 ≤ testSum w A N v :=
  sum_nonneg fun j _ => mul_nonneg (hw j) (mul_nonneg (degreeFactor_pos _).le
    (add_nonneg (hv _) (hv _)))

theorem test_bound {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {A k m : ℕ} (hA : 0 < A)
    (hk : k=2*m+2 ∨ k=2*m+3) (ha : A ≤ m) (N : ℕ) {g : ℝ → ℝ} (hg : IsAct g) :
    testSum w A N (fun d => mass k d g) ≤
      supportFactor m * ∑ j ∈ range (m-A+1), w j * binKernel (m-A-j-1) := by
  refine le_trans (b := testSum w A (m-A+1) (fun d => mass k d g)) ?_ ?_
  · unfold testSum
    rcases le_total N (m-A+1) with h|h
    · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
      intro j _ _
      exact mul_nonneg (hw j) (mul_nonneg (degreeFactor_pos _).le (by unfold mass; positivity))
    · apply le_of_eq
      symm
      apply sum_subset (range_mono h)
      intro j _ hj
      rw [mem_range] at hj
      dsimp only
      rw [mass_zero (by omega : k < 2*(A+j)+2), mass_zero (by omega : k < 2*(A+j)+3)]
      ring
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [mul_left_comm (supportFactor m), Nat.sub_sub m A j]
  exact mul_le_mul_of_nonneg_left (pair_estimate hg hk (by omega) (by omega)) (hw _)

theorem Layer.pair_test {n : ℕ} {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (ν : Layer n {-1,0,1}) (A N : ℕ)
    (F : ν.Ω → ℝ) (hi : Integrable F ν.P)
    (hb : ∀ ω, testSum w A N (fun d => mass (ν.active ω) d (ν.g ω)) ≤ F ω) :
    testSum w A N (frequency n) * ν.lamMin ≤ ∫ ω, F ω ∂ν.P := by
  let v := fun ω d => mass (ν.active ω) d (ν.g ω)
  have h (j : ℕ) (_ : j ∈ range N) : Integrable (fun ω => w j *
      (degreeFactor (A+j) * (v ω (2*(A+j)+2) + v ω (2*(A+j)+3)))) ν.P :=
    (((ν.integrable_mass _).add (ν.integrable_mass _)).const_mul _).const_mul _
  refine le_trans ?_ (integral_mono (integrable_finsetSum _ h) hi hb)
  rw [integral_finsetSum _ h, testSum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  unfold v
  rw [integral_const_mul, integral_const_mul, integral_add (ν.integrable_mass _)
    (ν.integrable_mass _), mul_assoc, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (ν.mean_mass _) (ν.mean_mass _))
      (degreeFactor_pos _).le) (hw _)

private theorem far_window {A k m N : ℕ} (hA : 0 < A) (hk : k ≤ 5*A)
    (hm : k=2*m+2 ∨ k=2*m+3) (hs : A+325*N < m) {g : ℝ → ℝ} (hg : IsAct g) :
    window A N (fun d => mass k d g) ≤ 3/4 * windowCap A N := by
  have h3 : supportFactor m ≤ 9*(3/4*windowCap A N) := by
    have h := factor_bound (N := N) (A := A) (m := m) (by omega)
      (show (1:ℝ) ≤ 5/2 by norm_num) (by
        have : (2:ℝ)*m ≤ 5*(A:ℝ) := by exact_mod_cast (show 2*m ≤ 5*A by omega)
        linarith [Nat.cast_nonneg (α := ℝ) N])
    linarith [windowCap_pos A N]
  refine le_trans ?_ (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (windowCap_pos A N).le) (short_sum N))
  rw [mul_left_comm, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  refine mul_le_mul_of_nonneg_left ((pair_estimate hg hm (show 0 < A+j by omega)
    (by omega)).trans ?_) (binKernel_pos _).le
  rw [← mul_assoc, mul_comm (3/4 * windowCap _ _)]
  exact mul_le_mul h3 (binKernel_anti.antitone (by omega)) (binKernel_pos _).le
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (windowCap_pos _ _).le))

theorem penalized {A B D k m : ℕ} {C ε : ℝ} (hA : 0 < A) (hk : k ≤ 5*A)
    (hm : k=2*m+2 ∨ k=2*m+3) (ha : A+D ≤ m)
    (hC : 4 ≤ C) (he : 0 < ε) (hB : B < D) (hD : (D:ℝ)+1 ≤ C*((D:ℝ)-B))
    (hl : 4*(↑(D-B:ℕ):ℝ) ≤ ε^2*↑(m-A-D:ℕ))
    (N : ℕ) {g : ℝ → ℝ} (hg : IsAct g) :
    testSum (fun j => C*binKernel (j+1)-discount B D j) A N (fun d => mass k d g) ≤
      (C-(1-ε))*windowCap A N := by
  have hc : 1 ≤ C := by linarith
  by_cases hs : m ≤ A+325*N
  · refine (test_bound (fun j => sub_nonneg.mpr (discount_le hc hB hD j))
      hA hm (by omega) N hg).trans ?_
    rw [mul_comm (C-_)]
    have h := factor_bound (N := N) (A := A) (m := m) (by omega)
      (le_refl (1:ℝ)) (by rw [one_mul]; exact_mod_cast hs)
    simp only [one_pow, one_mul] at h
    refine (mul_le_mul_of_nonneg_left ?_ (supportFactor_pos m).le).trans
      (mul_le_mul_of_nonneg_right h (by linarith))
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    exact sub_le_sub (mul_le_of_le_one_right (by linarith) (binKernel_shift _))
      (discount_sum he hB (by omega) hl)
  rw [test_sub]
  refine (sub_le_self _ (test_nonneg (discount_nonneg B D) _ _
    (fun d => by unfold mass; positivity))).trans ?_
  refine (mul_le_mul_of_nonneg_left (far_window hA hk hm (by omega) hg)
    (by linarith : 0 ≤ C)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (windowCap_pos _ _).le

end
end ReluCube
