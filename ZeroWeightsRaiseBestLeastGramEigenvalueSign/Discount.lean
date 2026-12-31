/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Uniform

/-!
# Removing a translated kernel from a window

Drop the first terms of the translated kernel so that the remaining
weights are bounded by a fixed multiple of the original weights.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

/-- A translate by B indices, truncated on the left at index D. -/
def discount (B D j : ℕ) := if D ≤ j then binKernel (j-B) else (0:ℝ)

theorem discount_nonneg (B D j : ℕ) : 0 ≤ discount B D j := by
  unfold discount
  split
  · exact (binKernel_pos _).le
  · exact le_rfl

theorem discount_le {B D : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hB : B < D) (hD : (D:ℝ)+1 ≤ C*((D:ℝ)-B)) (j : ℕ) :
    discount B D j ≤ C * binKernel (j+1) := by
  unfold discount
  split
  next hj =>
    have hh : 0 < ((j-B:ℕ):ℝ) := by exact_mod_cast (show 0 < j-B by omega)
    apply le_of_mul_le_mul_left _ hh
    have h : ∑ i ∈ range (j-B), binKernel i ≤ ∑ i ∈ range (j+1), binKernel i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => (binKernel_pos i).le
    rw [kernel_sum,kernel_sum] at h
    refine le_trans (b := (↑(j+1:ℕ):ℝ)*binKernel (j+1)) (by linarith) ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (binKernel_pos _).le
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : B ≤ j)]
    have : (D:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  exact mul_nonneg (by linarith) (binKernel_pos _).le

private theorem loss {q l : ℕ} {ε : ℝ} (he : 0 < ε)
    (hl : 4*(q:ℝ) ≤ ε^2*l) :
    2*(q:ℝ)*binKernel q*binKernel l ≤ ε := by
  have h := mul_le_mul_of_nonneg_right hl (sq_nonneg (binKernel l))
  have h₁ := mul_le_mul_of_nonneg_left (kernel_square l) (sq_nonneg ε)
  have h₂ := mul_le_mul_of_nonneg_left (kernel_square q) (sq_nonneg ε)
  have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) q)
    (sq_nonneg (ε*binKernel q - 2*binKernel l))
  apply le_of_mul_le_mul_left _ he
  linarith only [h,h₁,h₂,h₃]

theorem discount_sum {B D r : ℕ} {ε : ℝ} (he : 0 < ε)
    (hB : B < D) (hr : D ≤ r) (hl : 4*(↑(D-B:ℕ):ℝ) ≤ ε^2*↑(r-D:ℕ)) :
    1-ε ≤ ∑ j ∈ range (r+1), discount B D j * binKernel (r-j-1) := by
  have hp : (∑ i ∈ range (D-B), binKernel i*binKernel (r-B-i)) ≤ ε := by
    refine le_trans ?_ (loss he hl)
    rw [← kernel_sum, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (binKernel_anti.antitone (by omega)) (binKernel_pos _).le
  have h := binKernel_convolution (r-B)
  rw [show r-B+1=D-B+(r-D+1) by omega, sum_range_add] at h
  rw [show r+1=D+(r-D+1) by omega, sum_range_add]
  refine le_trans (b := ∑ i ∈ range (r-D+1),
    binKernel (D-B+i)*binKernel (r-B-(D-B+i))) (by linarith only [h,hp]) ?_
  refine le_add_of_nonneg_of_le (sum_nonneg fun j _ =>
    mul_nonneg (discount_nonneg _ _ _) (binKernel_pos _).le) ?_
  refine sum_le_sum fun i hi => ?_
  rw [discount, ite_eq_left (by omega : D ≤ D+i), show D+i-B=D-B+i by omega]
  exact mul_le_mul_of_nonneg_left (binKernel_anti.antitone (by omega)) (binKernel_pos _).le

end
end ReluCube
