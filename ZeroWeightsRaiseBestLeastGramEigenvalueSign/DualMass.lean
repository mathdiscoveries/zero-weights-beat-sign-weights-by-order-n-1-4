/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.UpperMass

/-!
# Summing pairs of degrees against a finite Abel kernel

The multiplier on the degree side separates from the factor depending
on the support. A shift of one index absorbs the loss at the boundary.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

/-- Binomial factor on the support side of the adjacent-degree inequality. -/
noncomputable def supportFactor (m : ℕ) : ℝ :=
  (2*(m:ℝ)+3)/(2*m+2) * (((m:ℝ)+1)*(2*m+1)*binKernel m)

/-- Reciprocal of the degree factor, used in the dual sum. -/
noncomputable def degreeFactor (a : ℕ) : ℝ :=
  4*((a:ℝ)+1)*(2*a+1)/binKernel a

theorem degreeFactor_pos (a : ℕ) : 0 < degreeFactor a :=
  div_pos (by positivity) (binKernel_pos a)

theorem supportFactor_pos (m : ℕ) : 0 < supportFactor m :=
  mul_pos (by positivity) (mul_pos (by positivity) (binKernel_pos m))

private theorem mass_factor (m a : ℕ) :
    degreeFactor a * evenMass m a = ((m:ℝ)+1)*(2*m+1)*binKernel m * binKernel (m-a) := by
  unfold degreeFactor evenMass
  have hp := binKernel_pos a
  field_simp

theorem pair_estimate {g : ℝ → ℝ} (hg : IsAct g) {m a k : ℕ} (hk : k=2*m+2 ∨ k=2*m+3)
    (ha : 0 < a) (ham : a ≤ m) :
    degreeFactor a * (mass k (2*a+2) g + mass k (2*a+3) g) ≤
      supportFactor m * binKernel (m-a-1) := by
  have hd := (degreeFactor_pos a).le
  have hs : ((m:ℝ)+1)*(2*m+1)*binKernel m ≤ supportFactor m := by
    exact le_mul_of_one_le_left (mul_nonneg (by positivity) (binKernel_pos m).le)
      (by rw [le_div_iff₀ (by positivity)]; linarith)
  rcases hk with rfl|rfl
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (binKernel_pos _).le)
    obtain rfl|hlt := ham.eq_or_lt
    · refine (mul_le_mul_of_nonneg_left (even_endpoint hg ha) hd).trans_eq ?_
      simp only [mass_factor, Nat.sub_self, Nat.zero_sub]
    refine (mul_le_mul_of_nonneg_left (even_pair hg hlt) hd).trans_eq ?_
    rw [mul_left_comm, mass_factor, mul_left_comm]
    congr 1
    have hb := binKernel_step (m-a-1)
    rw [show m-a-1+1=m-a by omega, Nat.cast_sub (by omega : 1 ≤ m-a),
      Nat.cast_sub ham, Nat.cast_one] at hb
    have hm : (a:ℝ)+1 ≤ m := by exact_mod_cast hlt
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]
    linear_combination 2 * hb
  · refine (mul_le_mul_of_nonneg_left (odd_pair hg ham) hd).trans ?_
    rw [mul_left_comm, mass_factor, ← mul_assoc, ← supportFactor]
    exact mul_le_mul_of_nonneg_left (binKernel_anti.antitone (Nat.sub_le _ _))
      (supportFactor_pos _).le

theorem dual_mass {g : ℝ → ℝ} (hg : IsAct g) {m A k : ℕ} (hk : k=2*m+2 ∨ k=2*m+3)
    (hA : 0 < A) (ham : A ≤ m) :
    (∑ j ∈ range (m-A+1), binKernel (j+1) * (degreeFactor (A+j) *
      (mass k (2*(A+j)+2) g + mass k (2*(A+j)+3) g))) ≤ supportFactor m := by
  apply le_trans _ (mul_le_of_le_one_right (supportFactor_pos m).le (binKernel_shift (m-A)))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [mul_left_comm (supportFactor m), Nat.sub_sub m A j]
  exact mul_le_mul_of_nonneg_left (pair_estimate hg hk (by omega) (by omega))
    (binKernel_pos _).le

end ReluCube
