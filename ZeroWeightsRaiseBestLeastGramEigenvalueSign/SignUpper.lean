/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.SignTransforms
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Polynomial
public import Mathlib.Algebra.Polynomial.Expand

/-!
# Central masks for sign weights

In odd dimension the two binomial factors have exponents differing by one.
In even dimension use the same calculation on one fewer variable.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Polynomial Finset

/-- Middle binomial coefficient in row m, with real scalars. -/
noncomputable def middle (m : ℕ) : ℝ := m.choose (m/2)

theorem odd_coeff (m i : ℕ) :
    |(counts (2*m+1) m).coeff i| = (m.choose (i/2) : ℝ) := by
  let p := (X + C (-1) : ℝ[X])^m
  have he : counts (2*m+1) m = (X+1) * expand ℝ 2 p := by
    simp only [counts, show 2*m+1-m = m+1 by omega, p, map_pow, map_add,
      expand_X, expand_C, pow_succ (X + C (1:ℝ)) m, ← mul_assoc, ← mul_pow]
    rw [show (X + C (-1) : ℝ[X]) * (X + C 1) = X^2 + C (-1) by simp; ring, C_1,
      mul_comm]
  have h (j : ℕ) : |p.coeff j| = (m.choose j : ℝ) := by
    unfold p
    rw [coeff_X_add_C_pow, abs_mul, abs_pow]
    simp
  rw [he, add_mul, one_mul, coeff_add]
  cases i with
  | zero => simpa [coeff_expand (show 0 < 2 by decide)] using h 0
  | succ i =>
    rw [coeff_X_mul, coeff_expand (show 0 < 2 by decide), coeff_expand (show 0 < 2 by decide)]
    by_cases hi : 2 ∣ i
    · rw [ite_eq_left hi, ite_eq_right (show ¬2 ∣ i+1 by omega), add_zero, h,
        show (i+1)/2 = i/2 by omega]
    · rw [ite_eq_right hi, ite_eq_left (show 2 ∣ i+1 by omega), zero_add, h]

theorem odd_transform {g : ℝ → ℝ} (hg : IsAct g) (m : ℕ) (a : ℝ) :
    |transform (2*m+1+2) (m+2) (fun t => g (a+t))| ≤ 2 * middle m := by
  let k := 2*m+1
  let b := -((k:ℝ)+2)
  rw [transform_hinges _ _ (by omega)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (k+1), |jump g (a+b) i| * (2 * middle m) := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, hinge_coefficient (by omega) (by have h := mem_range.mp hi; omega),
        abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), odd_coeff]
      have hj : jump (fun t => g (a+t)) b i = jump g (a+b) i := by
        simp only [jump, add_assoc]
      rw [show jump (fun t => g (a+t)) (-(((2*m+1:ℕ):ℝ)+2)) i = _ from hj]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by unfold middle; exact_mod_cast Nat.choose_le_middle _ _) two_pos.le) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by unfold middle; positivity) (hg.jump_bound _ _)

theorem sign_odd_upper (m : ℕ) :
    U (2*m+3) {-1,1} ≤ (2 * middle m)^2 / 2^(2*m+3) := by
  obtain ⟨S,hS⟩ := mask_exists (show m+2 ≤ 2*m+3 by omega)
  refine (optima_spec _ (by omega)).2.1.2 ?_
  rintro _ ⟨ν,rfl⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (ν.walsh_upper S).trans ?_
  apply le_trans (integral_mono (ν.project_integrable _) (integrable_const ((2 * middle m)^2)) ?_)
  · simp
  intro ω
  change raw (ν.w ω) (ν.g ω) S ^ 2 ≤ _
  rw [raw_sign_sq _ (ν.w_mem ω), hS]
  apply sq_le_sq.mpr
  simpa only [zero_add] using (odd_transform (ν.g_act ω) m 0).trans (le_abs_self _)

theorem sign_even_upper (m : ℕ) :
    U (2*m+4) {-1,1} ≤ (2 * middle m)^2 / 2^(2*m+3) := by
  obtain ⟨S,hS⟩ := mask_exists (show m+2 ≤ 2*m+4 by omega)
  obtain ⟨T,hT⟩ := mask_exists (show m+3 ≤ 2*m+4 by omega)
  refine (optima_spec _ (by omega)).2.1.2 ?_
  rintro _ ⟨ν,rfl⟩
  have hp (ω : ν.Ω) : ν.project (chi S) ω ^ 2 + ν.project (chi T) ω ^ 2 ≤
      4 * (2 * middle m)^2 := by
    change raw (ν.w ω) (ν.g ω) S ^ 2 + raw (ν.w ω) (ν.g ω) T ^ 2 ≤ _
    rw [raw_sign_sq _ (ν.w_mem ω), raw_sign_sq _ (ν.w_mem ω), hS, hT,
      transform_pair (show m+2 ≤ 2*m+3 by omega)]
    have h (a : ℝ) := sq_le_sq.mpr ((odd_transform (ν.g_act ω) m a).trans (le_abs_self _))
    linarith only [h 1, h (-1)]
  have h := add_le_add (ν.walsh_upper S) (ν.walsh_upper T)
  rw [← integral_add (ν.project_integrable _) (ν.project_integrable _)] at h
  have hh := h.trans (integral_mono ((ν.project_integrable _).add (ν.project_integrable _))
    (integrable_const _) hp)
  rw [integral_const, probReal_univ, one_smul, pow_succ (2:ℝ) (2*m+3)] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh]

end ReluCube
