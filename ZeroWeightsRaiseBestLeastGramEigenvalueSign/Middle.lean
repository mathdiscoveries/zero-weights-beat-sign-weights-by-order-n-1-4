/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.SignUpper

/-!
# Minimum of the central coefficient

The operator 2X d/dX − (2m+1) acts as the identity at degree m+1.
Expanding its action on the two binomial factors gives a recurrence
in the number of differences.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Polynomial

/-- Central coefficient in the row with 2m+1 factors. -/
noncomputable def center (m d : ℕ) := (counts (2*m+1) d).coeff (m+1)

private theorem shift_factor (a : ℝ) (n : ℕ) :
    (X + X : ℝ[X]) * derivative ((X + C a)^n) =
    C (n:ℝ) * (X + C a)^n + C (n:ℝ) * ((X + C (-a)) * (X + C a)^(n-1)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, derivative_X_add_C, Nat.cast_succ, pow_succ, map_neg,
      Nat.add_sub_cancel]
    ring

theorem counts_recurrence (k d j : ℕ) (hd : d < k) :
    (2*((j:ℝ)+1)-k) * (counts k d).coeff (j+1) =
      (d:ℝ) * (counts k (d-1)).coeff (j+1) +
      ((k:ℝ)-d) * (counts k (d+1)).coeff (j+1) := by
  let p := counts k d
  have he : (X + X) * derivative p =
      C (d:ℝ) * p + C ((k-d:ℕ):ℝ) * p +
      (C (d:ℝ) * counts k (d-1) + C ((k-d:ℕ):ℝ) * counts k (d+1)) := by
    unfold p counts
    rw [derivative_mul, mul_add, ← mul_assoc, shift_factor, mul_left_comm (X+X),
      shift_factor, neg_neg, show k-(d+1) = k-d-1 by omega, pow_succ _ d]
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.add_sub_cancel, show k-d = k-(d+1)+1 by omega,
        pow_succ _ (k-(d+1))]
      ring
  rw [add_mul] at he
  have h := congrArg (fun q : ℝ[X] => q.coeff (j+1)) he
  simp only [coeff_add, coeff_X_mul, coeff_derivative, coeff_C_mul, Nat.cast_sub hd.le,
    p] at h
  linarith only [h]

private theorem center_rec (m d : ℕ) (hd : d < 2*m+1) :
    center m d = (d:ℝ) * center m (d-1) + ((2*m+1:ℝ)-d) * center m (d+1) := by
  have h := counts_recurrence (2*m+1) d m hd
  push_cast at h
  unfold center
  linarith only [h]

theorem center_step (m d : ℕ) (hd : d < 2*m+1) :
    if d % 2 = 0 then ((2*m+1:ℝ)-d) * center m (d+1) = ((d:ℝ)+1) * center m d
    else center m (d+1) = -center m d := by
  induction d with
  | zero => simpa using (center_rec m 0 hd).symm
  | succ d ih =>
    specialize ih (by omega)
    have h := center_rec m (d+1) hd
    rw [Nat.add_sub_cancel, Nat.cast_succ] at h
    rw [Nat.cast_succ]
    by_cases hpar : d % 2 = 0
    · rw [ite_eq_left hpar] at ih
      rw [ite_eq_right (show ¬(d+1)%2 = 0 by omega)]
      have hp : (d:ℝ)+1 < 2*m+1 := by exact_mod_cast hd
      apply mul_left_cancel₀ (sub_pos.mpr hp).ne'
      linarith only [h, ih]
    · rw [ite_eq_right hpar] at ih
      rw [ite_eq_left (show (d+1)%2 = 0 by omega)]
      rw [ih] at h ⊢
      linarith only [h]

theorem center_min (m d : ℕ) (hd : d ≤ 2*m+1) : middle m ≤ |center m d| := by
  have hmid : |center m m| = middle m := by
    rw [center, odd_coeff, middle]
    by_cases hm : (m+1)/2 = m/2
    · rw [hm]
    rw [show (m+1)/2 = m-m/2 by omega, Nat.choose_symm (by omega)]
  have hstep (i : ℕ) (hi : i < 2*m+1) :
      (i < m → |center m (i+1)| ≤ |center m i|) ∧
      (m ≤ i → |center m i| ≤ |center m (i+1)|) := by
    have h := center_step m i hi
    split at h
    · have hp : (i:ℝ) < 2*m+1 := by exact_mod_cast hi
      have ha := congrArg abs h
      rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hp), abs_of_pos (by positivity : 0 < (i:ℝ)+1)] at ha
      constructor
      · intro hil
        apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
        rw [ha]
        have hh : (i:ℝ) ≤ m := by exact_mod_cast hil.le
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      · intro hil
        apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
        rw [ha]
        have hh : (m:ℝ) ≤ i := by exact_mod_cast hil
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · simp [h]
  rw [← hmid]
  rcases le_total m d with h|h
  · induction d, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (ih (by omega)).trans ((hstep i hd).2 hi)
  · clear hd
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact ih.trans ((hstep i (by omega)).1 hi)

end ReluCube
