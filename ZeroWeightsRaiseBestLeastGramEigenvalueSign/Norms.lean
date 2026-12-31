/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Reversal
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Middle
public import Mathlib.Data.Nat.Choose.Central

/-!
# Norms of the two binomial factors

The central coefficient recurrence on an even row propagates the norm
from the vector with no differences.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Polynomial

theorem norm_step {m a : ℕ} (ha : a < m) :
    (2*((m:ℝ)-a)-1) * sizeSq m (counts m (a+1)) =
    (2*(a:ℝ)+1) * sizeSq m (counts m a) := by
  have h := counts_recurrence (2*m) (2*a+1) (m-1) (by omega)
  rw [show m-1+1=m by omega, Nat.add_sub_cancel, show 2*a+1+1=2*(a+1) by omega,
    counts_central ha.le, counts_central ha, pow_succ, Nat.cast_sub (show 1 ≤ m by omega)] at h
  push_cast at h
  apply mul_left_cancel₀ (show (-1:ℝ)^a ≠ 0 by simp)
  linarith only [h]

private theorem central_step (a : ℕ) :
    ((a:ℝ)+1) * (Nat.centralBinom (a+1):ℝ) =
      2 * (2*(a:ℝ)+1) * Nat.centralBinom a := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ a

theorem counts_norm (m a : ℕ) (ha : a ≤ m) :
    sizeSq m (counts m a) * (m.choose a:ℝ) =
      (Nat.centralBinom a:ℝ) * Nat.centralBinom (m-a) := by
  induction a with
  | zero =>
    have h := counts_central (Nat.zero_le m)
    simp only [Nat.mul_zero, pow_zero, one_mul] at h
    rw [← h]
    simp [counts, coeff_X_add_one_pow, Nat.centralBinom]
  | succ a ih =>
    let b := m-(a+1)
    have hb : m-a = b+1 := by unfold b; omega
    have h1 := norm_step ha
    have h2 := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq m a)
    have h3 : (m:ℝ)-a = (b:ℝ)+1 := by rw [← Nat.cast_sub (by omega : a ≤ m), hb]; simp
    rw [h3, show 2*((b:ℝ)+1)-1=2*b+1 by ring] at h1
    rw [hb] at h2
    push_cast at h2
    specialize ih (by omega)
    rw [hb] at ih
    change _ = _ * (Nat.centralBinom b:ℝ)
    apply mul_left_cancel₀ (show ((a:ℝ)+1)*(2*b+1) ≠ 0 by positivity)
    calc
      _ = ((2*(b:ℝ)+1)*sizeSq m (counts m (a+1))) *
          ((m.choose (a+1):ℝ)*(a+1:ℝ)) := by ring
      _ = (2*(a:ℝ)+1) * ((b:ℝ)+1) * (sizeSq m (counts m a) * (m.choose a:ℝ)) := by
        rw [h1, h2]; ring
      _ = (2*(a:ℝ)+1) * Nat.centralBinom a *
          (((b:ℝ)+1) * (Nat.centralBinom (b+1):ℝ)) := by rw [ih]; ring
      _ = ((a:ℝ)+1) * Nat.centralBinom (a+1) * (2*b+1:ℝ) * Nat.centralBinom b := by
        rw [central_step, central_step]; ring
      _ = _ := by ring

end ReluCube
