/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Norms

/-!
# Exact transforms at the two central biases

In odd dimension the sum of adjacent central coefficients reduces
to an even row. The recurrence then separates the two terms.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Polynomial

theorem odd_center {m a : ℕ} (ha : a ≤ m) :
    ((m:ℝ)+1) * center m (2*a+1) =
      (2*(a:ℝ)+1) * ((-1:ℝ)^a * sizeSq m (counts m a)) := by
  have he : counts (2*m+1) (2*a) + counts (2*m+1) (2*a+1) =
      X * counts (2*m) (2*a) + X * counts (2*m) (2*a) := by
    have h0 := counts_mul (show 2*a ≤ 2*m by omega) (show 0 ≤ 1 by omega)
    change counts (2*m) (2*a) * counts 1 0 = counts (2*m+1) (2*a) at h0
    rw [← h0, ← counts_mul (show 2*a ≤ 2*m by omega) (show 1 ≤ 1 by omega)]
    simp only [counts, pow_zero, pow_one, Nat.sub_self, Nat.sub_zero, map_neg, map_one]
    ring
  have he' := congrArg (fun p : ℝ[X] => p.coeff (m+1)) he
  simp only [coeff_add, coeff_X_mul, counts_central ha] at he'
  have hs := center_step m (2*a) (by omega)
  rw [ite_eq_left (by omega : 2*a%2 = 0)] at hs
  push_cast at hs
  unfold center at hs ⊢
  linarith only [hs, congrArg (fun t : ℝ => (2*(a:ℝ)+1)*t) he']

theorem even_bias_zero {m a : ℕ} (ha : a ≤ m) :
    transform (2*m+2) (2*a+2) (fun t => max 0 (t-0)) =
      2 * ((-1:ℝ)^a * sizeSq m (counts m a)) := by
  have he : (fun t : ℝ => max 0 (t-0)) = hinge (2*m) m := by
    have h : grid (2*m) m = 0 := by simp [grid]
    unfold hinge
    rw [h]
  rw [he, hinge_coefficient (by omega) (by omega), counts_central ha]

theorem odd_bias_one {m a : ℕ} (ha : a ≤ m) :
    ((m:ℝ)+1) * transform (2*m+3) (2*a+3) (fun t => max 0 (t-1)) =
      2 * ((2*(a:ℝ)+1) * ((-1:ℝ)^a * sizeSq m (counts m a))) := by
  have he : (fun t : ℝ => max 0 (t-1)) = hinge (2*m+1) (m+1) := by
    have h : grid (2*m+1) (m+1) = 1 := by simp [grid]; ring
    unfold hinge
    rw [h]
  rw [he, hinge_coefficient (show 2*a+1 ≤ 2*m+1 by omega) (by omega),
    mul_left_comm, ← odd_center ha]
  rfl

end ReluCube
