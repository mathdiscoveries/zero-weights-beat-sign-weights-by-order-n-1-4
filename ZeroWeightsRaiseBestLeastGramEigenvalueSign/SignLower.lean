/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Middle

/-!
# Attainment and parity for sign weights

The nonnegative ReLU and its nonnegative first difference control the
two low degrees. For even dimensions average over the two translations
obtained by fixing the extra sign in the construction for odd dimensions.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

theorem transform_dom {n d : ℕ} (hd : d ≤ n) {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t) :
    |transform n d g| ≤ transform n 0 g := by
  obtain ⟨S,rfl⟩ := mask_exists hd
  have h (T : Fin n → Bool) : transform n (degree T) g = raw (fun _ => 1) g T := by
    simpa [chi,sgn] using (raw_sign (fun _ => true) T g).symm
  have h0 : degree (fun _ : Fin n => false) = 0 := by simp [degree]
  rw [h S, ← h0, h, raw, raw, coeff, coeff, dotProduct, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have hc : |chi S x| = 1 := by
    rw [chi, Finset.abs_prod]
    exact prod_eq_one fun i _ => by cases S i <;> cases hi : x i <;> simp [sgn]
  simp [abs_mul, hc, abs_of_nonneg (hg _), show chi (fun _ => false) x = 1 by simp [chi]]

theorem odd_relu (m d : ℕ) (hd : d ≤ 2*m+3) :
    2 * middle m ≤ |transform (2*m+3) d (fun t => max 0 (t-1))| := by
  let g := fun t : ℝ => max 0 (t-1)
  have hh (j : ℕ) (hj : j ≤ 2*m+1) :
      2 * middle m ≤ |transform (2*m+3) (j+2) g| := by
    have he : g = hinge (2*m+1) (m+1) := by
      have h : grid (2*m+1) (m+1) = 1 := by simp [grid]; ring
      unfold hinge g
      rw [h]
    rw [he, hinge_coefficient hj (by omega), abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (center_min _ _ hj) two_pos.le
  have h1 : 2 * middle m ≤ |transform (2*m+3) 1 g| := by
    have h := hh 0 (by omega)
    rw [transform_succ] at h ⊢
    refine h.trans ((transform_dom (show 1 ≤ 2*m+2 by omega) ?_).trans (le_abs_self _))
    intro t
    simp only [stepOp, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg, sub_nonneg, g]
    exact max_le_max le_rfl (by linarith)
  match d with
  | 0 => exact h1.trans ((transform_dom (by omega) (fun t => le_max_left _ _)).trans (le_abs_self _))
  | 1 => exact h1
  | j+2 => exact hh j (by omega)

theorem sign_odd_exact (m : ℕ) :
    U (2*m+3) {-1,1} = (2 * middle m)^2 / 2^(2*m+3) := by
  refine le_antisymm (sign_odd_upper _) (sign_lower (by omega) (fun _ : Unit => 1) _ ?_)
  intro d hd
  rw [Fintype.card_unit, Nat.cast_one, one_mul, mul_div_cancel₀ _ (by positivity)]
  simpa only [Fintype.sum_unique] using sq_le_sq.mpr
    ((abs_of_nonneg (by unfold middle; positivity : 0 ≤ 2 * middle m)).le.trans (odd_relu m d hd))

theorem sign_even_lower (m : ℕ) :
    (2 * middle (m+1))^2 / 2^(2*(m+1)+3) ≤ U (2*m+4) {-1,1} := by
  refine sign_lower (by omega) (fun b : Bool => if b then 0 else 2) _ ?_
  intro d hd
  let g := fun t : ℝ => max 0 (t-1)
  have h (j : ℕ) (hj : j ≤ 2*m+5) :
      (2 * middle (m+1))^2 ≤ transform (2*m+5) j g ^ 2 := by
    rw [show 2*m+5 = 2*(m+1)+3 by omega]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by unfold middle; positivity)]
    exact odd_relu _ _ (by omega)
  have hp := add_le_add (h d (by omega)) (h (d+1) (by omega))
  rw [transform_pair hd, show (fun t => g (1+t)) = (fun t => max 0 (t-0)) by
      funext t; unfold g; congr 1; ring,
    show (fun t => g (-1+t)) = (fun t => max 0 (t-2)) by funext t; unfold g; congr 1; ring] at hp
  rw [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat,
    show 2*(m+1)+3 = 2*m+4+1 by omega, pow_succ (2:ℝ) (2*m+4),
    mul_comm (2:ℝ) (2^(2*m+4)), mul_div_cancel₀ _ (by positivity)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  linarith only [hp]

end ReluCube
