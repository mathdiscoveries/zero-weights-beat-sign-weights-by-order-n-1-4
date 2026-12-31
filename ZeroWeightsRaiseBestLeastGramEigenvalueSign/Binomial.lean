/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Average
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gaussian bounds for ratios of binomial coefficients

On the upper half of a row, compare each successive quotient with
exponentials using a common denominator on either side. The exponents
telescope as differences of squares.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real

private theorem choose_step (n i : ℕ) (hi : i < n) (hm : n/2 ≤ i)
    (L H : ℝ) (hl : 0 < L) (hl' : L ≤ n - (i:ℝ)) (hh : (i:ℝ) + 1 ≤ H) :
    let t := 2*(i:ℝ)+1-n
    (n.choose i : ℝ) ≤ (n.choose (i+1) : ℝ) * exp (t/L) ∧
    (n.choose (i+1) : ℝ) ≤ (n.choose i : ℝ) * exp (-t/H) := by
  have he := congrArg (fun r : ℕ => (r:ℝ)) (Nat.choose_succ_right_eq n i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le] at he
  have hm' : (n:ℝ) ≤ 2*i+1 := by exact_mod_cast (show n ≤ 2*i+1 by omega)
  have hi' : 0 < (i:ℝ)+1 := by positivity
  have hc : 0 < (n:ℝ)-i := hl.trans_le hl'
  have hh' := hi'.trans_le hh
  dsimp only
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hm') hl hl')) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    field_simp
    linarith
  · have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hm') hi' hh
    rw [neg_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg h)) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    field_simp
    linarith

/-- Difference between squared distances from the middle of row n. -/
noncomputable def offset (n i : ℕ) : ℝ :=
  ((i:ℝ) - n/2)^2 - (((n/2:ℕ):ℝ) - n/2)^2

theorem choose_window (n d : ℕ) (hd : n/2 ≤ d) (hd' : d ≤ n)
    (L H : ℝ) (hl : 0 < L) (hl' : L ≤ n - (d:ℝ) + 1) (hh : (d:ℝ) ≤ H) :
    (n.choose (n/2) : ℝ) * exp (-(offset n d)/L) ≤ n.choose d ∧
    (n.choose d : ℝ) ≤ (n.choose (n/2) : ℝ) * exp (-(offset n d)/H) := by
  induction d, hd using Nat.le_induction with
  | base => simp [offset]
  | succ i hi ih =>
    rw [Nat.cast_succ] at hl' hh
    obtain ⟨ha,hb⟩ := ih (by omega) (by linarith) (by linarith)
    obtain ⟨hc,he⟩ := choose_step n i hd' hi L H hl (by linarith) hh
    have ho : offset n (i+1) = offset n i + (2*(i:ℝ)+1-n) := by
      unfold offset
      rw [Nat.cast_succ]
      ring
    rw [ho, neg_add, add_div, add_div, exp_add, exp_add, ← mul_assoc, ← mul_assoc]
    constructor
    · rw [show -(2*(i:ℝ)+1-n)/L = -((2*(i:ℝ)+1-n)/L) by ring, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      exact ha.trans hc
    exact he.trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)

end ReluCube
