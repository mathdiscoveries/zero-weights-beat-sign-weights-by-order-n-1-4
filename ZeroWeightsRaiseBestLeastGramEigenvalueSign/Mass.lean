/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Parity
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Convolution
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Product formula for the central degree mass

The even-support, even-degree contribution factors through the finite
Abel kernel. Passing from even to odd support and degree introduces
an explicit rational factor.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


noncomputable section

private theorem central_choose (m a : ℕ) (ha : a ≤ m) :
    ((2*m).choose (2*a):ℝ) * Nat.centralBinom a * Nat.centralBinom (m-a) =
      (Nat.centralBinom m:ℝ) * (m.choose a : ℝ)^2 := by
  have h (j : ℕ) : (Nat.centralBinom j:ℝ) =
      ((2*j).factorial:ℝ) / ((j.factorial:ℝ) * j.factorial) := by
    rw [Nat.centralBinom, Nat.cast_choose ℝ (show j ≤ 2*j by omega), show 2*j-j = j by omega]
  rw [h, h, h, Nat.cast_choose ℝ (show 2*a ≤ 2*m by omega), Nat.cast_choose ℝ ha,
    ← Nat.mul_sub_left_distrib]
  field_simp

theorem binomial_norm {m a : ℕ} (ha : a ≤ m) :
    ((2*m).choose (2*a):ℝ) * sizeSq m (counts m a)^2 =
      (Nat.centralBinom m:ℝ) * Nat.centralBinom a * Nat.centralBinom (m-a) := by
  have hp : 0 < (m.choose a:ℝ) := by exact_mod_cast Nat.choose_pos ha
  apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [mul_assoc, ← mul_pow, counts_norm m a ha]
  linear_combination ((Nat.centralBinom a:ℝ) * Nat.centralBinom (m-a)) * central_choose m a ha

/-- Mass in degree d on the k-dimensional active cube, using probability normalization. -/
def mass (k d : ℕ) (g : ℝ → ℝ) := (k.choose d:ℝ) * transform k d g ^ 2 / 4^k

/-- The contribution at even support 2m+2 and even degree 2a+2 with zero bias for a ≤ m. -/
def evenMass (m a : ℕ) : ℝ :=
  (((m:ℝ)+1)*(2*m+1)) / (4*((a:ℝ)+1)*(2*a+1)) *
    binKernel m * binKernel a * binKernel (m-a)

theorem choose_diag (n d : ℕ) :
    ((n+1).choose (d+1):ℝ) = ((n:ℝ)+1) * n.choose d / ((d:ℝ)+1) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast (Nat.add_one_mul_choose_eq n d).symm

theorem even_mass {m a : ℕ} (ha : a ≤ m) :
    mass (2*m+2) (2*a+2) (fun t => max 0 (t-0)) = evenMass m a := by
  have hs : ((-1:ℝ)^a)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  have he : (4:ℝ)^(2*m+2) = 4^m * 4^a * 4^(m-a) * 4^2 := by
    rw [← pow_add, ← pow_add, ← pow_add, show m+a+(m-a)+2 = 2*m+2 by omega]
  unfold mass evenMass binKernel
  rw [even_bias_zero ha, mul_pow, mul_pow, hs, one_mul, choose_diag (2*m+1) (2*a+1),
    choose_diag (2*m) (2*a), he]
  push_cast
  rw [show (2*(a:ℝ)+1+1) = 2*(a+1) by ring]
  conv_rhs =>
    rw [show ∀ r s t u v w y : ℝ, r * (s/t) * (u/v) * (w/y) = r*(s*u*w)/(t*v*y)
      from fun _ _ _ _ _ _ _ => by ring]
    rw [← binomial_norm ha]
  field_simp
  ring

theorem odd_mass {m a : ℕ} (ha : a ≤ m) :
    mass (2*m+3) (2*a+3) (fun t => max 0 (t-1)) =
      ((2*(m:ℝ)+3)/(2*a+3)) * ((2*a+1)/(2*(m+1)))^2 * evenMass m a := by
  have he : transform (2*m+3) (2*a+3) (fun t => max 0 (t-1)) =
      (2*(a:ℝ)+1)/(m+1) * transform (2*m+2) (2*a+2) (fun t => max 0 (t-0)) := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm _ ((m:ℝ)+1), odd_bias_one ha,
      even_bias_zero ha]
    ring
  rw [← even_mass ha]
  unfold mass
  rw [he, choose_diag (2*m+2) (2*a+2), pow_succ (4:ℝ) (2*m+2)]
  push_cast
  rw [show 2*(a:ℝ)+2+1 = 2*a+3 by ring]
  field_simp
  ring

end
end ReluCube
