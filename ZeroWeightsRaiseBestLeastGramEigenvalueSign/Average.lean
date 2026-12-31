/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Spectrum

/-!
# Bounds from degree averages

Averaging the Walsh tests gives a necessary condition at every degree.
When distinct characters are orthogonal for the Gram form and their
squared Gram norms depend only on degree, the conditions suffice as well.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
variable {n : ℕ} {A : Set ℝ}

theorem masks_choose (n d : ℕ) :
    ∑ S : Fin n → Bool, atDegree d (degree S) = n.choose d := by
  induction n generalizing d with
  | zero => cases d <;> simp [atDegree, degree]
  | succ n ih =>
    rw [sum_cube]
    cases d with
    | zero =>
      simp only [degree_cons, ↓reduceIte, Bool.false_eq_true, add_zero]
      rw [ih]
      simp [atDegree]
    | succ d =>
      have h (j : ℕ) : atDegree (d+1) (j+1) = atDegree d j := by simp [atDegree]
      simp only [degree_cons, ↓reduceIte, Bool.false_eq_true, add_zero, h, ih,
        Nat.choose_succ_succ, Nat.cast_add]

theorem Layer.expected_energy (ν : Layer n A) (c : ℕ → ℝ) :
    (∫ ω, energy (ν.w ω) (ν.g ω) c ∂ν.P) =
      ∑ S, c (degree S) * (chi S ⬝ᵥ (ν.gram *ᵥ chi S)) := by
  let f := fun (S : Fin n → Bool) ω => c (degree S) * ν.project (chi S) ω ^ 2
  have hi (S : Fin n → Bool) (_ : S ∈ univ) : Integrable (f S) ν.P :=
    (ν.project_integrable _).const_mul _
  change (∫ ω, ∑ S, f S ω ∂ν.P) = _
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun S _ => ?_
  unfold f
  rw [integral_const_mul, ν.gram_form]

theorem Layer.degree_upper (ν : Layer n A) (d : ℕ) :
    n.choose d * (2 ^ n * ν.lamMin) ≤
      ∫ ω, energy (ν.w ω) (ν.g ω) (atDegree d) ∂ν.P := by
  rw [ν.expected_energy, ← masks_choose, sum_mul]
  refine sum_le_sum fun S _ => ?_
  rw [ν.gram_form]
  exact mul_le_mul_of_nonneg_left (ν.walsh_upper S) (by unfold atDegree; split <;> simp)

theorem Layer.degree_iff (ν : Layer n A)
    (hoff : ∀ S T, S ≠ T → chi S ⬝ᵥ (ν.gram *ᵥ chi T) = 0)
    (hdiag : ∀ S T, degree S = degree T →
      chi S ⬝ᵥ (ν.gram *ᵥ chi S) = chi T ⬝ᵥ (ν.gram *ᵥ chi T)) (b : ℝ) :
    b ≤ ν.lamMin ↔ ∀ d ≤ n, n.choose d * (2 ^ n * b) ≤
      ∫ ω, energy (ν.w ω) (ν.g ω) (atDegree d) ∂ν.P := by
  constructor
  · intro hb d _
    exact le_trans (by gcongr) (ν.degree_upper d)
  intro hb
  let D := fun S => chi S ⬝ᵥ (ν.gram *ᵥ chi S)
  refine leastRayleigh_lower ν.gram b (fun S => D S / 2^n) ?_ ?_
  · intro S
    have hs : degree S ≤ n := (sum_le_sum
      (fun i _ => show (if S i then 1 else 0) ≤ 1 by split <;> decide)).trans (by simp)
    specialize hb _ hs
    have he (T : Fin n → Bool) :
        atDegree (degree S) (degree T) * (chi T ⬝ᵥ (ν.gram *ᵥ chi T)) =
          atDegree (degree S) (degree T) * D S := by
      unfold atDegree D
      split
      · rename_i h; rw [hdiag _ _ h]
      · simp
    rw [ν.expected_energy] at hb
    simp_rw [he] at hb
    rw [← sum_mul, masks_choose] at hb
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact le_of_mul_le_mul_left hb (by exact_mod_cast Nat.choose_pos hs)
  · intro v S
    have he (T : Fin n → Bool) :
        coeff (chi S ᵥ* ν.gram) T = if S = T then D S else 0 := by
      rw [coeff, dotProduct_comm, ← dotProduct_mulVec]
      split
      · subst T; rfl
      · exact hoff _ _ (by assumption)
    have hp := coeff_parseval (chi S ᵥ* ν.gram) v
    conv_lhs at hp => rw [dotProduct]
    simp only [he, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte] at hp
    change chi S ⬝ᵥ (ν.gram *ᵥ v) = _
    rw [dotProduct_mulVec, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
    exact hp.symm

end ReluCube
