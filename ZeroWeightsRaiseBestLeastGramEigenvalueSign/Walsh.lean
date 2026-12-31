/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Gram
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

/-!
# The Walsh transform

A Boolean mask selects the coordinates in the character. The transform
uses counting measure, so the squared norm of a character is the number
of vertices. Orthogonality follows by multiplying the two-point sums.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

open Finset

variable {n : ℕ} {A : Set ℝ}

/-- Walsh character indexed by a Boolean mask. -/
noncomputable def chi (S x : Fin n → Bool) : ℝ :=
  ∏ i, if S i then sgn (x i) else 1

/-- Unnormalized Walsh coefficients. -/
noncomputable def coeff (f : (Fin n → Bool) → ℝ) (S : Fin n → Bool) : ℝ :=
  chi S ⬝ᵥ f

theorem chi_orthogonal (S T : Fin n → Bool) :
    chi S ⬝ᵥ chi T = if S = T then (2 : ℝ)^n else 0 := by
  let F := fun i (b : Bool) =>
    (if S i then sgn b else 1) * (if T i then sgn b else 1)
  have hf (i : Fin n) : (∑ b, F i b) = if S i = T i then 2 else 0 := by
    cases hs : S i <;> cases ht : T i <;> norm_num [F, hs, ht, sgn, Fintype.sum_bool]
  simp only [chi, dotProduct, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) F]
  simp_rw [hf]
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem chi_complete (x y : Fin n → Bool) :
    (∑ S, chi S x * chi S y) = if x = y then (2 : ℝ)^n else 0 := by
  let F := fun i (b : Bool) =>
    (if b then sgn (x i) else 1) * (if b then sgn (y i) else 1)
  have hf (i : Fin n) : (∑ b, F i b) = if x i = y i then 2 else 0 := by
    cases hx : x i <;> cases hy : y i <;> norm_num [F, hx, hy, sgn, Fintype.sum_bool]
  simp only [chi, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) F]
  simp_rw [hf]
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- Inversion with both transforms unnormalized. -/
theorem coeff_inverse (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ∑ S, chi S x * coeff f S = 2 ^ n * f x := by
  simp only [coeff, dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, chi_complete]
  simp

theorem coeff_parseval (f g : (Fin n → Bool) → ℝ) :
    coeff f ⬝ᵥ coeff g = 2 ^ n * (f ⬝ᵥ g) := by
  calc
    _ = ∑ S, ∑ x, chi S x * coeff f S * g x := by
      rw [dotProduct]
      refine sum_congr rfl fun S _ => ?_
      conv_lhs => rhs; unfold coeff dotProduct
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, coeff_inverse, mul_assoc, ← mul_sum, dotProduct]

/-- Section 1.1 in counting-measure normalization. -/
theorem Layer.walsh_upper (ν : Layer n A) (S : Fin n → Bool) :
    2 ^ n * ν.lamMin ≤ ∫ ω, ν.project (chi S) ω ^ 2 ∂ν.P := by
  let r := Real.sqrt ((2 : ℝ)^n)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = 2^n := Real.sq_sqrt (by positivity)
  have hv : (r⁻¹ • chi S) ⬝ᵥ (r⁻¹ • chi S) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, chi_orthogonal, ite_eq_left rfl, ← hr2]
    simp only [smul_eq_mul]
    field_simp
  have h := ν.lamMin_le _ hv
  rw [← ν.gram_form, mulVec_smul, smul_dotProduct, dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  rw [← ν.gram_form, ← hr2]
  field_simp at h
  linarith

/-- A diagonal action in Walsh coordinates gives the matching lower bound. -/
theorem leastRayleigh_lower (K : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (b : ℝ) (eigen : (Fin n → Bool) → ℝ) (hb : ∀ S, b ≤ eigen S)
    (hK : ∀ v S, coeff (K *ᵥ v) S = eigen S * coeff v S) :
    b ≤ leastRayleigh K := by
  let : Nonempty {v : (Fin n → Bool) → ℝ // v ⬝ᵥ v = 1} :=
    ⟨⟨Pi.single (fun _ => true) 1, by simp⟩⟩
  apply le_ciInf
  rintro ⟨v,hv⟩
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ)^n by positivity)
  calc
    _ = b * (coeff v ⬝ᵥ coeff v) := by rw [coeff_parseval, hv]; ring
    _ ≤ coeff v ⬝ᵥ coeff (K *ᵥ v) := by
      rw [dotProduct, dotProduct, mul_sum]
      refine sum_le_sum fun S _ => ?_
      rw [hK]
      nlinarith [mul_le_mul_of_nonneg_right (hb S) (sq_nonneg (coeff v S))]
    _ = _ := coeff_parseval _ _

end ReluCube
