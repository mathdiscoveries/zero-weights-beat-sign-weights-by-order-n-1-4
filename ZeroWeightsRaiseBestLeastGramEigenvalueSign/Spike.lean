/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Domains

/-!
# Sign layers with a single active vertex

For the bias n − 2 the Gram matrix is a scalar multiple of the identity.
This gives the sign constructions for all three small dimensions.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

variable {n : ℕ}

theorem vertex_relu (x y : Fin n → Bool) :
    max 0 ((∑ i, sgn (x i) * sgn (y i)) - ((n : ℝ) - 2)) =
      if x = y then 2 else 0 := by
  have hs : ∑ _i : Fin n, (1 : ℝ) = n := by simp
  by_cases h : x = y
  · subst y
    have ha (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]
    simp only [ha, hs, sub_sub_cancel, ↓reduceIte, max_eq_right two_pos.le]
  rw [ite_eq_right h, max_eq_left]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have ha : sgn (x i) * sgn (y i) = -1 := by
    cases hx : x i <;> cases hy : y i <;> simp [sgn, hx, hy] at hi ⊢
  have hb : (∑ j, (1 - sgn (x j) * sgn (y j))) ≥ 1 - sgn (x i) * sgn (y i) := by
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    cases x j <;> cases y j <;> norm_num [sgn]
  rw [Finset.sum_sub_distrib, hs, ha] at hb
  linarith

/-- Uniform signs with a high threshold. -/
theorem spike_attained (n : ℕ) {A : Set ℝ} (hA : ({-1, 1} : Set ℝ) ⊆ A) :
    ∃ ν : Layer n A, ν.lamMin = 4 / 2 ^ n := by
  let w := fun (x : Fin n → Bool) i => sgn (x i)
  let g := fun (_ : Fin n → Bool) (s : ℝ) => max 0 (s - ((n : ℝ) - 2))
  have hw : ∀ x i, w x i ∈ A := by
    intro x i
    apply hA
    cases hx : x i <;> simp [w, sgn, hx]
  have hg : ∀ x, IsAct (g x) := fun _ => activation_rules.1 _
  let ν := empirical w g hw hg
  have hK : ν.gram = ((4 : ℝ) / 2^n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
    ext x y
    rw [show ν = empirical w g hw hg from rfl, empirical_gram]
    simp only [w, g, vertex_relu, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp [div_eq_mul_inv]; ring
  refine ⟨ν, ?_⟩
  have : Nonempty {v : (Fin n → Bool) → ℝ // v ⬝ᵥ v = 1} :=
    ⟨⟨Pi.single (fun _ => true) 1, by simp⟩⟩
  rw [Layer.lamMin, hK, leastRayleigh_smul _ (by positivity)]
  have he (v : {v : (Fin n → Bool) → ℝ // v ⬝ᵥ v = 1}) : v.val ⬝ᵥ v.val = 1 := v.property
  simp only [leastRayleigh, one_mulVec, he, ciInf_const, mul_one]

end ReluCube
