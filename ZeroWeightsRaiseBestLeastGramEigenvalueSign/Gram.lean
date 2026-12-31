/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Definitions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Gram quadratic forms

Testing the matrix on a direction amounts to integrating a squared
projection. This works even when weights and activations are dependent.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

variable {n : ℕ} {L : Set ℝ}

/-- Projection of the random feature onto a deterministic test vector. -/
noncomputable def Layer.project (ν : Layer n L) (v : (Fin n → Bool) → ℝ) (ω : ν.Ω) : ℝ :=
  v ⬝ᵥ (fun x => ν.feat x ω)

theorem Layer.project_memLp (ν : Layer n L) (v : (Fin n → Bool) → ℝ) :
    MemLp (ν.project v) 2 ν.P :=
  memLp_finsetSum (f := fun x ω => v x * ν.feat x ω) Finset.univ
    (fun x _ => (ν.sq_int x).const_mul _)

theorem Layer.project_integrable (ν : Layer n L) (v : (Fin n → Bool) → ℝ) :
    Integrable (fun ω => ν.project v ω ^ 2) ν.P := by
  simp only [sq]
  exact (ν.project_memLp v).integrable_mul (ν.project_memLp v)

/-- Section 1.1 before the choice of a character. -/
theorem Layer.gram_form (ν : Layer n L) (v : (Fin n → Bool) → ℝ) :
    v ⬝ᵥ (ν.gram *ᵥ v) = ∫ ω, ν.project v ω ^ 2 ∂ν.P := by
  have hrow (x : Fin n → Bool) :
      (ν.gram *ᵥ v) x = ∫ ω, ν.feat x ω * ν.project v ω ∂ν.P := by
    simp only [mulVec, gram, project, dotProduct, Finset.mul_sum]
    rw [integral_finsetSum _ (f := fun y ω => ν.feat x ω * (v y * ν.feat y ω)) (fun y _ =>
      (ν.sq_int x).integrable_mul ((ν.sq_int y).const_mul (v y)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp; ring)
  rw [dotProduct]
  simp_rw [hrow, ← integral_const_mul]
  rw [← integral_finsetSum _ (f := fun x ω => v x * (ν.feat x ω * ν.project v ω)) (fun x _ =>
    ((ν.sq_int x).integrable_mul (ν.project_memLp v)).const_mul (v x))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [sq, project, dotProduct, Finset.sum_mul, mul_assoc]

theorem Layer.lamMin_le (ν : Layer n L) (v : (Fin n → Bool) → ℝ) (hv : v ⬝ᵥ v = 1) :
    ν.lamMin ≤ ∫ ω, ν.project v ω ^ 2 ∂ν.P := by
  rw [← ν.gram_form]
  refine ciInf_le ?_ (⟨v, hv⟩ : {u : (Fin n → Bool) → ℝ // u ⬝ᵥ u = 1})
  refine ⟨0, ?_⟩
  rintro _ ⟨u, rfl⟩
  change 0 ≤ u.val ⬝ᵥ (ν.gram *ᵥ u.val)
  rw [ν.gram_form]
  exact integral_nonneg fun _ => sq_nonneg _

theorem leastRayleigh_smul (K : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    {r : ℝ} (hr : 0 ≤ r) : leastRayleigh (r • K) = r * leastRayleigh K := by
  simp only [leastRayleigh, Real.mul_iInf_of_nonneg hr, smul_mulVec, dotProduct_smul, smul_eq_mul]

end ReluCube
