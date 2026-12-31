/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.DualMass
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Limits

/-!
# Finite windows of adjacent degrees

The weighted Gram lower constraints imply a lower bound on the expected
charge of every finite window. A support below the starting degree
contributes zero.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

/-- Normalized multiplicity of a cube degree. -/
def frequency (n d : ℕ) : ℝ := (n.choose d:ℝ) / 2^n

/-- Weighted sum of pairs starting with degree 2A+2, with N pairs. -/
def window (A N : ℕ) (v : ℕ → ℝ) :=
  ∑ j ∈ range N, binKernel (j+1) * (degreeFactor (A+j) *
    (v (2*(A+j)+2) + v (2*(A+j)+3)))

theorem window_mono {v w : ℕ → ℝ} (h : ∀ d, v d ≤ w d) (A N : ℕ) :
    window A N v ≤ window A N w :=
  sum_le_sum fun _j _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (degreeFactor_pos _).le)
    (binKernel_pos _).le

theorem mass_zero {k d : ℕ} (h : k < d) (g : ℝ → ℝ) : mass k d g = 0 := by
  simp [mass, Nat.choose_eq_zero_of_lt h]

theorem window_zero {A k : ℕ} (hk : k < 2*A+2) (N : ℕ) (g : ℝ → ℝ) :
    window A N (fun d => mass k d g) = 0 := by
  refine sum_eq_zero fun j _ => ?_
  dsimp only
  rw [mass_zero (by omega : k < 2*(A+j)+2), mass_zero (by omega : k < 2*(A+j)+3)]
  ring

theorem window_bound {A k m : ℕ} (hA : 0 < A) (hk : k=2*m+2 ∨ k=2*m+3)
    (N : ℕ) {g : ℝ → ℝ} (hg : IsAct g) :
    window A N (fun d => mass k d g) ≤ supportFactor m := by
  by_cases ha : A ≤ m
  · refine le_trans ?_ (dual_mass hg hk hA ha)
    unfold window
    rcases le_total N (m-A+1) with h|h
    · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
      intro j _ _
      have h1 := binKernel_pos (j+1)
      have h2 := degreeFactor_pos (A+j)
      unfold mass
      positivity
    · apply le_of_eq
      symm
      apply sum_subset (range_mono h)
      intro j _ hj
      rw [mem_range] at hj
      rw [mass_zero (by omega : k < 2*(A+j)+2), mass_zero (by omega : k < 2*(A+j)+3)]
      ring
  rw [window_zero (by omega : k < 2*A+2)]
  exact (supportFactor_pos _).le

variable {n : ℕ}

/-- Support size as an index for the active cube. -/
def Layer.active (ν : Layer n {-1,0,1}) (ω : ν.Ω) :=
  Set.ncard {i | ν.w ω i ≠ 0}

theorem Layer.active_le (ν : Layer n {-1,0,1}) (ω : ν.Ω) : ν.active ω ≤ n := by
  simpa [Layer.active] using Set.ncard_le_card {i | ν.w ω i ≠ 0}

theorem Layer.mass_eq (ν : Layer n {-1,0,1}) (ω : ν.Ω) (d : ℕ) :
    mass (ν.active ω) d (ν.g ω) = energy (ν.w ω) (ν.g ω) (atDegree d) / 4^n := by
  have h := degree_energy (ν.w ω) (ν.w_mem ω) (ν.g ω) d
  change energy _ _ _ = 4^(n-ν.active ω) * _ at h
  have hp : (4:ℝ)^n = 4^(n-ν.active ω) * 4^(ν.active ω) := by
    rw [← pow_add, Nat.sub_add_cancel (ν.active_le ω)]
  rw [h, hp, mass, mul_div_mul_left _ _ (by positivity)]
  rfl

theorem Layer.integrable_mass (ν : Layer n {-1,0,1}) (d : ℕ) :
    Integrable (fun ω => mass (ν.active ω) d (ν.g ω)) ν.P := by
  simp only [ν.mass_eq]
  exact (integrable_finsetSum _ (fun S _ =>
    (ν.project_integrable (chi S)).const_mul (atDegree d (degree S)))).div_const _

theorem Layer.mean_mass (ν : Layer n {-1,0,1}) (d : ℕ) :
    frequency n d * ν.lamMin ≤ ∫ ω, mass (ν.active ω) d (ν.g ω) ∂ν.P := by
  simp only [ν.mass_eq, integral_div, frequency]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (ν.degree_upper d)
    (show (0:ℝ) ≤ 4^n by positivity))
  rw [show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
  field_simp

theorem Layer.window_test (ν : Layer n {-1,0,1}) (A N : ℕ)
    (F : ν.Ω → ℝ) (hi : Integrable F ν.P)
    (hb : ∀ ω, window A N (fun d => mass (ν.active ω) d (ν.g ω)) ≤ F ω) :
    window A N (frequency n) * ν.lamMin ≤ ∫ ω, F ω ∂ν.P := by
  let v := fun ω d => mass (ν.active ω) d (ν.g ω)
  have h (j : ℕ) (_ : j ∈ range N) : Integrable (fun ω => binKernel (j+1) *
      (degreeFactor (A+j) * (v ω (2*(A+j)+2) + v ω (2*(A+j)+3)))) ν.P :=
    (((ν.integrable_mass _).add (ν.integrable_mass _)).const_mul _).const_mul _
  refine le_trans ?_ (integral_mono (integrable_finsetSum _ h) hi hb)
  rw [integral_finsetSum _ h, window, sum_mul]
  refine sum_le_sum fun j _ => ?_
  unfold v
  rw [integral_const_mul, integral_const_mul, integral_add (ν.integrable_mass _)
    (ν.integrable_mass _), mul_assoc, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (ν.mean_mass _) (ν.mean_mass _))
      (degreeFactor_pos _).le) (binKernel_pos _).le

theorem Layer.tail_test (ν : Layer n {-1,0,1}) (A N : ℕ) (B : ℝ)
    (hb : ∀ k, 2*A+2 ≤ k → k ≤ n → ∀ g, IsAct g → window A N (fun d => mass k d g) ≤ B) :
    window A N (frequency n) * ν.lamMin ≤
      ν.P.real {ω | (↑(2*A+2:ℕ) : ℝ) ≤ ν.nnz ω} * B := by
  let E := {ω | (↑(2*A+2:ℕ) : ℝ) ≤ ν.nnz ω}
  have he : MeasurableSet E := measurableSet_le measurable_const ν.nnz_measurable
  rw [← smul_eq_mul (ν.P.real E) B, ← integral_indicator_const B he]
  apply ν.window_test A N _ ((integrable_const B).indicator he)
  intro ω
  have hh : ω ∈ E ↔ 2*A+2 ≤ ν.active ω := Nat.cast_le (α := ℝ)
  by_cases h : ω ∈ E
  · rw [Set.indicator_of_mem h]
    exact hb _ (hh.mp h) (ν.active_le ω) _ (ν.g_act ω)
  rw [Set.indicator_of_notMem h, window_zero (lt_of_not_ge (mt hh.mpr h))]

end
end ReluCube
