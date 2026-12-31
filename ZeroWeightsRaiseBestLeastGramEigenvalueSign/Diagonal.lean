/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Energy
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Empirical

/-!
# Diagonalizing a finite sign average

The signs run independently through the cube for every value of the
auxiliary index. Orthogonality cancels cross terms between masks.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

open Finset
variable {n : ℕ} {A : Set ℝ} {ι : Type} [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Nonempty ι]

theorem empirical_diagonal
    (w : ι × (Fin n → Bool) → Fin n → ℝ) (g : ι × (Fin n → Bool) → ℝ → ℝ)
    (hw : ∀ j i, w j i ∈ A) (hg : ∀ j, IsAct (g j))
    (a : ι → (Fin n → Bool) → ℝ)
    (ha : ∀ j e S, raw (w (j,e)) (g (j,e)) S = chi S e * a j S)
    (B : ℝ) (hb : ∀ S, (Fintype.card ι : ℝ) * 2 ^ n * B ≤ ∑ j, a j S ^ 2) :
    B ≤ (empirical w g hw hg).lamMin := by
  let f := fun (j : ι) (e x : Fin n → Bool) => g (j,e) (∑ i, w (j,e) i * sgn (x i))
  have he (j : ι) (S : Fin n → Bool) (v : (Fin n → Bool) → ℝ) :
      ∑ e, coeff (f j e) S * (f j e ⬝ᵥ v) = a j S ^ 2 * coeff v S := by
    have hf (e T : Fin n → Bool) : coeff (f j e) T = chi T e * a j T := ha j e T
    apply mul_left_cancel₀ (show (2 : ℝ)^n ≠ 0 by positivity)
    calc
      _ = ∑ e, ∑ T, chi S e * chi T e * (a j S * a j T * coeff v T) := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [mul_left_comm, ← coeff_parseval, dotProduct, mul_sum]
        refine sum_congr rfl fun T _ => ?_
        rw [hf, hf]
        ring
      _ = _ := by
        rw [sum_comm]
        have hc (T : Fin n → Bool) : ∑ e, chi S e * chi T e =
            if S = T then 2^n else 0 := chi_orthogonal S T
        simp_rw [← sum_mul, hc]
        simp [ite_mul, sq, mul_assoc]
  let N := (Fintype.card ι : ℝ) * 2 ^ n
  have hN : 0 < N := by unfold N; positivity
  refine leastRayleigh_lower _ B (fun S => N⁻¹ * ∑ j, a j S ^ 2) (fun S => ?_) ?_
  · rw [← div_eq_inv_mul, le_div_iff₀ hN, mul_comm]
    exact hb S
  intro v S
  have hk (x y) : (empirical w g hw hg).gram x y = N⁻¹ * ∑ j, ∑ e, f j e x * f j e y := by
    rw [empirical_gram, Fintype.sum_prod_type]
    simp [N, f]
  have hform : (empirical w g hw hg).gram *ᵥ v =
      N⁻¹ • ∑ j, ∑ e, (f j e ⬝ᵥ v) • f j e := by
    funext x
    simp only [mulVec, dotProduct, hk, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_assoc]
    rw [← mul_sum]
    congr 1
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun y _ => by ring
  rw [hform]
  simp only [coeff, dotProduct_smul, dotProduct_sum, smul_eq_mul, mul_assoc]
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change _ = a j S ^ 2 * coeff v S
  rw [← he]
  exact sum_congr rfl fun e _ => mul_comm _ _

end ReluCube
