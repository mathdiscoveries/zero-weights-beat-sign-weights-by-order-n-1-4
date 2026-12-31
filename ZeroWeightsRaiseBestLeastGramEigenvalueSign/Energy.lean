/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Walsh
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Reducing weighted spectral sums to a scalar recursion

Split off the first coordinate twice, once in the vertex sum and once in
the mask sum. An inactive coordinate contributes a factor of four in the
unnormalized squared coefficients. A sign contributes two shifted sums.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

open Finset
variable {n : ℕ}

/-- Number of selected coordinates in the mask. -/
def degree (S : Fin n → Bool) : ℕ := ∑ i, if S i then 1 else 0

/-- Unnormalized coefficient of a single neuron. -/
noncomputable def raw (w : Fin n → ℝ) (g : ℝ → ℝ) (S : Fin n → Bool) : ℝ :=
  coeff (fun x => g (∑ i, w i * sgn (x i))) S

/-- Weighted sum of squared unnormalized coefficients over masks. -/
noncomputable def energy (w : Fin n → ℝ) (g : ℝ → ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ S, c (degree S) * raw w g S ^ 2

theorem sum_cube (f : (Fin (n+1) → Bool) → ℝ) :
    ∑ S, f S = (∑ S : Fin n → Bool, f (Fin.cons true S)) +
      ∑ S : Fin n → Bool, f (Fin.cons false S) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem degree_cons (b : Bool) (S : Fin n → Bool) :
    degree (Fin.cons b S) = degree S + if b then 1 else 0 := by
  unfold degree
  rw [Fin.sum_univ_succ, add_comm]
  simp

/-- The two branches in the transform at one active weight. -/
noncomputable def stepOp (b : Bool) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g (1 + t) + (if b then -1 else 1) * g (-1 + t)

theorem raw_cons (w : Fin (n+1) → ℝ) (g : ℝ → ℝ) (b : Bool) (S : Fin n → Bool) :
    raw w g (Fin.cons b S) =
      raw (fun i => w i.succ) (fun t => g (w 0 + t) +
        (if b then -1 else 1) * g (-w 0 + t)) S := by
  unfold raw coeff dotProduct
  rw [sum_cube, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hc (a : Bool) : chi (Fin.cons b S) (Fin.cons a x) =
      (if b then sgn a else 1) * chi S x := by
    unfold chi
    rw [Fin.prod_univ_succ]
    simp
  have ht (a : Bool) : (∑ i, w i * sgn ((Fin.cons a x : Fin (n+1) → Bool) i)) =
      w 0 * sgn a + ∑ i, w i.succ * sgn (x i) := by
    rw [Fin.sum_univ_succ]
    simp
  simp only [hc, ht]
  cases b <;> simp [sgn] <;> ring

theorem raw_scale (w : Fin n → ℝ) (g : ℝ → ℝ) (S : Fin n → Bool) (a : ℝ) :
    raw w (fun t => a * g t) S = a * raw w g S := by
  unfold raw coeff dotProduct
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem energy_zero (w : Fin (n+1) → ℝ) (g : ℝ → ℝ) (c : ℕ → ℝ) (hw : w 0 = 0) :
    energy w g c = 4 * energy (fun i => w i.succ) g c := by
  unfold energy
  rw [sum_cube, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [raw_cons, raw_cons, hw, degree_cons, degree_cons]
  have ht : (fun t => g (0 + t) + (if true then (-1 : ℝ) else 1) * g (-0 + t)) =
      fun t => 0 * g t := by funext; simp
  have hf : (fun t => g (0 + t) + (if false then (-1 : ℝ) else 1) * g (-0 + t)) =
      fun t => 2 * g t := by funext; simp [two_mul]
  rw [ht, hf, raw_scale, raw_scale]
  simp
  ring

theorem energy_sign (w : Fin (n+1) → ℝ) (g : ℝ → ℝ) (c : ℕ → ℝ)
    (hw : w 0 = -1 ∨ w 0 = 1) :
    energy w g c = energy (fun i => w i.succ) (stepOp true g) (fun d => c (d+1)) +
      energy (fun i => w i.succ) (stepOp false g) c := by
  unfold energy
  rw [sum_cube, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [raw_cons, raw_cons, degree_cons, degree_cons]
  rcases hw with h|h
  · have ht : (fun t => g (-1 + t) + (if true then (-1 : ℝ) else 1) * g (- -1 + t)) =
        fun t => -1 * stepOp true g t := by funext; simp [stepOp]
    have hf : (fun t => g (-1 + t) + (if false then (-1 : ℝ) else 1) * g (- -1 + t)) =
        stepOp false g := by funext; simp [stepOp, add_comm]
    rw [h, ht, hf, raw_scale]
    simp
  · rw [h]
    rfl

/-- Scalar evaluation at support size k. Both branches use counting measure. -/
noncomputable def fullEnergy : ℕ → (ℝ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, g, c => c 0 * g 0 ^ 2
  | k+1, g, c => fullEnergy k (stepOp true g) (fun d => c (d+1)) +
      fullEnergy k (stepOp false g) c

theorem energy_reduce (w : Fin n → ℝ) (hw : ∀ i, w i ∈ ({-1,0,1} : Set ℝ)) :
    ∃ k ≤ n, ((∀ i, w i ≠ 0) → k = n) ∧
      ∀ g c, energy w g c = 4 ^ (n-k) * fullEnergy k g c := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun _ => rfl, fun g c => ?_⟩
    simp [energy, degree, raw, coeff, dotProduct, chi, fullEnergy]
  | succ n ih =>
    obtain ⟨k,hk,hfull,he⟩ := ih (fun i => w i.succ) (fun i => hw i.succ)
    have h := hw 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    by_cases h0 : w 0 = 0
    · refine ⟨k, by omega, fun hh => (hh 0 h0).elim, fun g c => ?_⟩
      rw [energy_zero _ _ _ h0, he, show n+1-k = n-k+1 by omega, pow_succ]
      ring
    · have hs : w 0 = -1 ∨ w 0 = 1 := by tauto
      refine ⟨k+1, by omega, fun hh => congrArg Nat.succ (hfull fun i => hh i.succ), fun g c => ?_⟩
      rw [energy_sign _ _ _ hs, he, he, fullEnergy, Nat.succ_sub_succ_eq_sub, mul_add]

/-- Sum the Rayleigh tests with any nonnegative degree weights. -/
theorem Layer.energy_upper {A : Set ℝ} (ν : Layer n A) (c : ℕ → ℝ)
    (hc : ∀ d, 0 ≤ c d) (B : ℝ) (hb : ∀ ω, energy (ν.w ω) (ν.g ω) c ≤ B) :
    (∑ S : Fin n → Bool, c (degree S)) * (2 ^ n * ν.lamMin) ≤ B := by
  let f := fun (S : Fin n → Bool) ω => c (degree S) * ν.project (chi S) ω ^ 2
  have hi (S : Fin n → Bool) (_ : S ∈ univ) : Integrable (f S) ν.P :=
    (ν.project_integrable _).const_mul _
  rw [sum_mul]
  calc
    _ ≤ ∑ S, ∫ ω, f S ω ∂ν.P := by
      refine sum_le_sum fun S _ => ?_
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (ν.walsh_upper S) (hc _)
    _ = ∫ ω, ∑ S, f S ω ∂ν.P := (integral_finsetSum _ hi).symm
    _ ≤ ∫ _ω, B ∂ν.P := integral_mono (integrable_finsetSum _ hi) (integrable_const B) hb
    _ = B := by simp

end ReluCube
