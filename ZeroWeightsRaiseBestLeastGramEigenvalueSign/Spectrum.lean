/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Energy
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Mass at one degree

The sum and difference operators commute. Pascal's identity then counts the
branches giving each squared coefficient in the full support recursion.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

/-- A mask weight selecting one degree. -/
def atDegree (d j : ℕ) : ℝ := if j = d then 1 else 0

/-- The unnormalized Walsh transform for d differences and k − d sums.
Only d ≤ k is needed for coefficients on the k-cube. -/
noncomputable def transform (k d : ℕ) (g : ℝ → ℝ) : ℝ :=
  (stepOp false)^[k-d] ((stepOp true)^[d] g) 0

theorem step_commute : Function.Commute (stepOp true) (stepOp false) := by
  intro g
  funext t
  simp [stepOp, ← add_assoc]
  ring

theorem transform_succ (k d : ℕ) (g : ℝ → ℝ) :
    transform (k+1) (d+1) g = transform k d (stepOp true g) := by
  simp only [transform, Nat.succ_sub_succ_eq_sub, Function.iterate_succ_apply]

theorem transform_sum {k d : ℕ} (hd : d ≤ k) (g : ℝ → ℝ) :
    transform (k+1) d g = transform k d (stepOp false g) := by
  unfold transform
  rw [show k+1-d = (k-d)+1 by omega, Function.iterate_succ_apply,
    (step_commute.iterate_left d) g]

theorem fullEnergy_zero (k : ℕ) (g : ℝ → ℝ) : fullEnergy k g (fun _ => 0) = 0 := by
  induction k generalizing g with
  | zero => simp [fullEnergy]
  | succ k ih => rw [fullEnergy, ih, ih, add_zero]

theorem fullEnergy_degree (k d : ℕ) (g : ℝ → ℝ) :
    fullEnergy k g (atDegree d) = k.choose d * transform k d g ^ 2 := by
  induction k generalizing d g with
  | zero => cases d <;> simp [fullEnergy, atDegree, transform]
  | succ k ih =>
    rw [fullEnergy]
    cases d with
    | zero =>
      rw [show (fun j => atDegree 0 (j+1)) = fun _ => 0 by funext j; simp [atDegree],
        fullEnergy_zero, zero_add, ih, transform_sum (Nat.zero_le k)]
      simp
    | succ d =>
      rw [show (fun j => atDegree (d+1) (j+1)) = atDegree d by funext j; simp [atDegree],
        ih, ih, Nat.choose_succ_succ, Nat.cast_add, add_mul]
      by_cases h : d+1 ≤ k
      · rw [← transform_succ, ← transform_sum h]
      · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_mul,
          transform_succ, zero_mul]

/-- Count the support by scanning the coordinates in the recursion order. -/
theorem energy_by_support {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i ∈ ({-1,0,1} : Set ℝ))
    (g : ℝ → ℝ) (c : ℕ → ℝ) :
    let k := Set.ncard {i | w i ≠ 0}
    energy w g c = 4 ^ (n-k) * fullEnergy k g c := by
  classical
  have he {m : ℕ} (u : Fin m → ℝ) :
      Set.ncard {i | u i ≠ 0} = ∑ i, if u i ≠ 0 then 1 else 0 := by
    have hs : {i | u i ≠ 0} = (↑(univ.filter (fun i => u i ≠ 0)) : Set (Fin m)) :=
      by ext; simp
    rw [hs, Set.ncard_coe_finset, ← sum_filter]
    simp
  dsimp only
  rw [he]
  induction n generalizing g c with
  | zero => simp [energy, degree, raw, coeff, dotProduct, chi, fullEnergy]
  | succ n ih =>
    let k := ∑ i : Fin n, if w i.succ ≠ 0 then 1 else 0
    have hk : k ≤ n := (sum_le_sum
      (fun (i : Fin n) _ => show (if w (Fin.succ i) ≠ 0 then 1 else 0) ≤ 1 by split <;> decide)).trans
      (by simp)
    specialize ih (fun i => w i.succ) (fun i => hw i.succ)
    rw [Fin.sum_univ_succ]
    change energy w g c = 4 ^ (n+1-((if w 0 ≠ 0 then 1 else 0)+k)) * fullEnergy ((if w 0 ≠ 0 then 1 else 0)+k) g c
    by_cases h0 : w 0 = 0
    · rw [ite_eq_right (not_not.mpr h0), zero_add, energy_zero _ _ _ h0, ih,
        show n+1-k = n-k+1 by omega, pow_succ]
      ring
    · have h := hw 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      have hs : w 0 = -1 ∨ w 0 = 1 := by tauto
      rw [ite_eq_left h0, add_comm 1, energy_sign _ _ _ hs, ih, ih, Nat.succ_sub_succ_eq_sub,
        fullEnergy, mul_add]

theorem degree_energy {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i ∈ ({-1,0,1} : Set ℝ))
    (g : ℝ → ℝ) (d : ℕ) :
    let k := Set.ncard {i | w i ≠ 0}
    energy w g (atDegree d) = 4 ^ (n-k) * (k.choose d * transform k d g ^ 2) := by
  rw [energy_by_support w hw]
  simp only [fullEnergy_degree]

end ReluCube
