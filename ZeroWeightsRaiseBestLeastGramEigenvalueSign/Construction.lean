/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Orbit

/-!
# A sufficient condition on a finite list of support sizes and biases

Averaging the coordinates of the prescribed supports and then randomizing
the signs turns one inequality per degree into a realizable lower bound.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

theorem uniform_lower {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → Fin n → ℝ) (hw : ∀ j i, w j i ∈ ({-1,0,1} : Set ℝ))
    (b : ι → ℝ) (hb : ∀ j, b j ∈ ({0,1} : Set ℝ))
    (B : ℝ) (h : ∀ d ≤ n, n.choose d * ((Fintype.card ι : ℝ) * 2 ^ n * B) ≤
      ∑ j, energy (w j) (fun t => max 0 (t - b j)) (atDegree d)) :
    ∃ ν : Layer n {-1,0,1}, B ≤ ν.lamMin ∧
      ∃ β : ν.Ω → ℝ, Measurable β ∧
        ∀ ω, β ω ∈ ({0,1} : Set ℝ) ∧ ∀ t, ν.g ω t = max 0 (t - β ω) := by
  classical
  let : MeasurableSpace (ι × Equiv.Perm (Fin n)) := ⊤
  let : MeasurableSingletonClass (ι × Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  let W := fun (p : (ι × Equiv.Perm (Fin n)) × (Fin n → Bool)) i =>
    w p.1.1 (p.1.2 i) * sgn (p.2 i)
  let g := fun (j : ι) (t : ℝ) => max 0 (t - b j)
  let G := fun (p : (ι × Equiv.Perm (Fin n)) × (Fin n → Bool)) => g p.1.1
  have hW : ∀ p i, W p i ∈ ({-1,0,1} : Set ℝ) := by
    intro p i
    have hi := hw p.1.1 (p.1.2 i)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with hi|hi|hi <;> cases he : p.2 i <;> norm_num [W,hi,sgn,he]
  have hG : ∀ p, IsAct (G p) := fun p => activation_rules.1 (b p.1.1)
  refine ⟨empirical W G hW hG, ?_, fun p => b p.1.1, measurable_of_finite _,
    fun p => ⟨hb _, fun _ => rfl⟩⟩
  apply empirical_diagonal W G hW hG
    (fun p S => raw (w p.1 ∘ p.2) (g p.1) S)
    (fun p e S => raw_flip (w p.1 ∘ p.2) (g p.1) e S)
  intro S
  have hp : (0:ℝ) < n.choose (degree S) := by exact_mod_cast Nat.choose_pos (degree_le S)
  apply le_of_mul_le_mul_left _ hp
  rw [Fintype.sum_prod_type, mul_sum, Fintype.card_prod, Nat.cast_mul]
  simp only [permute_energy, ← mul_sum]
  convert mul_le_mul_of_nonneg_left (h _ (degree_le S))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Equiv.Perm (Fin n)))) using 1
  ring

theorem support_lower {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (k : ι → ℕ) (hk : ∀ j, k j ≤ n)
    (b : ι → ℝ) (hb : ∀ j, b j ∈ ({0,1} : Set ℝ))
    (B : ℝ) (h : ∀ d ≤ n, n.choose d * ((Fintype.card ι : ℝ) * 2 ^ n * B) ≤
      ∑ j, 4^(n-k j) * ((k j).choose d *
        transform (k j) d (fun t => max 0 (t - b j)) ^ 2)) :
    ∃ ν : Layer n {-1,0,1}, B ≤ ν.lamMin ∧
      ∃ β : ν.Ω → ℝ, Measurable β ∧
        ∀ ω, β ω ∈ ({0,1} : Set ℝ) ∧ ∀ t, ν.g ω t = max 0 (t - β ω) := by
  choose S hS using fun j => mask_exists (hk j)
  let w := fun j i => if S j i then (1:ℝ) else 0
  have hw : ∀ j i, w j i ∈ ({-1,0,1} : Set ℝ) := by
    intro j i
    unfold w
    split <;> simp
  refine uniform_lower w hw b hb B fun d hd => (h d hd).trans_eq ?_
  refine sum_congr rfl fun j _ => ?_
  have he : Set.ncard {i | w j i ≠ 0} = k j := by
    rw [← hS j, ← Set.fintypeCard_eq_ncard, Fintype.card_subtype]
    simp [w, degree]
  rw [degree_energy _ (hw j)]
  simp [he]

end ReluCube
