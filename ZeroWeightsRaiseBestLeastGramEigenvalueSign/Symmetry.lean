/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Five

/-!
# Symmetry of the five-dimensional mixture

Permute the omitted index and the signs together, then flip signs as needed.
This bijection preserves the bias label.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


namespace Five

private theorem align (u v : Fin 5 → ℝ)
    (hn : Set.ncard {i | u i ≠ 0} = Set.ncard {i | v i ≠ 0}) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i, u i ≠ 0 ↔ v (σ i) ≠ 0 := by
  classical
  let e : {i // u i ≠ 0} ≃ {i // v i ≠ 0} :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hn)
  have hn' : ({i | u i ≠ 0} : Set (Fin 5))ᶜ.ncard = ({i | v i ≠ 0} : Set (Fin 5))ᶜ.ncard := by
    rw [Set.ncard_compl, Set.ncard_compl, hn]
  let f : {i // ¬ u i ≠ 0} ≃ {i // ¬ v i ≠ 0} :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hn')
  let σ := Equiv.subtypeCongr e f
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : u i ≠ 0
  · have he : σ i = (e ⟨i,hi⟩).val := by simp [σ, Equiv.subtypeCongr, hi]
    rw [he]
    exact iff_of_true hi (e ⟨i,hi⟩).property
  · have hf : σ i = (f ⟨i,hi⟩).val := by simp [σ, Equiv.subtypeCongr, hi]
    rw [hf]
    exact iff_of_false hi (f ⟨i,hi⟩).property

theorem uniform (a : ℝ) (u v : Fin 5 → ℝ)
    (hu : ∀ i, u i ∈ ({-1, 0, 1} : Set ℝ)) (hv : ∀ i, v i ∈ ({-1, 0, 1} : Set ℝ))
    (hn : Set.ncard {i | u i ≠ 0} = Set.ncard {i | v i ≠ 0}) :
    law.P.real {ω | weight ω = u ∧ bias ω = a} =
      law.P.real {ω | weight ω = v ∧ bias ω = a} := by
  classical
  obtain ⟨σ,hσ⟩ := align u v hn
  let flip := fun i (b : Bool) => if u i = v (σ i) then b else !b
  have hi (i) (b : Bool) : flip i (flip i b) = b := by unfold flip; split <;> simp
  have hs (i) (b : Bool) : sgn b = u i ↔ sgn (flip i b) = v (σ i) := by
    specialize hu i
    specialize hv (σ i)
    specialize hσ i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with h|h|h <;> rcases hv with k|k|k <;> simp [h, k] at hσ <;>
      cases b <;> norm_num [flip, h, k, sgn]
  let τ : Equiv.Perm (Fin 5 → Bool) := {
    toFun := fun e j => flip (σ.symm j) (e (σ.symm j))
    invFun := fun e i => flip i (e (σ i))
    left_inv := fun e => by funext i; simp [hi]
    right_inv := fun e => by funext i; simp [hi] }
  have ht (e : Fin 5 → Bool) (i) : τ e (σ i) = flip i (e i) := by simp [τ]
  let ρ : Equiv.Perm Label := Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 5)) σ)
    (Equiv.refl (Fin 4))
  let π := Equiv.prodCongr ρ τ
  have hw (z : Sample) (i : Fin 5) : weight z i = u i ↔ weight (π z) (σ i) = v (σ i) := by
    rcases z with ⟨p|p,e⟩
    · change omitWeight p.2 e i = u i ↔ omitWeight (σ p.2) (τ e) (σ i) = v (σ i)
      simp only [omitWeight, σ.injective.eq_iff, ht]
      split
      · exact eq_comm.trans ((not_iff_not.mp (hσ i)).trans eq_comm)
      · exact hs i _
    · change sgn (e i) = u i ↔ sgn (τ e (σ i)) = v (σ i)
      rw [ht, hs]
  have he (z : Sample) : weight z = u ↔ weight (π z) = v := by
    constructor
    · intro h
      funext j
      obtain ⟨i,rfl⟩ := σ.surjective j
      exact (hw z i).mp (congrFun h i)
    · intro h
      exact funext fun i => (hw z i).mpr (congrFun h (σ i))
  rw [mass, mass]
  congr 1
  apply Fintype.sum_equiv π
  intro z
  have hb : bias (π z) = bias z := by rcases z with ⟨j|j,e⟩ <;> rfl
  simp only [Set.mem_ofPred_eq, hb, he]

end Five
end ReluCube
