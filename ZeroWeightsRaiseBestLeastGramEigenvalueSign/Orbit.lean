/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.SignTransforms
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Symmetry

/-!
# Uniform signs and permutations

A finite average over signed permutations eliminates the off-diagonal
entries and spreads each degree's energy equally among its masks.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
variable {n : ℕ}

theorem raw_flip (w : Fin n → ℝ) (g : ℝ → ℝ) (e S : Fin n → Bool) :
    raw (fun i => w i * sgn (e i)) g S = chi S e * raw w g S := by
  let f := fun x : Fin n → Bool => fun i => if e i then x i else !(x i)
  have hf : Function.Involutive f := by
    intro x
    funext i
    cases he : e i <;> simp [f,he]
  have he (x : Fin n → Bool) (i) : sgn (f x i) = sgn (e i) * sgn (x i) := by
    cases h : e i <;> cases h' : x i <;> norm_num [f,h,h',sgn]
  have hc (x : Fin n → Bool) : chi S (f x) = chi S e * chi S x := by
    simp only [chi, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases S i <;> simp [he]
  unfold raw coeff dotProduct
  rw [mul_sum]
  apply Fintype.sum_equiv hf.toPerm
  intro x
  change _ = chi S e * (chi S (f x) * g (∑ i, w i * sgn (f x i)))
  have hs : chi S e * chi S e = 1 := by
    rw [chi, ← prod_mul_distrib]
    exact prod_eq_one fun i _ => by cases S i <;> cases h : e i <;> norm_num [sgn]
  simp only [hc, he, ← mul_assoc, hs, one_mul]

theorem raw_permute (w : Fin n → ℝ) (g : ℝ → ℝ) (σ : Equiv.Perm (Fin n))
    (S : Fin n → Bool) :
    raw (w ∘ σ) g S = raw w g (S ∘ σ.symm) := by
  unfold raw coeff dotProduct
  apply Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool))
  intro x
  change chi S x * g _ = chi (S ∘ σ.symm) (x ∘ σ.symm) * g _
  congr 1
  · exact Fintype.prod_equiv σ _ _ (fun i => by simp)
  · congr 1
    exact Fintype.sum_equiv σ _ _ (fun i => by simp)

private theorem match_mask (S T : Fin n → Bool) (h : degree S = degree T) :
    ∃ σ : Equiv.Perm (Fin n), T ∘ σ = S := by
  classical
  have hn (u : Fin n → Bool) : Fintype.card {i // u i = true} = degree u := by
    rw [Fintype.card_subtype]
    simp [degree]
  let e : {i // S i = true} ≃ {i // T i = true} :=
    Fintype.equivOfCardEq (by rw [hn,hn,h])
  let f : {i // ¬ S i = true} ≃ {i // ¬ T i = true} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hn,hn,h])
  let σ := Equiv.subtypeCongr e f
  refine ⟨σ, funext fun i => ?_⟩
  change T (σ i) = S i
  by_cases hi : S i = true
  · have he : σ i = (e ⟨i,hi⟩).val := by simp [σ, Equiv.subtypeCongr, hi]
    rw [he,hi]
    exact (e ⟨i,hi⟩).property
  · have hf : σ i = (f ⟨i,hi⟩).val := by simp [σ, Equiv.subtypeCongr, hi]
    rw [hf, Bool.eq_false_iff.mpr hi]
    exact Bool.eq_false_iff.mpr (f ⟨i,hi⟩).property

theorem permute_energy (w : Fin n → ℝ) (g : ℝ → ℝ) (S : Fin n → Bool) :
    (n.choose (degree S) : ℝ) * (∑ σ : Equiv.Perm (Fin n), raw (w ∘ σ) g S ^ 2) =
      Fintype.card (Equiv.Perm (Fin n)) * energy w g (atDegree (degree S)) := by
  classical
  have hd (σ : Equiv.Perm (Fin n)) (T : Fin n → Bool) : degree (T ∘ σ) = degree T :=
    Equiv.sum_comp σ (fun i => if T i then 1 else 0)
  have he (T : Fin n → Bool) (h : degree S = degree T) :
      (∑ σ : Equiv.Perm (Fin n), raw (w ∘ σ) g S ^ 2) =
        ∑ σ : Equiv.Perm (Fin n), raw (w ∘ σ) g T ^ 2 := by
    obtain ⟨τ,rfl⟩ := match_mask S T h
    apply Fintype.sum_equiv (τ.equivCongr (Equiv.refl _))
    intro σ
    rw [raw_permute, raw_permute]
    congr 2
  rw [← masks_choose, sum_mul]
  calc
    _ = ∑ T, ∑ σ : Equiv.Perm (Fin n),
          atDegree (degree S) (degree T) * raw (w ∘ σ) g T ^ 2 := by
        refine sum_congr rfl fun T _ => ?_
        rw [← mul_sum]
        by_cases h : degree S = degree T
        · rw [he T h]
        simp [atDegree,Ne.symm h]
    _ = _ := by
        rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
        refine sum_congr rfl fun σ _ => ?_
        apply Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool))
        intro T
        rw [raw_permute, ← hd σ.symm T]
        rfl

end ReluCube
