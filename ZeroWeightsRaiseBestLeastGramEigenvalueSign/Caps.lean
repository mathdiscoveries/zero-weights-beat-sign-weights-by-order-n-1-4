/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Spike
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Energy

/-!
# Walsh coefficients of two high-threshold ReLU functions

At threshold n − 2 only the matching vertex is active. At threshold n − 4
the nearest neighbours contribute as well. Erasing a weight pairs vertices
that differ only in that coordinate.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

open Finset
variable {n : ℕ}

theorem raw_peak (e S : Fin n → Bool) :
    raw (fun i => sgn (e i)) (fun t => max 0 (t - ((n : ℝ) - 2))) S = chi S e * 2 := by
  simp [raw, coeff, dotProduct, vertex_relu, mul_ite]

theorem raw_mix (w : Fin n → ℝ) (f g : ℝ → ℝ) (S : Fin n → Bool) (a : ℝ) :
    raw w (fun t => f t + a * g t) S = raw w f S + a * raw w g S := by
  unfold raw coeff dotProduct
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem raw_near (e S : Fin n → Bool) :
    raw (fun i => sgn (e i)) (fun t => max 0 (t - ((n : ℝ) - 4))) S =
      chi S e * (4 + 2 * (n - 2 * (degree S : ℝ))) := by
  induction n with
  | zero => norm_num [raw, coeff, dotProduct, chi, degree]
  | succ n ih =>
    let s := fun i : Fin n => S i.succ
    let u := fun i : Fin n => e i.succ
    have hs : S = Fin.cons (S 0) s := (Fin.cons_self_tail S).symm
    have hc : chi S e = (if S 0 then sgn (e 0) else 1) * chi s u := by
      unfold chi
      rw [Fin.prod_univ_succ]
    have hd : degree S = degree s + (if S 0 then 1 else 0) := by
      exact (congrArg degree hs).trans (degree_cons _ _)
    have hr := raw_cons (fun i => sgn (e i)) (fun t => max 0 (t - (((n+1 : ℕ) : ℝ) - 4))) (S 0) s
    rw [← hs, raw_mix] at hr
    rw [hr, hc, hd]
    have ha (t : ℝ) : 1 + t - (((n+1 : ℕ) : ℝ) - 4) = t - (n - 4 : ℝ) := by push_cast; ring
    have hb (t : ℝ) : -1 + t - (((n+1 : ℕ) : ℝ) - 4) = t - (n - 2 : ℝ) := by push_cast; ring
    have h1 := ih u s
    have h2 := raw_peak u s
    unfold u at h1 h2
    cases he : e 0 <;> cases hS : S 0 <;>
      simp only [sgn, ↓reduceIte, Bool.false_eq_true, neg_neg, ha, hb] at h1 h2 ⊢ <;>
      rw [h1, h2] <;> simp [u] <;> ring

/-- Set the indicated coordinate to zero and use signs elsewhere. -/
def omitWeight (i : Fin (n+1)) (e : Fin (n+1) → Bool) (j : Fin (n+1)) : ℝ :=
  if j = i then 0 else sgn (e j)

theorem raw_omit (i : Fin (n+1)) (e S : Fin (n+1) → Bool) (g : ℝ → ℝ) :
    raw (omitWeight i e) g S = if S i then 0 else
      2 * raw (fun j => sgn (e (i.succAbove j))) g (fun j => S (i.succAbove j)) := by
  let s := fun j => S (i.succAbove j)
  let insert : Bool → (Fin n → Bool) → Fin (n+1) → Bool := fun b x => i.insertNth b x
  have hc (b : Bool) (x : Fin n → Bool) :
      chi S (insert b x) = (if S i then sgn b else 1) * chi s x := by
    unfold chi
    rw [Fin.prod_univ_succAbove _ i]
    simp [s, insert]
  have ht (b : Bool) (x : Fin n → Bool) :
      (∑ j, omitWeight i e j * sgn (insert b x j)) =
       ∑ j, sgn (e (i.succAbove j)) * sgn (x j) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp [insert, omitWeight]
  have he (f : (Fin (n+1) → Bool) → ℝ) :
      ∑ x, f x = (∑ x, f (insert true x)) + ∑ x, f (insert false x) := by
    rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) i) f,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rfl
  unfold raw coeff dotProduct
  rw [he, ← sum_add_distrib]
  simp only [hc, ht]
  cases h : S i <;> simp [s, sgn, two_mul, sum_add_distrib]

end ReluCube
