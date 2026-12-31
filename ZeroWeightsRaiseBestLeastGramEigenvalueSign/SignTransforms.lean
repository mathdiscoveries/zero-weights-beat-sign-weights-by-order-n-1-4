/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Average
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Diagonal
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Domains

/-!
# Walsh coefficients for sign layers

A deterministic choice of signs multiplies the unnormalized transform by
one character. Adding a coordinate pairs a sum and a difference.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
variable {n : ℕ}

theorem degree_le (S : Fin n → Bool) : degree S ≤ n :=
  (sum_le_sum (fun i _ => show (if S i then 1 else 0) ≤ 1 by split <;> decide)).trans (by simp)

theorem mask_exists {d : ℕ} (hd : d ≤ n) : ∃ S : Fin n → Bool, degree S = d := by
  by_contra! h
  have hp : 0 < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  rw [← masks_choose] at hp
  have hz (S : Fin n → Bool) : atDegree d (degree S) = 0 := by simp [atDegree, h S]
  simp [hz] at hp

theorem raw_sign (e S : Fin n → Bool) (g : ℝ → ℝ) :
    raw (fun i => sgn (e i)) g S = chi S e * transform n (degree S) g := by
  induction n generalizing g with
  | zero => simp [raw, coeff, dotProduct, chi, degree, transform]
  | succ n ih =>
    obtain ⟨⟨b,T⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective S
    change raw _ _ (Fin.cons b T) = chi (Fin.cons b T) _ * transform _ (degree (Fin.cons b T)) _
    have hc : chi (Fin.cons b T) e =
        (if b then sgn (e 0) else 1) * chi T (fun i => e i.succ) := by
      unfold chi
      rw [Fin.prod_univ_succ]
      simp
    have hf : (fun t => g (sgn (e 0) + t) +
          (if b then -1 else 1) * g (-sgn (e 0) + t)) =
        fun t => (if b then sgn (e 0) else 1) * stepOp b g t := by
      funext t
      cases he : e 0 <;> cases b <;> simp [sgn, stepOp]; ring
    rw [raw_cons, hf, raw_scale, ih, hc, degree_cons, mul_assoc]
    cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using
        congrArg (fun x => (1:ℝ) * (chi T (fun i => e i.succ) * x))
          (transform_sum (degree_le T) g).symm
    · simp only [↓reduceIte, transform_succ]

theorem raw_sign_sq (w : Fin n → ℝ) (hw : ∀ i, w i ∈ ({-1,1} : Set ℝ))
    (S : Fin n → Bool) (g : ℝ → ℝ) :
    raw w g S ^ 2 = transform n (degree S) g ^ 2 := by
  let e := fun i => decide (w i = 1)
  have he : w = fun i => sgn (e i) := by
    funext i
    have h := hw i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h|h <;> norm_num [e, h, sgn]
  have hc : chi S e ^ 2 = 1 := by
    rw [chi, ← prod_pow]
    exact prod_eq_one fun i _ => by cases S i <;> cases h : e i <;> norm_num [sgn]
  rw [he, raw_sign, mul_pow, hc, one_mul]

theorem transform_pair {d : ℕ} (hd : d ≤ n) (g : ℝ → ℝ) :
    transform (n+1) d g ^ 2 + transform (n+1) (d+1) g ^ 2 =
      2 * (transform n d (fun t => g (1+t)) ^ 2 +
        transform n d (fun t => g (-1+t)) ^ 2) := by
  obtain ⟨S,hS⟩ := mask_exists hd
  rw [transform_succ, transform_sum hd, ← hS]
  have h (f : ℝ → ℝ) : transform n (degree S) f = raw (fun _ => 1) f S := by
    simpa [chi,sgn] using (raw_sign (fun _ => true) S f).symm
  simp only [h, raw, coeff, dotProduct, stepOp, ↓reduceIte, Bool.false_eq_true, one_mul,
    neg_mul, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib]
  ring

theorem sign_lower {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hn : 3 ≤ n) (b : ι → ℝ) (B : ℝ)
    (hb : ∀ d ≤ n, (Fintype.card ι : ℝ) * 2 ^ n * B ≤
      ∑ j, transform n d (fun t => max 0 (t - b j)) ^ 2) : B ≤ U n {-1,1} := by
  let w := fun (j : ι × (Fin n → Bool)) i => sgn (j.2 i)
  let g := fun (j : ι × (Fin n → Bool)) (t : ℝ) => max 0 (t - b j.1)
  have hw : ∀ j i, w j i ∈ ({-1,1} : Set ℝ) := by
    intro j i
    unfold w sgn
    split <;> simp
  have hg : ∀ j, IsAct (g j) := fun j => activation_rules.1 (b j.1)
  apply le_trans _ ((optima_spec n hn).2.1.1 (Set.mem_range_self (empirical w g hw hg)))
  exact empirical_diagonal w g hw hg
    (fun j S => transform n (degree S) (fun t => max 0 (t - b j)))
    (fun _ e S => raw_sign e S _) B (fun S => hb _ (degree_le S))

end ReluCube
