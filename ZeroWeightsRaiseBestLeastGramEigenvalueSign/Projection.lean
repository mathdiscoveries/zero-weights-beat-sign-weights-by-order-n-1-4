/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Polynomial
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# A two-dimensional estimate for neighboring Walsh coefficients

Factor the generating polynomials with one common factor. Orthogonality
of the other factors permits a joint bound on the two coefficients.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset Polynomial

private theorem two_projections (s : Finset ℕ) (f u v : ℕ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : ∑ i ∈ s, u i ^ 2 = a) (hv : ∑ i ∈ s, v i ^ 2 = b)
    (h : ∑ i ∈ s, u i * v i = 0) :
    (∑ i ∈ s, u i * f i)^2 / a + (∑ i ∈ s, v i * f i)^2 / b ≤
      ∑ i ∈ s, f i ^ 2 := by
  let x := (∑ i ∈ s, u i * f i) / a
  let y := (∑ i ∈ s, v i * f i) / b
  have hp : 0 ≤ ∑ i ∈ s, (f i - x * u i - y * v i)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have he (i) : (f i - x * u i - y * v i)^2 = f i^2 + x^2 * u i^2 + y^2 * v i^2 +
      (2*x*y)*(u i * v i) - (2*x)*(u i * f i) - (2*y)*(v i * f i) := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu, hv, h, mul_zero, add_zero] at hp
  unfold x y at hp
  field_simp at hp ⊢
  linarith

/-- Squared coefficient norm through degree n. -/
noncomputable def sizeSq (n : ℕ) (p : ℝ[X]) : ℝ := ∑ i ∈ range (n+1), p.coeff i ^ 2

private theorem stretch (p q : ℝ[X]) {n m : ℕ} (hp : p.natDegree ≤ n) (hn : n ≤ m) :
    (∑ i ∈ range (m+1), p.coeff i * q.coeff i) =
      ∑ i ∈ range (n+1), p.coeff i * q.coeff i := by
  symm
  refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by simp only [mem_range] at hi; omega),
    zero_mul]

private theorem stretch_sq (p : ℝ[X]) {n m : ℕ} (hp : p.natDegree ≤ n) (hn : n ≤ m) :
    sizeSq m p = sizeSq n p := by
  simpa only [sizeSq, sq] using stretch p p hp hn

private theorem pairing (p q : ℝ[X]) {j m : ℕ} (hj : j ≤ m) :
    (∑ i ∈ range (m+1), p.coeff i * (if i ≤ j then q.coeff (j-i) else 0)) =
      (p*q).coeff j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [mul_ite, mul_zero, ← sum_filter]
  have h : (range (m+1)).filter (fun i => i ≤ j) = range (j+1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [h]

theorem coefficient_pair (p q r : ℝ[X]) {n k : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ k) (hr : r.natDegree ≤ k)
    (a : 0 < sizeSq k q) (b : 0 < sizeSq k r)
    (h : ∑ i ∈ range (k+1), q.coeff i * r.coeff i = 0) (j : ℕ) :
    (q*p).coeff j ^ 2 / sizeSq k q + (r*p).coeff j ^ 2 / sizeSq k r ≤ sizeSq n p := by
  let m := n+k+j
  let f := fun i => if i ≤ j then p.coeff (j-i) else 0
  have ht := two_projections (range (m+1)) f q.coeff r.coeff a b
    (stretch_sq _ hq (by unfold m; omega)) (stretch_sq _ hr (by unfold m; omega))
    ((stretch _ _ hq (by unfold m; omega)).trans h)
  unfold f at ht
  rw [pairing _ _ (by unfold m; omega), pairing _ _ (by unfold m; omega)] at ht
  refine ht.trans ?_
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ← sum_filter]
  have hs : (range (m+1)).filter (fun i => i ≤ j) = range (j+1) := by
    ext i
    simp only [mem_filter, mem_range]
    unfold m
    omega
  rw [hs, ← stretch_sq p hp (show n ≤ m by unfold m; omega)]
  have he := sum_range_reflect (fun i => p.coeff i ^ 2) (j+1)
  simp only [Nat.add_sub_cancel] at he
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by unfold m; omega))
    fun i _ _ => sq_nonneg _

end ReluCube
