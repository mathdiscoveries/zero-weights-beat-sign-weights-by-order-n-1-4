/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Spectrum
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Knots
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Knot reduction for arbitrary nonnegative degree weights

Two differences remove the affine part. The sampled second differences
expand in the interior hinges with coefficients of total absolute sum at
most one. This avoids extending the interpolation off the sampling grid.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset

/-- The central grid of possible signed sums on k coordinates. -/
def grid (k j : ℕ) : ℝ := 2 * (j : ℝ) - k

/-- The interior knots for k+2 coordinates form the grid for k. -/
noncomputable def hinge (k i : ℕ) (t : ℝ) := max 0 (t - grid k i)

private theorem step_expand {k m : ℕ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (h : ∀ j ≤ k+1, g (grid (k+1) j) = ∑ i ∈ range m, a i * f i (grid (k+1) j))
    (b : Bool) (j : ℕ) (hj : j ≤ k) :
    stepOp b g (grid k j) = ∑ i ∈ range m, a i * stepOp b (f i) (grid k j) := by
  have hp : 1 + grid k j = grid (k+1) (j+1) := by simp [grid]; ring
  have hn : -1 + grid k j = grid (k+1) j := by simp [grid]; ring
  simp only [stepOp, hp, hn, h (j+1) (by omega), h j (by omega), mul_sum]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem transform_expand {k m : ℕ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (h : ∀ j ≤ k, g (grid k j) = ∑ i ∈ range m, a i * f i (grid k j))
    (d : ℕ) (hd : d ≤ k) :
    transform k d g = ∑ i ∈ range m, a i * transform k d (f i) := by
  induction k generalizing g f d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hd
    simpa [grid, transform] using h 0 le_rfl
  | succ k ih =>
    cases d with
    | zero =>
      simp_rw [transform_sum (Nat.zero_le k)]
      exact ih (f := fun i => stepOp false (f i)) (step_expand h false) 0 (by omega)
    | succ d =>
      simp_rw [transform_succ]
      exact ih (f := fun i => stepOp true (f i)) (step_expand h true) d (by omega)

private theorem two_steps (g : ℝ → ℝ) (x : ℝ) :
    stepOp true (stepOp true g) x = g (x+2) - 2*g x + g (x-2) := by
  simp only [stepOp, ↓reduceIte]
  rw [show 1+(1+x) = x+2 by ring, show -1+(1+x) = x by ring,
    show 1+(-1+x) = x by ring, show -1+(-1+x) = x-2 by ring]
  ring

theorem hinge_steps (k i j : ℕ) :
    stepOp true (stepOp true (hinge k i)) (grid k j) = if i = j then 2 else 0 := by
  rw [two_steps]
  unfold hinge grid
  rcases lt_trichotomy i j with h|h|h
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [ite_eq_right h.ne, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · subst i
    simp
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [ite_eq_right h.ne', max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring

theorem transform_hinges (k d : ℕ) (hd : d ≤ k) (g : ℝ → ℝ) :
    transform (k+2) (d+2) g = ∑ i ∈ range (k+1),
      jump g (-((k : ℝ)+2)) i * transform (k+2) (d+2) (hinge k i) := by
  simp_rw [transform_succ]
  refine transform_expand (f := fun i => stepOp true (stepOp true (hinge k i)))
    (a := jump g (-((k : ℝ)+2))) ?_ d hd
  intro j hj
  simp_rw [hinge_steps, mul_ite, mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega)), two_steps]
  unfold jump grid
  push_cast
  ring_nf

private theorem energy_compare {m : ℕ} (k : ℕ) (g : ℝ → ℝ) (c : ℕ → ℝ)
    (hc : ∀ d, 0 ≤ c d) (a : ℕ → ℝ) (f : ℕ → ℝ → ℝ)
    (h : ∀ d ≤ k, c d ≠ 0 → transform k d g ^ 2 ≤
      ∑ i ∈ range m, a i * transform k d (f i) ^ 2) :
    fullEnergy k g c ≤ ∑ i ∈ range m, a i * fullEnergy k (f i) c := by
  induction k generalizing g c f with
  | zero =>
    by_cases h0 : c 0 = 0
    · simp [fullEnergy, h0]
    have hs := mul_le_mul_of_nonneg_left (h 0 le_rfl h0) (hc 0)
    simp only [transform, Nat.sub_zero, Function.iterate_zero, id_eq, mul_sum] at hs
    simp only [fullEnergy]
    exact hs.trans_eq (sum_congr rfl fun i _ => by ring)
  | succ k ih =>
    simp only [fullEnergy, mul_add, sum_add_distrib]
    apply add_le_add
    · refine ih _ (fun j => c (j+1)) (fun j => hc _) (fun i => stepOp true (f i)) ?_
      intro d hd hne
      simpa only [transform_succ] using h (d+1) (by omega) hne
    · refine ih _ c hc (fun i => stepOp false (f i)) ?_
      intro d hd hne
      simpa only [transform_sum hd] using h d (by omega) hne

theorem fullEnergy_nonneg (k : ℕ) (g : ℝ → ℝ) {c : ℕ → ℝ} (hc : ∀ d, 0 ≤ c d) :
    0 ≤ fullEnergy k g c := by
  induction k generalizing g c with
  | zero => exact mul_nonneg (hc 0) (sq_nonneg _)
  | succ k ih =>
    rw [fullEnergy]
    exact add_nonneg (ih _ (fun d => hc (d+1))) (ih _ hc)

/-- The squared form of the maximum over knots in (1), with counting normalization. -/
theorem knot_max (k : ℕ) {g : ℝ → ℝ} (hg : IsAct g) {c : ℕ → ℝ}
    (hc : ∀ d, 0 ≤ c d) (h0 : c 0 = 0) (h1 : c 1 = 0) :
    ∃ j ≤ k, fullEnergy (k+2) g c ≤ fullEnergy (k+2) (hinge k j) c := by
  let a := jump g (-((k : ℝ)+2))
  let F := fun i => fullEnergy (k+2) (hinge k i) c
  have ha : ∑ i ∈ range (k+1), |a i| ≤ 1 := hg.jump_bound _ _
  obtain ⟨j,hj,hm⟩ := exists_max_image (range (k+1)) F (nonempty_range_iff.mpr (by omega))
  refine ⟨j, by simpa using hj, ?_⟩
  calc
    _ ≤ ∑ i ∈ range (k+1), |a i| * F i := by
      refine energy_compare (k+2) g c hc (fun i => |a i|) (hinge k) ?_
      intro d hd hne
      match d with
      | 0 => exact (hne h0).elim
      | 1 => exact (hne h1).elim
      | d+2 =>
        let x := fun i => transform (k+2) (d+2) (hinge k i)
        rw [transform_hinges k d (by omega)]
        have hx (i) (_ : i ∈ range (k+1)) : 0 ≤ |a i| * x i ^ 2 := by positivity
        refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => abs_nonneg (a i)) hx ?_).trans
          (mul_le_of_le_one_left (sum_nonneg hx) ha)
        intro i _
        change (a i * x i)^2 ≤ |a i| * (|a i| * x i ^ 2)
        rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
    _ ≤ ∑ i ∈ range (k+1), |a i| * F j :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (abs_nonneg _)
    _ ≤ F j := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (fullEnergy_nonneg _ _ hc) ha

end ReluCube
