/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Energy
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Knots
public import Mathlib.Tactic.IntervalCases

/-!
# Dual certificates in dimensions three through five

All weights here are per mask. The certificates only require degrees
three through five. Grid variation controls their values on arbitrary
activations including those with unbounded affine part.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

open Finset

/-- Each mask of degree three has unit weight. -/
def third (d : ℕ) : ℝ := if d = 3 then 1 else 0

/-- Integer scaling of the dual weights per mask for dimension five. -/
def dual (d : ℕ) : ℝ := if d = 3 then 27 else if d = 4 then 36 else if d = 5 then 14 else 0

private theorem small_zero (g : ℝ → ℝ) (k : ℕ) (hk : k ≤ 2) (c : ℕ → ℝ)
    (hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) : fullEnergy k g c = 0 := by
  interval_cases k <;> norm_num [fullEnergy, hc.1, hc.2.1, hc.2.2]

set_option maxHeartbeats 800000 in
private theorem energy_three (g : ℝ → ℝ) (c : ℕ → ℝ)
    (hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) :
    fullEnergy 3 g c = 4 * c 3 * (jump g (-3) 1 - jump g (-3) 0)^2 := by
  norm_num [fullEnergy, stepOp, jump, hc.1, hc.2.1, hc.2.2]
  ring

set_option maxHeartbeats 1600000 in
private theorem energy_four (g : ℝ → ℝ) (c : ℕ → ℝ)
    (hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) :
    fullEnergy 4 g c = 16 * c 3 * (jump g (-4) 2 - jump g (-4) 0)^2 +
      4 * c 4 * (jump g (-4) 0 - 2 * jump g (-4) 1 + jump g (-4) 2)^2 := by
  norm_num [fullEnergy, stepOp, jump, hc.1, hc.2.1, hc.2.2]
  ring

set_option maxHeartbeats 4200000 in
private theorem energy_five (g : ℝ → ℝ) (c : ℕ → ℝ)
    (hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) :
    fullEnergy 5 g c =
      40 * c 3 * (jump g (-5) 3 + jump g (-5) 2 - jump g (-5) 1 - jump g (-5) 0)^2 +
      20 * c 4 * (jump g (-5) 3 - jump g (-5) 2 - jump g (-5) 1 + jump g (-5) 0)^2 +
      4 * c 5 * (jump g (-5) 3 - 3 * jump g (-5) 2 + 3 * jump g (-5) 1 - jump g (-5) 0)^2 := by
  norm_num [fullEnergy, stepOp, jump, hc.1, hc.2.1, hc.2.2]
  ring

private theorem three_bound {g : ℝ → ℝ} (hg : IsAct g) (c : ℕ → ℝ)
    (hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) (h3 : 0 ≤ c 3) :
    fullEnergy 3 g c ≤ 4 * c 3 := by
  rw [energy_three g c hc]
  apply mul_le_of_le_one_right (by positivity)
  have h := hg.jump_bound (-3) 2
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at h
  rw [← sq_abs]
  have ha := abs_sub_le (jump g (-3) 1) 0 (jump g (-3) 0)
  simp only [sub_zero, zero_sub, abs_neg] at ha
  exact pow_le_one₀ (abs_nonneg _) (by linarith)

private theorem four_third {g : ℝ → ℝ} (hg : IsAct g) : fullEnergy 4 g third ≤ 16 := by
  rw [energy_four g third (by norm_num [third])]
  norm_num [third]
  have h := hg.jump_bound (-4) 3
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at h
  have ha := abs_sub_le (jump g (-4) 2) 0 (jump g (-4) 0)
  simp only [sub_zero, zero_sub, abs_neg] at ha
  have hu : |jump g (-4) 2 - jump g (-4) 0| ≤ 1 := by
    linarith [abs_nonneg (jump g (-4) 1)]
  have hs := pow_le_one₀ (abs_nonneg _) hu (n := 2)
  rw [sq_abs] at hs
  linarith

private theorem four_quad (x y z : ℝ) (h : |x| + |y| + |z| ≤ 1) :
    3 * (z-x)^2 + (x-2*y+z)^2 ≤ 4 := by
  have h' (a b : ℝ) : -a*b ≤ |a| * |b| := by
    rw [neg_mul, ← abs_mul]
    exact neg_le_abs _
  have hs := pow_le_one₀ (show 0 ≤ |x| + |y| + |z| by positivity) h (n := 2)
  nlinarith only [hs, sq_abs x, sq_abs y, sq_abs z, h' x y, h' x z, h' y z,
    mul_nonneg (abs_nonneg x) (abs_nonneg y), mul_nonneg (abs_nonneg x) (abs_nonneg z),
    mul_nonneg (abs_nonneg y) (abs_nonneg z)]

private theorem four_dual {g : ℝ → ℝ} (hg : IsAct g) : fullEnergy 4 g dual ≤ 576 := by
  have h := hg.jump_bound (-4) 3
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at h
  rw [energy_four g dual (by norm_num [dual])]
  norm_num [dual]
  linarith [four_quad _ _ _ h]

private theorem five_quad (x y z u : ℝ) (h : |x| + |y| + |z| + |u| ≤ 1) :
    (u+z-y-x)^2 ≤ 1 ∧ (u-z-y+x)^2 ≤ 1 ∧ (u-3*z+3*y-x)^2 ≤ 9 := by
  have h1 : |u+z-y-x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [neg_le_abs x, le_abs_self x, neg_le_abs y, le_abs_self y,
      neg_le_abs z, le_abs_self z, neg_le_abs u, le_abs_self u]
  have h2 : |u-z-y+x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [neg_le_abs x, le_abs_self x, neg_le_abs y, le_abs_self y,
      neg_le_abs z, le_abs_self z, neg_le_abs u, le_abs_self u]
  have h3 : |u-3*z+3*y-x| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [neg_le_abs x, le_abs_self x, neg_le_abs y, le_abs_self y,
      neg_le_abs z, le_abs_self z, neg_le_abs u, le_abs_self u]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
  · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
  · rw [← sq_abs, show (9 : ℝ) = 3^2 by norm_num]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 _

private theorem five_bound {g : ℝ → ℝ} (hg : IsAct g) :
    fullEnergy 5 g third ≤ 40 ∧ fullEnergy 5 g dual ≤ 2304 := by
  have h := hg.jump_bound (-5) 4
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at h
  obtain ⟨ha,hb,hc⟩ := five_quad _ _ _ _ h
  rw [energy_five g third (by norm_num [third]), energy_five g dual (by norm_num [dual])]
  norm_num [third, dual]
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (jump g (-5) 3 + jump g (-5) 2 - jump g (-5) 1 - jump g (-5) 0 + 1), sq_nonneg (jump g (-5) 3 + jump g (-5) 2 - jump g (-5) 1 - jump g (-5) 0 - 1)]
  · linarith


private noncomputable def countMasks (n : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S : Fin n → Bool, c (degree S)

private theorem count_succ (n : ℕ) (c : ℕ → ℝ) :
    countMasks (n+1) c = countMasks n (fun d => c (d+1)) + countMasks n c := by
  unfold countMasks
  rw [sum_cube]
  simp only [degree_cons, ↓reduceIte, Bool.false_eq_true, add_zero]

private theorem count_zero (c : ℕ → ℝ) :
    countMasks 0 c = c 0 := by simp [countMasks, degree]

theorem ternary_three_upper (ν : Layer 3 {-1,0,1}) : ν.lamMin ≤ 1 / 2 := by
  have hc : ∀ d, 0 ≤ third d := by intro d; unfold third; split <;> norm_num
  have hu : ∀ ω, energy (ν.w ω) (ν.g ω) third ≤ 4 := by
    intro ω
    obtain ⟨k,hk,_,he⟩ := energy_reduce _ (ν.w_mem ω)
    rw [he]
    by_cases h : k ≤ 2
    · rw [small_zero _ _ h _ (by norm_num [third])]
      norm_num
    have h3 := three_bound (ν.g_act ω) third (by norm_num [third]) (hc 3)
    rw [show k = 3 by omega]
    simpa [third] using h3
  have h := ν.energy_upper third hc 4 hu
  have hs : (∑ S : Fin 3 → Bool, third (degree S)) = 1 := by
    change countMasks 3 third = _
    norm_num [count_succ, count_zero, third]
  rw [hs] at h
  linarith

theorem ternary_four_upper (ν : Layer 4 {-1,0,1}) : ν.lamMin ≤ 1 / 4 := by
  have hc : ∀ d, 0 ≤ third d := by intro d; unfold third; split <;> norm_num
  have hu : ∀ ω, energy (ν.w ω) (ν.g ω) third ≤ 16 := by
    intro ω
    obtain ⟨k,hk,_,he⟩ := energy_reduce _ (ν.w_mem ω)
    rw [he]
    by_cases h : k ≤ 2
    · rw [small_zero _ _ h _ (by norm_num [third])]
      norm_num
    have h3 := three_bound (ν.g_act ω) third (by norm_num [third]) (hc 3)
    norm_num [third] at h3
    rcases show k = 3 ∨ k = 4 by omega with h'|h' <;> rw [h'] <;>
      norm_num <;> linarith [four_third (ν.g_act ω)]
  have h := ν.energy_upper third hc 16 hu
  have hs : (∑ S : Fin 4 → Bool, third (degree S)) = 4 := by
    change countMasks 4 third = _
    norm_num [count_succ, count_zero, third]
  rw [hs] at h
  linarith

theorem ternary_five_upper (ν : Layer 5 {-1,0,1}) : ν.lamMin ≤ 9 / 58 := by
  have hc : ∀ d, 0 ≤ dual d := by intro d; unfold dual; split_ifs <;> norm_num
  have hu : ∀ ω, energy (ν.w ω) (ν.g ω) dual ≤ 2304 := by
    intro ω
    obtain ⟨k,hk,_,he⟩ := energy_reduce _ (ν.w_mem ω)
    rw [he]
    by_cases h : k ≤ 2
    · rw [small_zero _ _ h _ (by norm_num [dual])]
      norm_num
    have h3 := three_bound (ν.g_act ω) dual (by norm_num [dual]) (hc 3)
    norm_num [dual] at h3
    rcases show k = 3 ∨ k = 4 ∨ k = 5 by omega with h'|h'|h' <;> rw [h'] <;>
      norm_num <;> linarith [four_dual (ν.g_act ω), (five_bound (ν.g_act ω)).2]
  have h := ν.energy_upper dual hc 2304 hu
  have hs : (∑ S : Fin 5 → Bool, dual (degree S)) = 464 := by
    change countMasks 5 dual = _
    norm_num [count_succ, count_zero, dual]
  rw [hs] at h
  linarith

theorem sign_five_upper (ν : Layer 5 {-1,1}) : ν.lamMin ≤ 1 / 8 := by
  have hc : ∀ d, 0 ≤ third d := by intro d; unfold third; split <;> norm_num
  have hu : ∀ ω, energy (ν.w ω) (ν.g ω) third ≤ 40 := by
    intro ω
    have hw (i : Fin 5) : ν.w ω i ∈ ({-1,0,1} : Set ℝ) := by
      have := ν.w_mem ω i
      simp at this ⊢
      tauto
    obtain ⟨k,_,hf,he⟩ := energy_reduce _ hw
    have h0 (i) : ν.w ω i ≠ 0 := by
      have hi := ν.w_mem ω i
      intro h
      norm_num [h] at hi
    rw [he, hf h0]
    simpa using (five_bound (ν.g_act ω)).1
  have h := ν.energy_upper third hc 40 hu
  have hs : (∑ S : Fin 5 → Bool, third (degree S)) = 10 := by
    change countMasks 5 third = _
    norm_num [count_succ, count_zero, third]
  rw [hs] at h
  linarith

end ReluCube
