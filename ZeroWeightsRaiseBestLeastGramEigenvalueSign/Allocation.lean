/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Demand
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Low
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Rounding

/-!
# Weights from the finite inverse

For each parity, take the positive first differences of the Abel
transform of the demand. One additional support of size one covers
the two lowest degrees.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

/-- Transformed demands, before taking first differences. -/
def cost (n p : ℕ) := abelSum (lengthFor n p) (demand n p)

/-- Nonnegative unnormalized mixture weights within one parity. -/
def quota (n p i : ℕ) := max 0 (cost n p i - cost n p (i+1))

theorem quota_nonneg (n p i : ℕ) : 0 ≤ quota n p i := le_max_left _ _

theorem quota_total (n p : ℕ) :
    ∃ a ≤ lengthFor n p, (∑ i ∈ range (lengthFor n p), quota n p i) = cost n p a :=
  abelSum_total (fun _ h => demand_pos h) (fun a b j h _ => demand_ratio n p a b j h)

theorem quota_cover {n p a : ℕ} (hp : p ≤ 1) (ha : a < lengthFor n p) :
    frequency n (2*a+2+p) ≤ ∑ i ∈ range (lengthFor n p), quota n p i *
      mass (2*i+2+p) (2*a+2+p) (fun t => max 0 (t-p)) := by
  let F := fun i => quota n p i * mass (2*i+2+p) (2*a+2+p) (fun t => max 0 (t-p))
  have hi : frequency n (2*a+2+p) = binKernel (a+1)^2/4 * demand n p a := by
    have := binKernel_pos (a+1)
    unfold demand
    field_simp
  rw [hi]
  refine (mul_le_mul_of_nonneg_left (abelSum_majorant ha (demand n p)) (by positivity)).trans ?_
  rw [abelSum, mul_sum, ← sum_range_add_sum_Ico F ha.le, sum_Ico_eq_sum_range]
  refine le_add_of_nonneg_of_le (sum_nonneg (fun i _ => mul_nonneg
    (quota_nonneg ..) (by unfold mass; positivity))) ?_
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (quota_nonneg ..)
  have hh : a ≤ a+j := by omega
  interval_cases p
  · simpa using even_cover hh
  · simpa [show ∀ i : ℕ, 2*i+2+1 = 2*i+3 by intro i; omega] using odd_cover hh

/-- The labels for the extra support and the two parity classes. -/
abbrev Label (n : ℕ) := Unit ⊕ Fin (lengthFor n 0) ⊕ Fin (lengthFor n 1)

/-- Support size for each label. -/
def labelSize (n : ℕ) : Label n → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun i => 2*i.val+2) (fun i => 2*i.val+3))

/-- The parity classes use biases zero and one respectively. -/
def labelBias (n : ℕ) : Label n → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

/-- Four units pay for the two low degrees. -/
def labelWeight (n : ℕ) : Label n → ℝ :=
  Sum.elim (fun _ => 4) (Sum.elim (fun i => quota n 0 i) (fun i => quota n 1 i))

theorem label_pos (n : ℕ) (i : Label n) : 0 ≤ labelWeight n i := by
  rcases i with _|i|i
  · exact show (0:ℝ) ≤ 4 by norm_num
  · exact quota_nonneg ..
  · exact quota_nonneg ..

theorem label_le {n : ℕ} (hn : 1 ≤ n) (i : Label n) : labelSize n i ≤ n := by
  rcases i with _|i|i
  · exact hn
  all_goals
    have h := i.isLt
    unfold lengthFor at h
    simp only [labelSize, Sum.elim_inr, Sum.elim_inl]
    omega

theorem label_total (n : ℕ) :
    ∑ i, labelWeight n i = 4 + ((∑ i ∈ range (lengthFor n 0), quota n 0 i) +
      ∑ i ∈ range (lengthFor n 1), quota n 1 i) := by
  simp [labelWeight, Fintype.sum_sum_type, Fin.sum_univ_eq_sum_range]

theorem label_cover (n d : ℕ) (hd : d ≤ n) :
    frequency n d ≤ ∑ i, labelWeight n i *
      mass (labelSize n i) d (fun t => max 0 (t-labelBias n i)) := by
  simp only [Fintype.sum_sum_type, labelWeight, labelSize, labelBias, Sum.elim_inr, Sum.elim_inl,
    Fintype.sum_unique]
  have expand (m : ℕ) (f : ℕ → ℝ) : (∑ i : Fin m, f i.val) = ∑ i ∈ range m, f i := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [expand (lengthFor n 0) (fun i => quota n 0 i * mass (2*i+2) d (fun t => max 0 (t-0))),
    expand (lengthFor n 1) (fun i => quota n 1 i * mass (2*i+3) d (fun t => max 0 (t-1)))]
  have hp (i p : ℕ) (b : ℝ) :
      0 ≤ quota n p i * mass (2*i+2+p) d (fun t => max 0 (t-b)) :=
    mul_nonneg (quota_nonneg ..) (by unfold mass; positivity)
  have he := sum_nonneg (s := range (lengthFor n 0)) (fun i _ => hp i 0 0)
  have ho := sum_nonneg (s := range (lengthFor n 1)) (fun i _ => hp i 1 1)
  have h1 : 0 ≤ 4 * mass 1 d (fun t => max 0 (t-0)) := by unfold mass; positivity
  by_cases hl : d < 2
  · refine le_add_of_le_of_nonneg ?_ (add_nonneg he ho)
    have hf : frequency n d ≤ 1 := by
      rw [frequency, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast Nat.choose_le_two_pow n d
    refine hf.trans ?_
    have h := low_mass 0
    norm_num only [Nat.cast_zero, zero_add] at h
    interval_cases d <;> linarith
  refine le_add_of_nonneg_of_le h1 ?_
  obtain ⟨a,ha⟩ : ∃ a, d=2*a+2 ∨ d=2*a+3 := ⟨(d-2)/2,by omega⟩
  rcases ha with rfl|rfl
  · refine le_add_of_le_of_nonneg ?_ ho
    simpa using quota_cover (n := n) (a := a) (p := 0) (by decide) (by unfold lengthFor; omega)
  · refine le_add_of_nonneg_of_le he ?_
    simpa [show ∀ i : ℕ, 2*i+2+1 = 2*i+3 by intro i; omega] using
      quota_cover (n := n) (a := a) (p := 1) (by decide) (by unfold lengthFor; omega)


theorem finite_construction {n : ℕ} (hn : 1 ≤ n) :
    ∃ ν : Layer n {-1,0,1}, 1/((∑ i, labelWeight n i)+1) ≤ ν.lamMin ∧
      ∃ β : ν.Ω → ℝ, Measurable β ∧
        ∀ ω, β ω ∈ ({0,1} : Set ℝ) ∧ ∀ t, ν.g ω t = max 0 (t - β ω) := by
  refine weighted_lower _ (label_le hn) (labelBias n) ?_ _ (label_pos n) (label_cover n)
  rintro (_|i|i) <;> simp [labelBias]

end
end ReluCube
