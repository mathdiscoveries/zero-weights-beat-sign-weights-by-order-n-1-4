/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Caps
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Diagonal
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.IntervalCases

/-!
# The explicit five-dimensional mixture

There are twenty-five choices of an omitted coordinate and bias label,
and four full-support labels. Every choice receives independent uniform
signs. The twenty-nine labels have equal probabilities.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

namespace Five

/-- For a pair, the first coordinate selects the bias and the second the omitted weight. -/
abbrev Label := (Fin 5 × Fin 5) ⊕ Fin 4

/-- Every label receives an independent choice of signs, including at an omitted coordinate. -/
abbrev Sample := Label × (Fin 5 → Bool)

instance labelSpace : MeasurableSpace Label := ⊤
instance labelSingleton : MeasurableSingletonClass Label := ⟨fun _ => trivial⟩

/-- Ternary weights of the finite mixture. -/
def weight (z : Sample) : Fin 5 → ℝ :=
  match z.1 with
  | .inl p => omitWeight p.2 z.2
  | .inr _ => fun i => sgn (z.2 i)

/-- One out of the five labels for each omitted coordinate has zero bias. -/
def bias (z : Sample) : ℝ :=
  match z.1 with
  | .inl p => if p.1 = 0 then 0 else 2
  | .inr _ => 1

/-- Hinge at the label's threshold. -/
noncomputable def act (z : Sample) : ℝ → ℝ := fun t => max 0 (t - bias z)

theorem weights_ok (z : Sample) (i : Fin 5) : weight z i ∈ ({-1,0,1} : Set ℝ) := by
  rcases z with ⟨j|j,e⟩ <;> cases he : e i <;> simp [weight, omitWeight, sgn, he] <;>
    split_ifs <;> simp_all

theorem acts_ok (z : Sample) : IsAct (act z) := activation_rules.1 _

/-- The probability space retains all signs even when one is unused. -/
noncomputable abbrev law := empirical weight act weights_ok acts_ok

theorem nnz_left (p : Fin 5 × Fin 5) (e : Fin 5 → Bool) :
    law.nnz (Sum.inl p,e) = 4 := by
  have h : {i | omitWeight p.2 e i ≠ 0} = ({p.2} : Set (Fin 5))ᶜ := by
    ext i
    cases he : e i <;> by_cases hi : i = p.2 <;> norm_num [omitWeight, he, hi, sgn]
  change ((Set.ncard {i | omitWeight p.2 e i ≠ 0} : ℕ) : ℝ) = 4
  rw [h, Set.ncard_compl]
  norm_num [Nat.card_eq_fintype_card]

theorem nnz_right (p : Fin 4) (e : Fin 5 → Bool) : law.nnz (Sum.inr p,e) = 5 := by
  have h : {i | sgn (e i) ≠ 0} = Set.univ := by
    ext i
    cases he : e i <;> norm_num [he, sgn]
  change ((Set.ncard {i | sgn (e i) ≠ 0} : ℕ) : ℝ) = 5
  rw [h, Set.ncard_univ]
  norm_num [Nat.card_eq_fintype_card]

theorem mass (s : Set Sample) [DecidablePred (· ∈ s)] :
    law.P.real s = (928 : ℝ)⁻¹ * ∑ z : Sample, if z ∈ s then (1 : ℝ) else 0 := by
  rw [← integral_indicator_one (Set.toFinite s).measurableSet]
  change (∫ z, s.indicator (fun _ => (1 : ℝ)) z ∂(Fintype.card Sample : ENNReal)⁻¹ • Measure.count) = _
  rw [integral_smul_measure, integral_count]
  norm_num [Sample, Label, Set.indicator]

set_option maxHeartbeats 800000 in
theorem masses :
    law.P.real {ω | law.nnz ω = 4 ∧ bias ω = 2} = 20 / 29 ∧
    law.P.real {ω | law.nnz ω = 4 ∧ bias ω = 0} = 5 / 29 ∧
    law.P.real {ω | law.nnz ω = 5 ∧ bias ω = 1} = 4 / 29 := by
  classical
  rw [mass, mass, mass]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Set.mem_ofPred_eq, nnz_left,
    nnz_right, bias]
  norm_num [Fin.sum_univ_succ]

/-- Coefficient after factoring out the character of the sampled signs. -/
noncomputable def factor (l : Label) (S : Fin 5 → Bool) : ℝ :=
  match l with
  | .inl p => if S p.2 then 0 else if p.1 = 0 then 24 - 8 * degree S else 4
  | .inr _ => 14 - 4 * degree S

theorem raw_factor (j : Label) (e S : Fin 5 → Bool) :
    raw (weight (j,e)) (act (j,e)) S = chi S e * factor j S := by
  cases j with
  | inr j =>
    have h := raw_near e S
    norm_num at h
    rw [show act (.inr j,e) = fun t => max 0 (t - 1) from rfl]
    simp only [weight, factor]
    rw [h]
    ring
  | inl p =>
    rw [show act (.inl p,e) = fun t => max 0 (t - (if p.1 = 0 then 0 else 2)) from rfl]
    simp only [weight, factor, raw_omit]
    cases hs : S p.2
    · let x := fun i => e (p.2.succAbove i)
      let T := fun i => S (p.2.succAbove i)
      have hc : chi S e = chi T x := by
        unfold chi
        rw [Fin.prod_univ_succAbove _ p.2]
        simp [hs, T, x]
      have hd : degree S = degree T := by
        unfold degree
        rw [Fin.sum_univ_succAbove _ p.2]
        simp [hs, T]
      rw [hc, hd]
      have h1 := raw_peak x T
      have h2 := raw_near x T
      norm_num at h1 h2
      by_cases h : p.1 = 0
      · simp only [h, ↓reduceIte, Bool.false_eq_true, sub_zero]
        change 2 * raw (fun i => sgn (x i)) (fun t => max 0 t) T = _
        rw [h2]
        ring
      · simp only [h, ↓reduceIte, Bool.false_eq_true]
        change 2 * raw (fun i => sgn (x i)) (fun t => max 0 (t - 2)) T = _
        rw [h1]
        ring
    · simp

theorem minimum (S : Fin 5 → Bool) :
    (Fintype.card Label : ℝ) * 2^5 * (9/58) ≤ ∑ j, factor j S ^ 2 := by
  have hcount (a : ℝ) :
      (∑ i, (if S i then (0 : ℝ) else a)^2) = (5 - degree S : ℝ) * a^2 := by
    have he (i : Fin 5) : (if S i then (0 : ℝ) else a)^2 =
        a^2 - ((if S i then 1 else 0 : ℕ) : ℝ) * a^2 := by cases S i <;> simp
    simp_rw [he]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum]
    simp [degree, sub_mul]
  have hd : degree S ≤ 5 := by
    unfold degree
    exact (Finset.sum_le_sum (fun i _ => show (if S i then 1 else 0) ≤ 1 by split <;> decide)).trans
      (by simp)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hf (b : Fin 5) : (∑ i : Fin 5, factor (.inl (b,i)) S ^ 2) =
      (5 - degree S : ℝ) * (if b = 0 then 24 - 8 * degree S else 4 : ℝ)^2 :=
    hcount _
  simp_rw [hf]
  simp only [factor]
  generalize degree S = d at *
  interval_cases d <;> norm_num [Label, Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
theorem lower : 9 / 58 ≤ law.lamMin :=
  empirical_diagonal (ι := Label) weight act weights_ok acts_ok factor raw_factor _ minimum

end Five
end ReluCube
