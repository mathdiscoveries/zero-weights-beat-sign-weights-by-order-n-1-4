/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Maximum
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Upper
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Peak

/-!
# Sharp ternary limit and two-bias attainment

The parity costs contribute one copy each of the maximal profile.
Low degrees and integer replication contribute a bounded overhead.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


noncomputable section

theorem budget_limit {x : ℝ} (hx : ∀ t, t ≠ x → M t < M x) :
    Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ) * (1/((∑ i, labelWeight n i)+1)))
      atTop (𝓝 (1/(2*M x))) := by
  have ht := (tendsto_const_nhds (x := (5:ℝ))).div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp tendsto_natCast_atTop_atTop)
  have h := ht.add ((quota_limit hx 0).add (quota_limit hx 1))
  rw [zero_add, ← two_mul] at h
  have := M_pos x
  rw [one_div]
  apply (h.inv₀ (by positivity)).congr'
  filter_upwards with n
  simp only [Function.comp_apply, label_total, ← add_div, inv_div, ← mul_div_assoc, mul_one]
  ring

theorem lower_sequence :
    ∃ ν : (n : ℕ) → Layer n {-1,0,1},
      (∀ n, ∃ b : (ν n).Ω → ℝ, @Measurable _ _ (ν n).mΩ _ b ∧
        ∀ ω, b ω ∈ ({0,1} : Set ℝ) ∧ ∀ s, (ν n).g ω s = max 0 (s-b ω)) ∧
      ∀ᶠ n in atTop, 1/((∑ i, labelWeight n i)+1) ≤ (ν n).lamMin := by
  have h (n : ℕ) : ∃ ν : Layer n {-1,0,1},
      (1 ≤ n → 1/((∑ i, labelWeight n i)+1) ≤ ν.lamMin) ∧
      ∃ b : ν.Ω → ℝ, Measurable b ∧
        ∀ ω, b ω ∈ ({0,1} : Set ℝ) ∧ ∀ s, ν.g ω s = max 0 (s-b ω) := by
    by_cases hn : 1 ≤ n
    · obtain ⟨ν,hν,hb⟩ := finite_construction hn
      exact ⟨ν,fun _ => hν,hb⟩
    obtain ⟨ν,_,hb⟩ := support_lower (n := n) (fun _ : Unit => 0) (fun _ => Nat.zero_le _)
      (fun _ => 0) (by simp) 0 (by
        intro d _
        rw [mul_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ => by positivity)
    exact ⟨ν,fun h => (hn h).elim,hb⟩
  choose ν hν hb using h
  exact ⟨ν,hb,(eventually_ge_atTop 1).mono hν⟩

theorem ternary_limit {x : ℝ} (hx : ∀ t, t ≠ x → M t < M x) :
    Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)*U n {-1,0,1}) atTop (𝓝 (1/(2*M x))) := by
  obtain ⟨ν,_,hv⟩ := lower_sequence
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hv, (budget_limit hx).eventually (lt_mem_nhds hb),
      eventually_ge_atTop 3] with n hn hl hd
    exact hl.trans_le (mul_le_mul_of_nonneg_left (hn.trans
      ((optima_spec n hd).1.1 ⟨ν n,rfl⟩)) (by positivity))
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  exact (ternary_upper x hc).mono fun _ h => h.trans_lt hc'

/-- A sequence of ternary ReLU layers attaining the sharp limit using
biases in {0,1}, and the asymptotic ratio of the two optima. -/
theorem two_bias_layers_and_ratio :
    ∃ t₀ : ℝ, (∀ t, t ≠ t₀ → M t < M t₀) ∧
      (∃ ν : (n : ℕ) → Layer n {-1, 0, 1},
        (∀ n, ∃ b : (ν n).Ω → ℝ, @Measurable _ _ (ν n).mΩ _ b ∧
          ∀ ω, b ω ∈ ({0, 1} : Set ℝ) ∧ ∀ s, (ν n).g ω s = max 0 (s - b ω)) ∧
        Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) * (ν n).lamMin)
          atTop (𝓝 (1 / (2 * M t₀)))) ∧
      Tendsto (fun n : ℕ => (U n {-1, 0, 1} / U n {-1, 1}) / (n : ℝ) ^ (1 / 4 : ℝ))
        atTop (𝓝 (Real.pi * (1 / (2 * M t₀)) / 2)) := by
  obtain ⟨x,_,hx⟩ := peak_exists
  obtain ⟨ν,hb,hν⟩ := lower_sequence
  have h := ternary_limit hx
  refine ⟨x,hx,⟨ν,hb,?_⟩,ratio_of_limits _ h sign_limit⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (budget_limit hx) h
  · filter_upwards [hν] with n hn
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact mul_le_mul_of_nonneg_left ((optima_spec n hn).1.1 ⟨ν n,rfl⟩) (by positivity)

end
end ReluCube
