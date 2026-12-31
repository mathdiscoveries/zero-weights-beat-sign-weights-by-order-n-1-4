/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Dual
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Symmetry

/-!
# Attained optima in dimensions three, four and five

The upper certificates apply to all admissible activations. The lower
certificates use translated ReLUs.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


private theorem sharp {n : ℕ} {A : Set ℝ}
    (h : IsLUB (Set.range (fun ν : Layer n A => ν.lamMin)) (U n A))
    (r : ℝ) (hu : ∀ ν : Layer n A, ν.lamMin ≤ r)
    (hl : ∃ ν : Layer n A, r ≤ ν.lamMin) :
    U n A = r ∧ ∃ ν : Layer n A, ν.lamMin = U n A := by
  obtain ⟨ν,hν⟩ := hl
  have h1 : ν.lamMin ≤ U n A := h.1 (Set.mem_range_self ν)
  have h2 : U n A ≤ r := h.2 (by rintro _ ⟨μ,rfl⟩; exact hu μ)
  exact ⟨le_antisymm h2 (hν.trans h1), ν, le_antisymm h1 (h2.trans hν)⟩

private theorem restrict_signs {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hu : ∀ ν : Layer n {-1,0,1}, ν.lamMin ≤ r) (ν : Layer n {-1,1}) :
    ν.lamMin ≤ r := by
  have hs := optima_spec n hn
  refine le_trans (hs.2.1.1 (Set.mem_range_self ν)) (hs.2.2.2 ?_)
  rintro _ ⟨μ,_,rfl⟩
  exact hu μ

private theorem spike_lower (n : ℕ) {A : Set ℝ} (hA : ({-1,1} : Set ℝ) ⊆ A)
    (r : ℝ) (h : r = 4 / 2 ^ n) : ∃ ν : Layer n A, r ≤ ν.lamMin := by
  obtain ⟨ν,hν⟩ := spike_attained n hA
  exact ⟨ν, (h.trans hν.symm).le⟩

/-- Exact optima in dimensions three through five, including attainment
for both alphabets and the strict separation in dimension five. -/
theorem small_dimensions :
    U 3 {-1, 0, 1} = 1 / 2 ∧ U 3 {-1, 1} = 1 / 2 ∧
    U 4 {-1, 0, 1} = 1 / 4 ∧ U 4 {-1, 1} = 1 / 4 ∧
    U 5 {-1, 0, 1} = 9 / 58 ∧ U 5 {-1, 1} = 1 / 8 ∧
    U 5 {-1, 1} < U 5 {-1, 0, 1} ∧
    ∀ n : ℕ, 3 ≤ n → n ≤ 5 →
      (∃ ν : Layer n {-1, 0, 1}, ν.lamMin = U n {-1, 0, 1}) ∧
      (∃ ν : Layer n {-1, 1}, ν.lamMin = U n {-1, 1}) := by
  have h3 := optima_spec 3 le_rfl
  have h4 := optima_spec 4 (by decide)
  have h5 := optima_spec 5 (by decide)
  have t3 := sharp h3.1 _ ternary_three_upper (spike_lower 3 sign_subset _ (by norm_num))
  have s3 := sharp h3.2.1 _ (restrict_signs le_rfl ternary_three_upper)
    (spike_lower 3 (Set.Subset.rfl) _ (by norm_num))
  have t4 := sharp h4.1 _ ternary_four_upper (spike_lower 4 sign_subset _ (by norm_num))
  have s4 := sharp h4.2.1 _ (restrict_signs (by decide) ternary_four_upper)
    (spike_lower 4 (Set.Subset.rfl) _ (by norm_num))
  have t5 := sharp h5.1 _ ternary_five_upper ⟨Five.law, Five.lower⟩
  have s5 := sharp h5.2.1 _ sign_five_upper (spike_lower 5 (Set.Subset.rfl) _ (by norm_num))
  refine ⟨t3.1, s3.1, t4.1, s4.1, t5.1, s5.1, by rw [t5.1, s5.1]; norm_num, ?_⟩
  intro n hn hn'
  interval_cases n
  · exact ⟨t3.2, s3.2⟩
  · exact ⟨t4.2, s4.2⟩
  · exact ⟨t5.2, s5.2⟩

/-- An optimal ternary ReLU law in dimension five. At any fixed bias,
all ternary vectors of the same support size have equal joint point mass. -/
theorem five_attained :
    ∃ ν : Layer 5 {-1, 0, 1}, ∃ b : ν.Ω → ℝ, @Measurable _ _ ν.mΩ _ b ∧
      (∀ ω s, ν.g ω s = max 0 (s - b ω)) ∧
      ν.P.real {ω | ν.nnz ω = 4 ∧ b ω = 2} = 20 / 29 ∧
      ν.P.real {ω | ν.nnz ω = 4 ∧ b ω = 0} = 5 / 29 ∧
      ν.P.real {ω | ν.nnz ω = 5 ∧ b ω = 1} = 4 / 29 ∧
      (∀ (a : ℝ) (u v : Fin 5 → ℝ),
        (∀ i, u i ∈ ({-1, 0, 1} : Set ℝ)) → (∀ i, v i ∈ ({-1, 0, 1} : Set ℝ)) →
        Set.ncard {i | u i ≠ 0} = Set.ncard {i | v i ≠ 0} →
        ν.P.real {ω | ν.w ω = u ∧ b ω = a} = ν.P.real {ω | ν.w ω = v ∧ b ω = a}) ∧
      ν.lamMin = U 5 {-1, 0, 1} ∧ ν.lamMin = 9 / 58 := by
  have h := le_antisymm (ternary_five_upper Five.law) Five.lower
  exact ⟨Five.law, Five.bias, measurable_of_finite Five.bias, fun _ _ => rfl, Five.masses.1,
    Five.masses.2.1, Five.masses.2.2, Five.uniform,
    h.trans small_dimensions.2.2.2.2.1.symm, h⟩

end ReluCube
