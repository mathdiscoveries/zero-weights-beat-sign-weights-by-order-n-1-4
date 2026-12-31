/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Separation
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Refund

/-!
# An upper constraint on strict support tails

Integrate the translated test with the support penalty and estimate
its degree side by the two parity costs.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real Finset
noncomputable section

theorem tail_penalty {x s t ε : ℝ} (hs : 0 < s) (ht : x+s < t)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ ν : Layer n {-1,0,1}, 0 ≤ ν.lamMin →
      let i := startIndex x n + pairOffset s n
      (C*(∑ j ∈ range (spanPairs n), charge x n j) -
        (cost n 0 i + cost n 1 i)/(n:ℝ)^(3/4:ℝ)) * ((n:ℝ)^(3/4:ℝ)*ν.lamMin) ≤
        C-(1-ε)*ν.P.real {ω | t < (ν.nnz ω - (n:ℝ)/2)/√(n:ℝ)} := by
  obtain ⟨C,hC,h⟩ := separated hs ht he he'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn0
  intro ν hν
  let A := startIndex x n
  let B := pairOffset s n
  let N := spanPairs n
  let E := {ω | t < (ν.nnz ω - (n:ℝ)/2)/√(n:ℝ)}
  obtain ⟨ha,hn',D,hBD,hD,hm⟩ := hn
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((ν.nnz_measurable.sub_const _).div_const _)
  let w := fun j => C*binKernel (j+1)-discount B D j
  have hw : ∀ j, 0 ≤ w j :=
    fun j => sub_nonneg.mpr (discount_le (by linarith) hBD hD j)
  let K := windowCap A N
  have hp : 0 < K := windowCap_pos A N
  have hi := integrable_const (μ := ν.P) (C*K)
  have hj := (integrable_const (μ := ν.P) ((1-ε)*K)).indicator hE
  have hb : testSum w A N (frequency n) * ν.lamMin ≤ (C-(1-ε)*ν.P.real E)*K := by
    refine le_trans (ν.pair_test hw A N _ (hi.sub hj) ?_) ?_
    swap
    · simp only [Pi.sub_apply]
      rw [integral_sub hi hj, integral_const, integral_indicator_const _ hE,
        probReal_univ, one_smul, smul_eq_mul]
      exact le_of_eq (by ring)
    intro ω
    let k := ν.active ω
    have hk : k ≤ 5*A := (ν.active_le ω).trans hn'
    simp only [Pi.sub_apply]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, ← sub_mul]
      let m := (k-2)/2
      have hmk : k ≤ 2*m+3 := by unfold m; omega
      have hreal : t*√(n:ℝ) < 2*(m:ℝ)+3-(n:ℝ)/2 := by
        have hh : t*√(n:ℝ) < (k:ℝ)-(n:ℝ)/2 := (lt_div_iff₀ (by positivity)).mp hω
        have : (k:ℝ) ≤ 2*(m:ℝ)+3 := by exact_mod_cast hmk
        linarith
      obtain ⟨h1,h2⟩ := hm m hreal
      change A+D ≤ m at h1
      change 0 < A at ha
      have hor : k=2*m+2 ∨ k=2*m+3 := by unfold m at *; omega
      exact penalized ha hk hor h1 hC he hBD hD h2 N (ν.g_act ω)
    rw [Set.indicator_of_notMem hω, sub_zero]
    unfold w
    rw [test_sub]
    refine (sub_le_self _ (test_nonneg (discount_nonneg B D) _ _
      (fun d => by unfold mass; positivity))).trans ?_
    exact mul_le_mul_of_nonneg_left (uniform_window ha (show k ≤ 6*A by omega)
      N (ν.g_act ω)) (by linarith)
  unfold w at hb
  rw [test_sub] at hb
  have hb' := (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (refund_bound hBD n A N) (C*window A N (frequency n))) hν).trans hb
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ hp).mpr hb')
  simp only [charge, ← sum_div]
  change (C*(window A N (frequency n)/K/(n:ℝ)^(3/4:ℝ)) -
    (cost n 0 (A+B) + cost n 1 (A+B))/(n:ℝ)^(3/4:ℝ))*_ =
    (C*window A N (frequency n) - K*(cost n 0 (A+B) + cost n 1 (A+B)))*_ / K
  field_simp

end
end ReluCube
