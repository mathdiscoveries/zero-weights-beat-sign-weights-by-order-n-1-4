/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Scale
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Cells
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Domains

/-!
# The sharp upper estimate and the lower estimate for strict support tails

Apply the finite window test at an arbitrary fixed displacement.
At the maximum of the profile the resulting bound is the desired
one-sided estimate for the optimum.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real Finset
noncomputable section

theorem charge_nonneg (t : ℝ) (n j : ℕ) : 0 ≤ charge t n j := by
  have := binKernel_pos (j+1)
  have := degreeFactor_pos (startIndex t n+j)
  have := windowCap_pos (startIndex t n) (spanPairs n)
  unfold charge frequency
  positivity

theorem charge_lower (t : ℝ) {c : ℝ} (hc : c < 2*M t) :
    ∀ᶠ n in atTop, c < ∑ j ∈ range (spanPairs n), charge t n j := by
  apply histogram_lower _ (charge_nonneg t)
    ((moment_int (a := -(1/2)) (by norm_num) t).const_mul 2) _ (fun _ => charge_limit t)
  · rw [integral_const_mul]
    exact hc
  · intro s hs
    unfold momentFn
    positivity

theorem start_valid (t : ℝ) :
    ∀ᶠ n in atTop, 0 < startIndex t n ∧ n ≤ 6*startIndex t n := by
  filter_upwards [(pair_limit (start_limit t)).eventually
    (lt_mem_nhds (show (1:ℝ)/6 < 1/4 by norm_num)), eventually_gt_atTop 0] with n h hn
  have hl : (n:ℝ) < 6*(startIndex t n:ℝ) := by
    linarith [(lt_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp h]
  have h' : n < 6*startIndex t n := by exact_mod_cast hl
  omega

theorem tail_constraint (t : ℝ) {c : ℝ} (hc : c < 2*M t) :
    ∀ᶠ n : ℕ in atTop, ∀ ν : Layer n {-1,0,1}, 0 ≤ ν.lamMin →
      c * ((n:ℝ)^(3/4:ℝ) * ν.lamMin) ≤
        ν.P.real {ω | t < (ν.nnz ω - (n:ℝ)/2)/√(n:ℝ)} := by
  filter_upwards [start_valid t, charge_lower t hc, eventually_gt_atTop 0] with n ha hl hn
  intro ν hν
  have hb := ν.support_tail ha.1 ha.2 (spanPairs n)
  have hi : {ω | (↑(2*startIndex t n+2:ℕ):ℝ) ≤ ν.nnz ω} ⊆
      {ω | t < (ν.nnz ω - (n:ℝ)/2)/√(n:ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, startIndex] at hω
    apply (lt_div_iff₀ (by positivity : 0 < √(n:ℝ))).mpr
    linarith [Nat.lt_floor_add_one ((n:ℝ)/4+t*√(n:ℝ)/2)]
  refine (mul_le_mul_of_nonneg_right hl.le (mul_nonneg (by positivity) hν)).trans
    (le_trans ?_ (measureReal_mono hi))
  simp only [charge, ← Finset.sum_div]
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), div_mul_eq_mul_div]
  exact (div_le_iff₀ (windowCap_pos _ _)).mpr hb

theorem ternary_upper (t : ℝ) {B : ℝ} (hB : 1/(2*M t) < B) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(3/4:ℝ)*U n {-1,0,1} ≤ B := by
  have hm := M_pos t
  have hp : 0 < B := lt_trans (by positivity) hB
  have hc : 1/B < 2*M t := (div_lt_iff₀ hp).mpr (by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*M t)).mp hB])
  filter_upwards [tail_constraint t hc, eventually_ge_atTop 3] with n h hn
  have hn' : 0 < n := by omega
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  apply (optima_spec n hn).1.2
  rintro _ ⟨ν,rfl⟩
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hv : 0 ≤ ν.lamMin
  · have hu := (h ν hv).trans measureReal_le_one
    rw [one_div, inv_mul_le_iff₀ hp, mul_one, mul_comm] at hu
    exact hu
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hv) (by positivity)).trans hp.le


theorem near_tail_lower (a t : ℝ) (ν : (n : ℕ) → Layer n {-1,0,1})
    (hν : Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)*(ν n).lamMin) atTop (𝓝 (1/(2*M a))))
    {b : ℝ} (hb : b < M t / M a) :
    ∀ᶠ n : ℕ in atTop, b < (ν n).P.real {ω | t < ((ν n).nnz ω - (n:ℝ)/2)/√(n:ℝ)} := by
  have hm := M_pos a
  obtain ⟨c,hc,hc'⟩ := exists_between
    (show b*(2*M a) < 2*M t by linarith [(lt_div_iff₀ hm).mp hb])
  have hb' : b < c*(1/(2*M a)) := by
    rw [← mul_div_assoc, mul_one]
    exact (lt_div_iff₀ (by positivity)).mpr hc
  filter_upwards [eventually_gt_atTop 0, tail_constraint t hc', (hν.const_mul c).eventually (lt_mem_nhds hb'),
    hν.eventually (lt_mem_nhds (show 0 < 1/(2*M a) by positivity))] with n hn0 h hn hp
  exact hn.trans_le (h (ν n) (nonneg_of_mul_nonneg_right hp.le
    (by positivity : 0 < (n:ℝ)^(3/4:ℝ))))

theorem near_tail_peak (a : ℝ) (ν : (n : ℕ) → Layer n {-1,0,1})
    (hν : Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)*(ν n).lamMin) atTop (𝓝 (1/(2*M a)))) :
    Tendsto (fun n : ℕ => (ν n).P.real {ω | a < ((ν n).nnz ω - (n:ℝ)/2)/√(n:ℝ)})
      atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact near_tail_lower a a ν hν (by rwa [div_self (M_pos a).ne'])
  · exact fun b hb => Eventually.of_forall fun _ => lt_of_le_of_lt measureReal_le_one hb

end
end ReluCube
