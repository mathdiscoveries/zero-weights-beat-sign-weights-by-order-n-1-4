/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Grid
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Profile

/-!
# Integration over the cells of the degree grid

Each summand contributes its value as the integral over a half-open cell.
Clipping the step function at an integrable limit gives a one-sided
estimate without a separate bound at infinity.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real Finset
noncomputable section

/-- The cell for the j-th pair, in units of displacement. -/
def cell (n j : ℕ) := Set.Ico (2*(j:ℝ)/√(n:ℝ)) (2*((j:ℝ)+1)/√(n:ℝ))

/-- Finite histogram with prescribed cell integrals for n positive. -/
def histogram (n N : ℕ) (v : ℕ → ℝ) (s : ℝ) :=
  ∑ j ∈ range N, (cell n j).indicator (fun _ => √(n:ℝ)/2*v j) s

theorem cell_int (n j : ℕ) (x : ℝ) :
    Integrable ((cell n j).indicator (fun _ => x)) volume :=
  (integrableOn_const (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

theorem histogram_int (n N : ℕ) (v : ℕ → ℝ) : Integrable (histogram n N v) :=
  integrable_finsetSum _ fun j _ => cell_int n j _

theorem histogram_total {n N : ℕ} (hn : 0 < n) (v : ℕ → ℝ) :
    ∫ s, histogram n N v s = ∑ j ∈ range N, v j := by
  unfold histogram
  rw [integral_finsetSum _ (fun j _ => cell_int n j _)]
  refine sum_congr rfl fun j _ => ?_
  unfold cell
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le
    (by gcongr; linarith), smul_eq_mul]
  field_simp
  ring

theorem histogram_nonneg (n N : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) (s : ℝ) :
    0 ≤ histogram n N v s :=
  sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (hv j)) _

theorem histogram_eq {s : ℝ} (hs : 0 < s) {n N : ℕ} (hn : 0 < n)
    (hr : pairOffset s n < N) (v : ℕ → ℝ) :
    histogram n N v s = √(n:ℝ)/2*v (pairOffset s n) := by
  have he (j : ℕ) : s ∈ cell n j ↔ pairOffset s n = j := by
    rw [cell, Set.mem_Ico, pairOffset, Nat.floor_eq_iff (by positivity),
      div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> constructor <;> linarith
  unfold histogram
  rw [sum_eq_single_of_mem _ (mem_range.mpr hr), Set.indicator_of_mem ((he _).mpr rfl)]
  intro j _ hj
  exact Set.indicator_of_notMem (mt (he j).mp (Ne.symm hj)) _

theorem histogram_lower (v : ℕ → ℕ → ℝ) (hv : ∀ n j, 0 ≤ v n j)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Set.Ioi 0)) (hf : ∀ s, 0 < s → 0 ≤ f s)
    (hl : ∀ s, 0 < s → Tendsto (fun n : ℕ => √(n:ℝ)/2*v n (pairOffset s n)) atTop (𝓝 (f s)))
    {c : ℝ} (hc : c < ∫ s in Set.Ioi (0:ℝ), f s) :
    ∀ᶠ n in atTop, c < ∑ j ∈ range (spanPairs n), v n j := by
  let F := fun n s => min (histogram n (spanPairs n) (v n) s) (f s)
  have hI (n : ℕ) : IntegrableOn (F n) (Set.Ioi 0) :=
    (histogram_int n (spanPairs n) (v n)).integrableOn.inf hi
  have h := tendsto_integral_of_dominated_convergence (F := F) (f := f) f
    (fun n => (hI n).aestronglyMeasurable) hi (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (show 0 ≤ F n s from le_min
        (histogram_nonneg n (spanPairs n) _ (hv n) s) (hf s hs))]
      exact min_le_right _ _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hh := (hl s hs).min (tendsto_const_nhds (x := f s))
      rw [min_self] at hh
      apply hh.congr'
      filter_upwards [eventually_gt_atTop 0, offset_mem s] with n hn hr
      simp only [F, histogram_eq hs hn hr])
  filter_upwards [h.eventually (lt_mem_nhds hc), eventually_gt_atTop 0] with n hn hp
  rw [← histogram_total hp]
  exact hn.trans_le ((integral_mono (hI n) (histogram_int n (spanPairs n) (v n)).integrableOn
    (fun _ => min_le_left _ _)).trans (setIntegral_le_integral (histogram_int n (spanPairs n) _)
      (Eventually.of_forall (histogram_nonneg n (spanPairs n) _ (hv n)))))

theorem histogram_out {s : ℝ} (hs : 0 < s) {n N : ℕ} (hn : 0 < n)
    (hr : N ≤ pairOffset s n) (v : ℕ → ℝ) :
    histogram n N v s = 0 := by
  refine sum_eq_zero fun j hj => Set.indicator_of_notMem ?_ _
  intro h
  have he : pairOffset s n = j := by
    rw [cell, Set.mem_Ico, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at h
    rw [pairOffset, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  exact (mem_range.mp hj).not_ge (he ▸ hr)

theorem histogram_pos_total {n N : ℕ} (hn : 0 < n) (v : ℕ → ℝ) :
    ∫ s in Set.Ioi (0:ℝ), histogram n N v s = ∑ j ∈ range N, v j := by
  rw [← integral_Ici_eq_integral_Ioi, ← histogram_total hn]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  refine sum_eq_zero fun j _ => Set.indicator_of_notMem ?_ _
  intro h
  exact hs (le_trans (by positivity) (show 2*(j:ℝ)/√(n:ℝ) ≤ s from h.1))

end
end ReluCube
