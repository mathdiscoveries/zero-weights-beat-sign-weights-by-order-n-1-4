/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Activation

/-!
# Discrete variation on a grid

The ReLU coefficients of the piecewise linear interpolant are successive
differences of secant slopes. Integrating translates of the derivative
controls their total absolute mass without a signed measure.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

open Finset

private theorem sample_variation {h : ℝ → ℝ} (hv : eVariationOn h Set.univ ≤ 1)
    (m : ℕ) {u : ℕ → ℝ} (hu : Monotone u) :
    ∑ i ∈ range m, |h (u (i+1)) - h (u i)| ≤ 1 := by
  have ht := (eVariationOn.sum_le (f := h) (n := m) hu (fun i => Set.mem_univ _)).trans hv
  simp only [edist_dist, Real.dist_eq] at ht
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at ht
  simpa only [ENNReal.toReal_ofReal (sum_nonneg fun _ _ => abs_nonneg _), ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top ht

/-- The intervals can start at arbitrary ordered points, even if they overlap. -/
theorem IsAct.translate_variation {g : ℝ → ℝ} (hg : IsAct g) (m : ℕ)
    {u : ℕ → ℝ} (hu : Monotone u) :
    ∑ i ∈ range m, |(g (2 + u (i+1)) - g (u (i+1))) - (g (2 + u i) - g (u i))| ≤ 2 := by
  obtain ⟨ha,h,hv,hd⟩ := hg
  have he : deriv g =ᵐ[volume] h := hd.mono fun _ hx => hx.deriv
  have hi (i : ℕ) : IntervalIntegrable (fun t => h (t + u i)) volume 0 2 := by
    rw [IntervalIntegrable.comp_add_right_iff]
    exact (ha _ _).intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae he)
  let F := fun (i : ℕ) (t : ℝ) => |h (t + u (i+1)) - h (t + u i)|
  have hf (i : ℕ) (_ : i ∈ range m) : IntervalIntegrable (F i) volume 0 2 :=
    ((hi (i+1)).sub (hi i)).abs
  have hft (i : ℕ) : (∫ t in (0 : ℝ)..2, h (t + u i)) = g (2 + u i) - g (u i) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, ← (ha _ _).integral_deriv_eq_sub]
    exact intervalIntegral.integral_congr_ae (he.symm.mono fun _ hx _ => hx)
  calc
    _ ≤ ∑ i ∈ range m, ∫ t in (0 : ℝ)..2, F i t := by
      refine sum_le_sum fun i _ => ?_
      rw [← hft, ← hft, ← intervalIntegral.integral_sub (hi (i+1)) (hi i)]
      exact intervalIntegral.abs_integral_le_integral_abs two_pos.le
    _ = ∫ t in (0 : ℝ)..2, ∑ i ∈ range m, F i t :=
      (intervalIntegral.integral_finsetSum hf).symm
    _ ≤ ∫ _t in (0 : ℝ)..2, (1 : ℝ) := by
      have hs := IntervalIntegrable.sum _ hf
      have hs' : IntervalIntegrable (fun t => ∑ i ∈ range m, F i t) volume 0 2 := by
        simpa only [← Finset.sum_apply] using hs
      apply intervalIntegral.integral_mono_ae two_pos.le hs' intervalIntegrable_const
      exact Eventually.of_forall fun t =>
        sample_variation hv m (u := fun i => t + u i) (fun _ _ h' => add_le_add_right (hu h') _)
    _ = 2 := by simp

/-- Signed change in slope at the next interior knot of a grid of spacing two. -/
noncomputable def jump (g : ℝ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  (g (a + 2 * (i + 2 : ℕ)) - 2 * g (a + 2 * (i + 1 : ℕ)) + g (a + 2 * i)) / 2

theorem IsAct.jump_bound {g : ℝ → ℝ} (hg : IsAct g) (a : ℝ) (m : ℕ) :
    ∑ i ∈ range m, |jump g a i| ≤ 1 := by
  let u := fun i : ℕ => a + 2 * i
  have hu : Monotone u := by intro i j hij; unfold u; gcongr
  have hu' (i : ℕ) : 2 + u i = u (i + 1) := by simp [u]; ring
  have ht := hg.translate_variation m hu
  simp only [hu'] at ht
  suffices (∑ i ∈ range m, |jump g a i|) * 2 ≤ 2 by linarith
  rw [Finset.sum_mul]
  refine le_trans (sum_le_sum fun i _ => le_of_eq ?_) ht
  rw [show |jump g a i| * 2 = |jump g a i * 2| by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]]
  apply congrArg abs
  simp [u, jump, Nat.cast_add]
  ring_nf

end ReluCube
