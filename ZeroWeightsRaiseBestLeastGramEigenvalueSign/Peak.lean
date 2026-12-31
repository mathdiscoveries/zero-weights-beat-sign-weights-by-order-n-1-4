/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Profile
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Differential equation and qualitative maximum of the profile

An integrating factor makes the weighted derivative strictly decreasing.
This also forces it to cross zero, using positivity on the negative ray.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


theorem half_moment_deriv (t : ℝ) :
    HasDerivAt (moment (1/2)) (-(1/2) * M t) t := by
  obtain ⟨hi, hd⟩ := moment_derivative (a := 1/2) (by norm_num) t
  let f := momentFn (1/2) t
  let g := fun s => (1/2) * momentFn (-(1/2)) t s + momentDiff (1/2) t s
  have hc : ContinuousWithinAt f (Set.Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    unfold f momentFn
    exact (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/2)).mul (by fun_prop)
  have hg (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) : HasDerivAt f (g s) s := by
    have h1 := Real.hasDerivAt_rpow_const (p := 1/2) (Or.inl (ne_of_gt (show 0 < s from hs)))
    have h2 := ((((hasDerivAt_id' s).const_add t).pow 2).const_mul (-2 : ℝ)).exp
    unfold f g momentDiff momentFn
    convert h1.mul h2 using 1
    norm_num
    ring
  have h0 := (moment_int (a := -(1/2)) (by norm_num) t).const_mul (1/2 : ℝ)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto hc hg (h0.add hi) (momentFn_decay _ _)
  unfold g at hh
  rw [integral_add h0 hi, integral_const_mul] at hh
  have hf : f 0 = 0 := by simp [f, momentFn]
  rw [hf] at hh
  change (1/2) * M t + _ = _ at hh
  convert hd using 1
  linarith

theorem M_ode (t : ℝ) :
    HasDerivAt (deriv M) (-4 * t * deriv M t - 2 * M t) t := by
  have he : deriv M = fun x => -4 * (x * M x + moment (1/2) x) := funext M_deriv
  have h := (((hasDerivAt_id' t).mul (M_differentiable t).hasDerivAt).add
    (half_moment_deriv t)).const_mul (-4)
  convert h using 1
  · ring

/-- Integrating factor applied to the derivative in the profile equation. -/
noncomputable def weighted (t : ℝ) := Real.exp (2*t^2) * deriv M t

theorem weighted_deriv (t : ℝ) :
    HasDerivAt weighted (-2 * Real.exp (2*t^2) * M t) t := by
  have h := ((((hasDerivAt_id' t).pow 2).const_mul (2:ℝ)).exp).mul (M_ode t)
  unfold weighted
  convert h using 1
  simp
  ring

theorem weighted_anti : StrictAnti weighted := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(weighted_deriv t).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) (M_pos _)

theorem weighted_zero : ∃ t, weighted t = 0 := by
  have hc : Continuous weighted := continuous_iff_continuousAt.mpr
    fun t => (weighted_deriv t).continuousAt
  have h0 : weighted 0 ≤ 0 := by
    have hj : 0 ≤ moment (1/2) 0 := by
      apply setIntegral_nonneg measurableSet_Ioi
      intro s hs
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
    simp only [weighted, M_deriv, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hj)
  by_contra h
  have hn (t : ℝ) : weighted t < 0 := by
    by_contra! h'
    rcases le_total t 0 with ht|ht
    · obtain ⟨x,_,hx⟩ := intermediate_value_Icc' ht hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (weighted 0) (weighted t) from ⟨h0,h'⟩)
      exact h ⟨x,hx⟩
    · exact h ⟨t, le_antisymm ((weighted_anti.antitone ht).trans h0) h'⟩
  have hm : StrictAnti M := strictAnti_of_deriv_neg fun x =>
    neg_of_mul_neg_right (hn x) (Real.exp_pos _).le
  let F := fun x => weighted x + M 0 * x
  have hd (x : ℝ) : HasDerivAt F (-2 * Real.exp (2*x^2) * M x + M 0 * 1) x :=
    (weighted_deriv x).add ((hasDerivAt_id' x).const_mul (M 0))
  have hF : StrictAntiOn F (Set.Iic 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _)
      (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    intro x hx
    rw [(hd x).deriv]
    rw [interior_Iic] at hx
    have hm0 := hm.antitone (show x ≤ 0 from le_of_lt hx)
    have he : 1 ≤ Real.exp (2*x^2) := Real.one_le_exp (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right he (M_pos x).le, M_pos 0]
  let b := weighted 0 / M 0
  have hb : b < 0 := div_neg_of_neg_of_pos (hn 0) (M_pos 0)
  have hl := hF (show b ∈ Set.Iic 0 from hb.le) (show (0:ℝ) ∈ Set.Iic 0 from le_rfl) hb
  have he : M 0 * b = weighted 0 := mul_div_cancel₀ _ (M_pos 0).ne'
  simp only [F, he, mul_zero, add_zero] at hl
  linarith [hn b]

theorem peak_exists :
    ∃ a : ℝ, (∀ t, deriv M t = 0 ↔ t = a) ∧ (∀ t, t ≠ a → M t < M a) := by
  obtain ⟨a,ha⟩ := weighted_zero
  refine ⟨a, fun t => ?_, fun t ht => ?_⟩
  · have eq : weighted t = weighted a ↔ t = a := weighted_anti.injective.eq_iff
    rw [← eq, ha]
    simp [weighted, (Real.exp_pos _).ne']
  rcases lt_or_gt_of_ne ht with h|h
  · have hm : StrictMonoOn M (Set.Iic a) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _) M_differentiable.continuous.continuousOn
      intro x hx
      rw [interior_Iic] at hx
      have hp : 0 < weighted x := ha ▸ weighted_anti (show x < a from hx)
      exact pos_of_mul_pos_right hp (Real.exp_pos _).le
    exact hm (show t ∈ Set.Iic a from h.le) (show a ∈ Set.Iic a from le_rfl) h
  · have hm : StrictAntiOn M (Set.Ici a) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) M_differentiable.continuous.continuousOn
      intro x hx
      rw [interior_Ici] at hx
      have hp : weighted x < 0 := ha ▸ weighted_anti (show a < x from hx)
      exact neg_of_mul_neg_right hp (Real.exp_pos _).le
    exact hm (show a ∈ Set.Ici a from le_rfl) (show t ∈ Set.Ici a from h.le) h


open scoped ContDiff

/-- Bootstrap the equation to avoid new domination estimates for higher derivatives. -/
theorem M_smooth : ContDiff ℝ ∞ M := by
  have hd : Differentiable ℝ (deriv M) := fun t => (M_ode t).differentiableAt
  have he : deriv (deriv M) = fun t => -4 * t * deriv M t - 2 * M t :=
    funext fun t => (M_ode t).deriv
  suffices h : ∀ n : ℕ, ContDiff ℝ n M ∧ ContDiff ℝ n (deriv M) from
    contDiff_infty.mpr fun n => (h n).1
  intro n
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using
      And.intro M_differentiable.continuous hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv, he]
    exact ⟨⟨M_differentiable, by simp, ih.2⟩, hd, by simp,
      ((contDiff_const.mul contDiff_id).mul ih.2).sub (contDiff_const.mul ih.1)⟩

end ReluCube
