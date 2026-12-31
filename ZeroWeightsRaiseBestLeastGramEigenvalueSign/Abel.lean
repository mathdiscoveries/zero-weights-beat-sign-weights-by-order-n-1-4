/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Peak
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Abel inversion of the profile derivative

A square substitution in both half-line integrals produces a radial
integral on the plane. The angular integral gives the factor π after the
radial variable is squared.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Set Real
noncomputable section

private def kernel (t : ℝ) := 4*t * exp (-2*t^2)

private theorem kernel_bound (t s : ℝ) :
    |kernel (t+s)| ≤ (4*exp (t^2+1)) * exp (-s) := by
  have h1 : |t+s| ≤ exp ((t+s)^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (|t+s| - 1), sq_abs (t+s)]
  unfold kernel
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by norm_num : (0:ℝ)<4),
    mul_assoc, mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg (2*t+s), sq_nonneg (s-1)])

private theorem gauss_int : Integrable (fun x : ℝ => exp (-(x^2))) := by
  simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)

private theorem plane_int (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => kernel (t+(p.1^2+p.2^2))) (volume.prod volume) := by
  apply Integrable.mono' ((gauss_int.mul_prod gauss_int).const_mul (4*exp (t^2+1)))
  · exact (by unfold kernel; fun_prop : Continuous
      (fun p : ℝ × ℝ => kernel (t+(p.1^2+p.2^2)))).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs, ← exp_add, ← neg_add]
  exact kernel_bound _ _

private theorem square_sub (f : ℝ → ℝ) (hf : Integrable (fun u : ℝ => f (u^2))) :
    (∫ s in Ioi (0:ℝ), s^(-(1/2):ℝ) * f s) = ∫ u : ℝ, f (u^2) := by
  have h : (∫ u in Iic (0:ℝ), f (u^2)) = ∫ u in Ioi (0:ℝ), f (u^2) := by
    have he : (fun u : ℝ => f ((-u)^2)) = fun u => f (u^2) := by funext u; rw [neg_sq]
    have hs := (integral_comp_neg_Ioi 0 (fun u : ℝ => f (u^2))).symm
    rw [neg_zero] at hs
    exact hs.trans (congrArg (fun g : ℝ → ℝ => ∫ u in Ioi (0:ℝ), g u) he)
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi, h, ← two_mul,
    ← integral_const_mul, ← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 2)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  have he : (u ^ (2:ℝ)) ^ (-(1/2):ℝ) = u⁻¹ := by
    rw [← Real.rpow_mul hu'.le]
    norm_num
    exact Real.rpow_neg_one _
  rw [smul_eq_mul, he]
  norm_num [Real.rpow_two]
  field_simp

private theorem slope_line (t : ℝ) :
    -deriv M t = ∫ u : ℝ, kernel (t+u^2) := by
  have hi : Integrable (fun u : ℝ => kernel (t+u^2)) := by
    refine Integrable.mono' (gauss_int.const_mul (4*exp (t^2+1)))
      (by unfold kernel; fun_prop : Continuous (fun u : ℝ => kernel (t+u^2))).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    exact kernel_bound _ _
  change -deriv (moment (-(1/2))) t = _
  rw [← square_sub (fun s => kernel (t+s)) hi,
    (moment_derivative (a := -(1/2)) (by norm_num) t).2.deriv, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  unfold momentDiff momentFn kernel
  ring

private theorem radial (t : ℝ) :
    (∫ r in Ioi (0:ℝ), r * kernel (t+r^2)) = exp (-2*t^2) / 2 := by
  have hi := (moment_derivative (a := 0) (by norm_num) t).1
  have hd (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) :
      HasDerivAt (momentFn 0 t) (momentDiff 0 t s) s := by
    have h := ((((hasDerivAt_id' s).const_add t).pow 2).const_mul (-2 : ℝ)).exp
    unfold momentDiff momentFn
    simp only [Real.rpow_zero, one_mul]
    convert h using 1
    norm_num
    ring
  have hc : Continuous (momentFn 0 t) := by unfold momentFn; simp only [Real.rpow_zero]; fun_prop
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hi (momentFn_decay _ _)
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have he : (∫ r in Ioi (0:ℝ), (-2:ℝ) * (r * kernel (t+r^2))) = -exp (-2*t^2) := by
    simpa only [momentFn, Real.rpow_zero, one_mul, zero_sub, add_zero] using
      (show (∫ r in Ioi (0:ℝ), (-2:ℝ) * (r * kernel (t+r^2))) = 0 - momentFn 0 t 0 from by
        refine Eq.trans ?_ h
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        norm_num [kernel, momentDiff, momentFn, smul_eq_mul, Real.rpow_two]
        ring)
  rw [integral_const_mul] at he
  linarith

theorem abel (t : ℝ) :
    (∫ s in Ioi (0:ℝ), s^(-(1/2):ℝ) * (-deriv M (t+s))) = π * exp (-2*t^2) := by
  let f := fun p : ℝ × ℝ => kernel (t+(p.1^2+p.2^2))
  have hf : Integrable f (volume.prod volume) := plane_int t
  have he (u : ℝ) : -deriv M (t+u^2) = ∫ v : ℝ, f (u,v) := by
    rw [slope_line]
    simp only [f, add_assoc]
  have hi : Integrable (fun u : ℝ => -deriv M (t+u^2)) := by
    simp_rw [he]
    exact hf.integral_prod_left
  rw [square_sub (fun s => -deriv M (t+s)) hi]
  simp_rw [he]
  rw [← integral_prod _ hf]
  change (∫ p : ℝ × ℝ, f p) = _
  rw [← integral_comp_polarCoord_symm]
  calc
    _ = (∫ r in Ioi (0:ℝ), r * kernel (t+r^2)) * ∫ θ in Ioo (-π) π, (1:ℝ) := by
      rw [← setIntegral_prod_mul]
      congr with p : 1
      simp only [f, polarCoord_symm_apply, smul_eq_mul, mul_one, mul_pow, ← mul_add,
        cos_sq_add_sin_sq]
    _ = _ := by
      rw [radial]
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul, mul_one]
      rw [volume_real_Ioo_of_le (by linarith [pi_nonneg])]
      ring

end
end ReluCube
