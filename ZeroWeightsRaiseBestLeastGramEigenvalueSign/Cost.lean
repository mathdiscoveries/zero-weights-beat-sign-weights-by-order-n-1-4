/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Price

/-!
# The limiting cost of the finite inverse

A Gaussian bound gives an integrable majorant for the histograms of
each parity. Their integrals converge at any converging displacement.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real Finset
noncomputable section

theorem frequency_bound {n : ℕ} (hn : 0 < n) {C : ℝ}
    (hc : ∀ d ≤ n, √(n:ℝ)*n.choose d/2^n ≤ C*exp (-(displacement n d)^2))
    {a : ℕ} {x : ℝ} (ha : x-1 < displacement n (2*a)) {s : ℝ} (hs : 0 < s)
    {p : ℕ} (hd : 2*(a+pairOffset s n)+2+p ≤ n) (hC : 0 < C) :
    √(n:ℝ)*frequency n (2*(a+pairOffset s n)+2+p) ≤
    C*(exp ((x-1)^2)*exp (-(1/2)*s^2)) := by
  let d := 2*(a+pairOffset s n)+2+p
  have h1 : s + (x-1) ≤ displacement n d := by
    rw [displacement, lt_div_iff₀ (by positivity)] at ha
    push_cast at ha
    rw [displacement, le_div_iff₀ (by positivity)]
    simp only [d, pairOffset, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.lt_floor_add_one (s*√(n:ℝ)/2), Nat.cast_nonneg (α := ℝ) p]
  rw [frequency, ← mul_div_assoc, ← Real.exp_add]
  refine (hc d hd).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, sq_nonneg (displacement n d-s/2),
    sq_nonneg (x-1+s/2)]

/-- Histogram for the normalized cost starting at a. -/
def priceHist (n p a : ℕ) := histogram n (lengthFor n p - a) (price n p a)

theorem hist_bound {a : ℕ → ℕ} {x : ℝ}
    (ha : Tendsto (fun n => displacement n (2*a n)) atTop (𝓝 x)) (p : ℕ) :
    ∃ F : ℝ → ℝ, IntegrableOn F (Set.Ioi 0) ∧
      ∀ᶠ n in atTop, ∀ s : ℝ, 0 < s → ‖priceHist n p (a n) s‖ ≤ F s := by
  obtain ⟨C,hC,hc⟩ := gaussian_bound
  let B := 1/√π/2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨fun s => 4*C*exp ((x-1)^2)/B^2 *
      (s^(-(1/2):ℝ)*exp (-(1/2)*s^2)),
    (integrableOn_rpow_mul_exp_neg_mul_sq one_half_pos
      (by norm_num : (-1:ℝ) < -(1/2))).const_mul _, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hc,
    ha.eventually (lt_mem_nhds (by linarith : x-1<x)),
    kernel_limit.eventually (lt_mem_nhds (show B < 1/√π by
      unfold B
      exact half_lt_self (by positivity)))] with n hn hnC hnA hnB
  intro s hs
  unfold priceHist
  by_cases hr : pairOffset s n < lengthFor n p - a n
  · have hd : 2*(a n + pairOffset s n)+2+p ≤ n := by unfold lengthFor at hr; omega
    have hk := frequency_bound hn hnC hnA hs hd hC
    have hl : B ≤ √(n:ℝ)*binKernel (a n+pairOffset s n+1) :=
      hnB.le.trans (mul_le_mul_of_nonneg_left (binKernel_anti.antitone (by omega)) (by positivity))
    rw [histogram_eq hs hn hr, price_eq hn, Real.norm_of_nonneg (by
      have := binKernel_pos (pairOffset s n)
      unfold frequency
      positivity)]
    refine le_trans (div_le_div₀ (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_left (price_bound hs n) (by norm_num : (0:ℝ) ≤ 2))
      hk (by unfold frequency; positivity) (by positivity)) (by positivity)
      (pow_le_pow_left₀ hb.le hl 2)) ?_
    rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
    exact le_of_eq (by ring)
  rw [histogram_out hs hn (le_of_not_gt hr), norm_zero]
  positivity


theorem cost_limit {a : ℕ → ℕ} {x : ℝ}
    (ha : Tendsto (fun n => displacement n (2*a n)) atTop (𝓝 x)) (p : ℕ) :
    Tendsto (fun n => cost n p (a n)/(n:ℝ)^(3/4:ℝ)) atTop (𝓝 (M x)) := by
  obtain ⟨F,hF,hb⟩ := hist_bound ha p
  have hlim : ∀ᵐ s ∂volume.restrict (Set.Ioi (0:ℝ)),
      Tendsto (fun n => priceHist n p (a n) s) atTop (𝓝 (momentFn (-(1/2)) x s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hd : Tendsto (fun n => displacement n (2*(a n + pairOffset s n)))
        atTop (𝓝 (x+s)) := by
      have h := ha.add ((grid_limit hs).const_mul 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
      apply h.congr'
      filter_upwards with n
      simp only [displacement, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      ring
    apply (price_limit ha p hs).congr'
    filter_upwards [(pair_limit hd).eventually (gt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/3)),
      eventually_gt_atTop (3*(p+2))] with n h hn
    have hn0 : 0 < n := by omega
    have hj : 3*(a n+pairOffset s n) < n := by
      exact_mod_cast (show 3*((a n + pairOffset s n:ℕ):ℝ) < n by
        linarith [(div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp h])
    exact (histogram_eq hs hn0 (by unfold lengthFor; omega :
      pairOffset s n < lengthFor n p - a n) _).symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun n => priceHist n p (a n)) (f := momentFn (-(1/2)) x) F
    (Eventually.of_forall fun _ => (histogram_int _ _ _).integrableOn.aestronglyMeasurable)
    (by
      filter_upwards [hb] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hn s hs) hF hlim
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [priceHist, histogram_pos_total hn, price, cost, abelSum, sum_div]

end
end ReluCube
