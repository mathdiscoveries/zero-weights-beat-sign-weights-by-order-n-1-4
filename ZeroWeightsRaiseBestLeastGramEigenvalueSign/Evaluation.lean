/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Arithmetic
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Series
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Enclosure

/-!
# Correctness of the shared-denominator recurrence

The even and odd terms integrate the Taylor polynomial for the profile
and for its derivative divided by −4, respectively.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


namespace Sample

/-- Taylor coefficient for the exponential in the squared variable. -/
noncomputable def c (n : ℕ) : ℝ := (-2:ℝ)^n / n.factorial

theorem c_succ (n : ℕ) : (n+1 : ℝ) * c (n+1) = -2 * c n := by
  simp only [c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private theorem moment_update (k : ℕ) :
    (4 * (b+4)^k)*904381 + 2 * (k+1 : ℝ) * (-95619) * J k =
      (2 * (k+1 : ℝ) + 1) * 250000 * J (k+1) := by
  have h := J_step k
  rw [pow_succ] at h
  unfold b at h ⊢
  linarith

private theorem boundary_update (k : ℕ) :
    (4 * (b+4)^k)*904381 = 250000 * (4*(b+4)^(k+1)) := by
  rw [pow_succ]
  unfold b
  ring

set_option maxHeartbeats 1600000 in
theorem accum_correct (n : ℕ) :
    let s := accum n
    (s.evenTerm : ℝ) = s.den * c n * J (2*n) ∧
    (s.oddTerm : ℝ) = s.den * c n * J (2*n+1) ∧
    (s.boundary : ℝ) = s.den * c n * (4 * (b+4)^(2*n+1)) ∧
    (s.evenSum : ℝ) = s.den * partialSum 0 n ∧
    (s.oddSum : ℝ) = s.den * partialSum 1 n := by
  induction n with
  | zero =>
    have h := J_step 0
    rw [J_zero] at h
    norm_num [accum, J_zero, c, partialSum, b] at h ⊢; linarith
  | succ n ih =>
    obtain ⟨h0,h1,h2,h3,h4⟩ := ih
    let s := accum n
    let k := 2*n+1
    let p := (k:ℝ) + 1
    let d := 2*p+1
    let e := d+2
    let m := d*e*250000^2*((n:ℝ)+1)
    let u := (s.boundary:ℝ)*904381 + 2*p*(-95619)*s.oddTerm
    let z := (s.boundary:ℝ)*904381*d
    have hu : u = s.den * c n * (d*250000 * J (k+1)) := by
      unfold u d p
      rw [← moment_update, show (s.boundary:ℝ) = _ from h2,
        show (s.oddTerm:ℝ) = _ from h1]
      unfold s k
      ring
    have hz : z = s.den * c n * (4 * (b+4)^(k+1)) * 250000 * d := by
      unfold z
      rw [show (s.boundary:ℝ) = _ from h2]
      unfold s k
      rw [mul_assoc _ (4 * _), boundary_update]
      ring
    have hv : z*904381 + 2*(p+1)*(-95619)*u =
        s.den * c n * d * 250000 * (e*250000 * J (k+1+1)) := by
      have h := moment_update (k+1)
      rw [Nat.cast_succ] at h
      rw [hz, hu, show e = 2*(p+1)+1 by unfold e d; ring]
      unfold p
      rw [← h]
      ring
    have ht : z*904381 = s.den * c n * (4*(b+4)^(k+1+1)) * 250000^2 * d := by
      rw [hz]
      have h := boundary_update (k+1)
      linear_combination (s.den * c n * 250000 * d) * h
    have hc : (s.den:ℝ) * m * c (n+1) = s.den * d * e * 250000^2 * (-2 * c n) := by
      unfold m
      rw [← c_succ]
      ring
    have hk : k + 1 = 2*(n+1) := by unfold k; omega
    have hp : 2*(n:ℝ)+2 = p := by unfold p k; push_cast; ring
    simp only [accum, advance, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat,
      Int.cast_natCast, Int.cast_add, Int.cast_one, hp]
    refine ⟨?_,?_,?_,?_,?_⟩
    · change -2*u*e*250000 = (s.den:ℝ) * m * c (n+1) * J _
      rw [hu, hk, hc]
      ring
    · change -2*(z*904381 + 2*(p+1)*(-95619)*u) = (s.den:ℝ) * m * c (n+1) * J _
      rw [hv, hk, hc]
      ring
    · change -2*z*904381*e = (s.den:ℝ) * m * c (n+1) * (4 * (b+4)^_)
      rw [mul_assoc (-2) z, ht, hk, hc]
      ring
    · rw [h3, h0, partialSum_succ, Nat.add_zero]
      unfold c
      ring
    · rw [h4, h1, partialSum_succ]
      unfold c
      ring

theorem polynomial_bounds :
    1.8099174 < partialSum 0 96 ∧ partialSum 0 96 < 1.8099175 ∧
    -0.00000052 < partialSum 1 96 ∧ partialSum 1 96 < -0.00000051 := by
  let s := accum 96
  have h : 0 < (s.den:ℝ) ∧
      18099174 * (s.den:ℝ) < 10000000 * s.evenSum ∧
      10000000 * (s.evenSum:ℝ) < 18099175 * s.den ∧
      -52 * (s.den:ℝ) < 100000000 * s.oddSum ∧
      100000000 * (s.oddSum:ℝ) < -51 * s.den := by
    exact_mod_cast integer_bounds
  obtain ⟨_,_,_,he,ho⟩ := accum_correct 96
  change (s.evenSum:ℝ) = (s.den:ℝ) * partialSum 0 96 at he
  change (s.oddSum:ℝ) = (s.den:ℝ) * partialSum 1 96 at ho
  rw [he, ho] at h
  obtain ⟨hd,ha,hb,hc,hd'⟩ := h
  refine ⟨lt_of_mul_lt_mul_left ?_ hd.le, lt_of_mul_lt_mul_left ?_ hd.le,
    lt_of_mul_lt_mul_left ?_ hd.le, lt_of_mul_lt_mul_left ?_ hd.le⟩ <;> linarith

theorem initial_bounds : 1.809917 < M b ∧ M b < 1.8099179 ∧
    0 < deriv M b ∧ deriv M b < 0.0000022 := by
  obtain ⟨ha,hb,hc,hd⟩ := polynomial_bounds
  have h0 := abs_le.mp (series_error (e := 0) (by decide))
  have h1 := abs_le.mp (series_error (e := 1) le_rfl)
  rw [profile, slope]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Sample

/-- The differentiable profile has just one stationary point, its strict
global maximum. The intervals specify the digits in the numerical descriptions
of the location, height and both constants involving the height. -/
theorem critical_point :
    Differentiable ℝ M ∧
    ∃ t₀ : ℝ, (∀ t, deriv M t = 0 ↔ t = t₀) ∧ (∀ t, t ≠ t₀ → M t < M t₀) ∧
      -0.382476 < t₀ ∧ t₀ < -0.382475 ∧
      1.809917 < M t₀ ∧ M t₀ < 1.809918 ∧
      0.276255 < 1 / (2 * M t₀) ∧ 1 / (2 * M t₀) < 0.276256 ∧
      0.43394 < Real.pi * (1 / (2 * M t₀)) / 2 ∧
      Real.pi * (1 / (2 * M t₀)) / 2 < 0.43395 := by
  obtain ⟨a,ha,hm⟩ := peak_exists
  obtain ⟨hl,hu,hd,he⟩ := Sample.initial_bounds
  obtain ⟨h1,h2,h3,h4⟩ := peak_enclosure ((ha a).mpr rfl) hl hu hd he
  exact ⟨M_differentiable,a,ha,hm,h1,h2,h3,h4,constant_enclosure h3 h4⟩

end ReluCube
