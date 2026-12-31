/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Upper

/-!
# Separating two support thresholds

The translated kernel begins at displacement x+s. A fixed positive
gap to t permits truncation with arbitrarily small convolution loss.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real

theorem separated {x s t ε : ℝ} (hs : 0 < s) (ht : x+s < t)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      let A := startIndex x n
      let B := pairOffset s n
      0 < A ∧ n ≤ 5*A ∧ ∃ D : ℕ, B < D ∧ (D:ℝ)+1 ≤ C*((D:ℝ)-B) ∧
        ∀ m : ℕ, t*√(n:ℝ) < 2*(m:ℝ)+3-(n:ℝ)/2 →
          A+D ≤ m ∧ 4*(↑(D-B:ℕ):ℝ) ≤ ε^2*↑(m-A-D:ℕ) := by
  let δ := ε^2*(t-x-s)/16
  have hd : 0 < δ := by unfold δ; have : 0 < t-x-s := (by linarith); positivity
  have hgap : 0 < ε^2*(t-x-s-δ)-4*δ := by
    have : ε^2*(t-x-s) = 16*δ := by unfold δ; ring
    nlinarith [mul_pos hd (show 0 < 1-ε^2 by nlinarith)]
  let C := (s+δ)/δ+4
  have hc : 4 ≤ C := by unfold C; linarith [show 0 < (s+δ)/δ by positivity]
  have hcg : 0 < C*δ-(s+δ) := by unfold C; rw [add_mul,div_mul_cancel₀ _ hd.ne']; linarith
  refine ⟨C,hc,?_⟩
  filter_upwards [(pair_limit (start_limit x)).eventually
    (lt_mem_nhds (show (1:ℝ)/5 < 1/4 by norm_num)), eventually_gt_atTop 0,
    (root_top.const_mul_atTop hgap).eventually (eventually_gt_atTop (8+3*ε^2)),
    (root_top.const_mul_atTop hcg).eventually (eventually_gt_atTop (2*C+2)),
    (root_top.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually (eventually_ge_atTop (-x))]
      with n hn hn0 h1 h2 hx
  let A := startIndex x n
  let B := pairOffset s n
  let D := pairOffset (s+δ) n
  have hl : (n:ℝ) < 5*(A:ℝ) := by
    linarith [(lt_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp hn]
  have hn' : n < 5*A := by exact_mod_cast hl
  have ha : (A:ℝ) ≤ (n:ℝ)/4+x*√(n:ℝ)/2 := Nat.floor_le (by
    nlinarith [mul_le_mul_of_nonneg_right hx (sqrt_nonneg (n:ℝ)), sq_sqrt (Nat.cast_nonneg n)])
  have hb : (B:ℝ) ≤ s*√(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hb' : s*√(n:ℝ)/2 < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have hd₁ : (D:ℝ) ≤ (s+δ)*√(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hd₂ : (s+δ)*√(n:ℝ)/2 < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hc' : 0 < C := by linarith
  have hD : (D:ℝ)+1 ≤ C*((D:ℝ)-B) := by
    linarith only [h2,hd₁,mul_lt_mul_of_pos_left hd₂ hc',mul_le_mul_of_nonneg_left hb hc'.le]
  have hBD : B < D := by
    have : (0:ℝ) < (D:ℝ)-B := pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity) hD) hc'.le
    exact_mod_cast sub_pos.mp this
  refine ⟨by change 0 < A; omega, hn'.le, D, hBD, hD, ?_⟩
  intro m hm
  have h : 4*((D:ℝ)-B) < ε^2*((m:ℝ)-A-D) := by
    have hh := mul_lt_mul_of_pos_left hm (sq_pos_of_pos he)
    linarith only [h1,hh,hd₁,hb',mul_le_mul_of_nonneg_left ha (sq_nonneg ε),
      mul_le_mul_of_nonneg_left hd₁ (sq_nonneg ε)]
  have hm' : A+D ≤ m := by
    have hpos : (0:ℝ) < (m:ℝ)-A-D := pos_of_mul_pos_right
      (lt_trans (by have : (B:ℝ) < D := (by exact_mod_cast hBD); linarith) h) (sq_nonneg ε)
    exact_mod_cast (show (A:ℝ)+D ≤ m by linarith)
  refine ⟨hm', ?_⟩
  change 4*(↑(D-B:ℕ):ℝ) ≤ ε^2*↑(m-A-D:ℕ)
  rw [Nat.cast_sub hBD.le, Nat.cast_sub (by omega : D ≤ m-A),
    Nat.cast_sub (by omega : A ≤ m)]
  exact h.le

end ReluCube
