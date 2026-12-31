/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.SignLower
public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Sharp asymptotic for the sign supremum

The two bounds have the same expression in terms of the Wallis product,
with arguments that differ by at most one.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real.Wallis

/-- Odd-dimensional values expressed through the Wallis product. -/
noncomputable def wallisValue (j : ℕ) : ℝ := (W j)⁻¹ / (4*(j:ℝ)+2)

theorem wallis_even (j : ℕ) :
    (2 * middle (2*j))^2 / 2^(2*(2*j)+3) = wallisValue j := by
  have he : ((2*j).factorial:ℝ) = middle (2*j) * j.factorial * j.factorial := by
    unfold middle
    rw [show 2*j/2 = j by omega, two_mul]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial j j).symm
  unfold wallisValue
  rw [W_eq_factorial_ratio, he, inv_div, show 2*(2*j)+3 = 4*j+3 by ring, pow_add]
  field_simp
  ring

theorem wallis_middle (m : ℕ) :
    (2 * middle m)^2 / 2^(2*m+3) = wallisValue ((m+1)/2) := by
  obtain ⟨j,hj⟩ : ∃ j, m = 2*j ∨ m = 2*j+1 := ⟨m/2,by omega⟩
  rcases hj with rfl | rfl
  · rw [show (2*j+1)/2 = j by omega, wallis_even]
  · have he : middle (2*(j+1)) = 2 * middle (2*j+1) := by
      unfold middle
      rw [show 2*(j+1)/2 = j+1 by omega, show (2*j+1)/2 = j by omega,
        show 2*(j+1) = 2*j+1+1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half]
      push_cast
      ring
    rw [show (2*j+1+1)/2 = j+1 by omega, ← wallis_even, he,
      show 2*(2*(j+1))+3 = 2*(2*j+1)+3+2 by omega, pow_add (2:ℝ) _ 2]
    ring

theorem sign_squeeze (n : ℕ) (hn : 3 ≤ n) :
    wallisValue (n/4) ≤ U n {-1,1} ∧ U n {-1,1} ≤ wallisValue ((n-1)/4) := by
  obtain ⟨m,hm⟩ : ∃ m, n = 2*m+3 ∨ n = 2*m+4 := ⟨(n-3)/2,by omega⟩
  rcases hm with rfl | rfl
  · rw [sign_odd_exact, wallis_middle, show (2*m+3)/4 = (m+1)/2 by omega,
      show (2*m+3-1)/4 = (m+1)/2 by omega]
    exact ⟨le_rfl,le_rfl⟩
  · rw [show (2*m+4)/4 = (m+1+1)/2 by omega, show (2*m+4-1)/4 = (m+1)/2 by omega,
      ← wallis_middle, ← wallis_middle]
    exact ⟨sign_even_lower m, sign_even_upper m⟩

theorem wallis_limit (f : ℕ → ℕ) (hf : ∀ n, 4*f n ≤ n ∧ n ≤ 4*f n + 4) :
    Tendsto (fun n : ℕ => (n:ℝ) * wallisValue (f n)) atTop (𝓝 (2/Real.pi)) := by
  have ht : Tendsto f atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [eventually_ge_atTop (4*k+4)] with n hn
    have h := hf n
    omega
  let D (n : ℕ) := 4*(f n:ℝ)+2
  have hD : Tendsto D atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop.comp ht).const_mul_atTop (by norm_num : (0:ℝ) < 4))
  have h : Tendsto (fun n : ℕ => (n:ℝ) / D n) atTop (𝓝 1) := by
    have h0 := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1:ℝ))
    have h2 := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hD
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => 1 - 2 / D n) atTop (𝓝 1) by simpa using (h0.sub h2))
      (show Tendsto (fun n => 1 + 2 / D n) atTop (𝓝 1) by simpa using (h0.add h2)) ?_ ?_
    · intro n
      have hp : 0 < D n := by unfold D; positivity
      have hn : 4*(f n:ℝ) ≤ n := by exact_mod_cast (hf n).1
      field_simp
      unfold D
      linarith
    · intro n
      have hp : 0 < D n := by unfold D; positivity
      have hn : (n:ℝ) ≤ 4*(f n:ℝ)+4 := by exact_mod_cast (hf n).2
      field_simp
      unfold D
      linarith
  have h' := (tendsto_W_nhds_pi_div_two.comp ht).inv₀ (by positivity)
  rw [show (2:ℝ)/Real.pi = 1 * (Real.pi/2)⁻¹ by rw [one_mul, inv_div]]
  apply (h.mul h').congr'
  filter_upwards with n
  simp only [wallisValue, D, Function.comp_apply]
  ring

theorem sign_limit :
    Tendsto (fun n : ℕ => (n:ℝ) * U n {-1,1}) atTop (𝓝 (2/Real.pi)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (wallis_limit (fun n => n/4) (by intro n; omega))
    (wallis_limit (fun n => (n-1)/4) (by intro n; omega)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact mul_le_mul_of_nonneg_left (sign_squeeze n hn).1 (by positivity)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact mul_le_mul_of_nonneg_left (sign_squeeze n hn).2 (by positivity)

end ReluCube
