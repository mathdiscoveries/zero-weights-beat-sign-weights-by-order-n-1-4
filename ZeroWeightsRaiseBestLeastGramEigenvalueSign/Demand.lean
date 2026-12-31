/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Positive
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Window

/-!
# A sufficient demand for each parity

Even and odd support sizes separately cover degrees of the matching
parity. The same lower bound works in both parities. The demands have
decreasing consecutive ratios, allowing finite inversion.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

theorem kernel_growth : Monotone (fun m : ℕ => (2*(m:ℝ)+1)*binKernel m) := by
  apply monotone_nat_of_le_succ
  intro m
  simp only [Nat.cast_succ]
  linarith [binKernel_step m, binKernel_pos (m+1)]

theorem even_cover {m a : ℕ} (h : a ≤ m) :
    binKernel (a+1)^2/4 * binKernel (m-a) ≤
      mass (2*m+2) (2*a+2) (fun t => max 0 (t-0)) := by
  rw [even_mass h, evenMass]
  have hp := binKernel_pos a
  have h1 := binKernel_pos (a+1)
  have h2 : ((a:ℝ)+1)*((2*a+1)*binKernel a) ≤ ((m:ℝ)+1)*((2*m+1)*binKernel m) :=
    mul_le_mul (by gcongr) (kernel_growth h) (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (binKernel_pos _).le
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ h1.le
    (binKernel_anti.antitone (Nat.le_succ a)) 2) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  field_simp
  linarith

theorem odd_cover {m a : ℕ} (h : a ≤ m) :
    binKernel (a+1)^2/4 * binKernel (m-a) ≤
      mass (2*m+3) (2*a+3) (fun t => max 0 (t-1)) := by
  rw [odd_mass h, evenMass]
  have he (i : ℕ) : binKernel (i+1) = (2*(i:ℝ)+1)*binKernel i / (2*(i+1)) := by
    rw [eq_div_iff (by positivity)]
    linarith [binKernel_step i]
  have h1 := kernel_growth (Nat.succ_le_succ h)
  simp only [Nat.cast_succ, he] at h1
  have hp := binKernel_pos a
  have hq := binKernel_pos (m-a)
  rw [he a]
  field_simp at h1 ⊢
  linarith

/-- Degree multiplicity divided by the diagonal lower estimate for parity p. -/
def demand (n p a : ℕ) := 4 * frequency n (2*a+2+p) / binKernel (a+1)^2

/-- Number of available supports of size 2m+2+p. -/
def lengthFor (n p : ℕ) := (n-p)/2

theorem demand_pos {n p a : ℕ} (ha : a < lengthFor n p) : 0 < demand n p a := by
  unfold lengthFor at ha
  have := Nat.choose_pos (show 2*a+2+p ≤ n by omega)
  have := binKernel_pos (a+1)
  unfold demand frequency
  positivity

theorem demand_nonneg (n p a : ℕ) : 0 ≤ demand n p a := by
  unfold demand frequency
  positivity

def stepRatio (n d : ℕ) := ((n-d:ℕ):ℝ)/((d:ℝ)+1)

theorem frequency_step (n d : ℕ) : frequency n (d+1) = frequency n d * stepRatio n d := by
  unfold frequency stepRatio
  field_simp
  exact_mod_cast Nat.choose_succ_right_eq n d

theorem demand_step (n p a : ℕ) :
    demand n p (a+1) = demand n p a *
      (stepRatio n (2*a+2+p) * stepRatio n (2*a+2+p+1) *
        (1+1/(2*(a:ℝ)+3))^2) := by
  unfold demand
  rw [show 2*(a+1)+2+p = 2*a+2+p+1+1 by omega, frequency_step, frequency_step]
  have he : binKernel (a+1)*(2*(a:ℝ)+3) = binKernel (a+1+1)*(2*a+4) := by
    have h := binKernel_step (a+1)
    rw [Nat.cast_succ] at h
    linarith
  rw [show 1+1/(2*(a:ℝ)+3) = binKernel (a+1)/binKernel (a+1+1) by
    have := binKernel_pos (a+1+1)
    field_simp
    linarith]
  have := binKernel_pos (a+1)
  have := binKernel_pos (a+1+1)
  field_simp

theorem demand_ratio (n p a b j : ℕ) (hab : a ≤ b) :
    demand n p a * demand n p (b+j) ≤ demand n p b * demand n p (a+j) := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, demand_step n p (b+j), demand_step n p (a+j),
      ← mul_assoc, ← mul_assoc (demand n p b)]
    apply mul_le_mul ih _ _ (mul_nonneg (demand_nonneg ..) (demand_nonneg ..))
    · unfold stepRatio
      gcongr
    · unfold stepRatio
      positivity

end
end ReluCube
