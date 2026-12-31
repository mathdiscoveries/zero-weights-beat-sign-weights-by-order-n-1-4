/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Mass
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Pair

/-!
# Adjacent-degree masses on an active cube

The change of normalization between adjacent degrees is paid for by
a one-step shift of the finite Abel kernel.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


private theorem pair_scale {x y u v c d z w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : x^2/u + y^2/v ≤ z) (hc : 0 ≤ c) (hcu : c*u ≤ w) (hdv : d*v ≤ w) :
    c*x^2 + d*y^2 ≤ w*z := by
  calc
    _ = c*u * (x^2/u) + d*v * (y^2/v) := by field_simp
    _ ≤ w * (x^2/u + y^2/v) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hcu (by positivity))
        (mul_le_mul_of_nonneg_right hdv (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left h ((mul_nonneg hc hu.le).trans hcu)

private theorem scaled_coeff {k m a : ℕ} (ha : a < m) (hk : 2*a+2 ≤ k)
    {r : ℝ} (hr : 1 ≤ r) (he : (k:ℝ) - (2*a+2) ≤ r*(2*(m-a:ℝ)-1)) :
    ((k.choose (2*a+3)):ℝ) * sizeSq m (counts m (a+1)) ≤
      r * (k.choose (2*a+2):ℝ) * sizeSq m (counts m a) := by
  have hh := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_succ_right_eq k (2*a+2))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at hh
  push_cast at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*a+2+1 by positivity)
  calc
    _ = ((k:ℝ)-(2*a+2)) * ((k.choose (2*a+2):ℝ) * sizeSq m (counts m (a+1))) := by
      change (k.choose (2*a+2+1):ℝ) * _ * _ = _
      rw [mul_right_comm, hh]
      ring
    _ ≤ r*(2*(m-a:ℝ)-1) * ((k.choose (2*a+2):ℝ) * sizeSq m (counts m (a+1))) :=
      mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity) (counts_size_pos ha).le)
    _ = r * (k.choose (2*a+2):ℝ) * sizeSq m (counts m a) * (2*a+1) := by
      linear_combination r * (k.choose (2*a+2):ℝ) * norm_step ha
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (counts_size_pos ha.le).le)

theorem mass_scale {g : ℝ → ℝ} (hg : IsAct g) {m l a : ℕ} (ha : a < m) (hl : a ≤ l)
    {r : ℝ} (hr : 1 ≤ r) (he : (m:ℝ)+l-2*a ≤ r*(2*(m-a:ℝ)-1)) :
    mass (m+l+2) (2*a+2) g + mass (m+l+2) (2*a+3) g ≤
      r * ((m+l+2).choose (2*a+2):ℝ) * sizeSq m (counts m a) *
        (4 * sizeSq l (counts l a)) / 4^(m+l+2) := by
  have h := adjacent_transform hg ha hl
  rw [← two_mul, show 2*a+1+2=2*a+3 by omega] at h
  unfold mass
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine pair_scale (counts_size_pos ha.le) (counts_size_pos ha) h (by positivity) ?_
    (scaled_coeff ha (by omega) hr (by push_cast; linarith))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hr)
    (counts_size_pos ha.le).le


private theorem even_to_norm {m a : ℕ} (ha : a ≤ m) :
    evenMass m a = ((2*m+2).choose (2*a+2):ℝ) * sizeSq m (counts m a) *
      (4 * sizeSq m (counts m a)) / 4^(2*m+2) := by
  rw [← even_mass ha, mass, even_bias_zero ha, mul_pow, mul_pow,
    show ((-1:ℝ)^a)^2 = 1 by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp]
  ring

theorem even_pair {g : ℝ → ℝ} (hg : IsAct g) {m a : ℕ} (ha : a < m) :
    mass (2*m+2) (2*a+2) g + mass (2*m+2) (2*a+3) g ≤
      2*((m:ℝ)-a)/(2*((m:ℝ)-a)-1) * evenMass m a := by
  have hm : (a:ℝ)+1 ≤ m := by exact_mod_cast ha
  have hp : 0 < 2*((m:ℝ)-a)-1 := by linarith
  have h := mass_scale hg ha ha.le
    (show 1 ≤ 2*((m:ℝ)-a)/(2*((m:ℝ)-a)-1) by rw [le_div_iff₀ hp]; linarith)
    (by rw [div_mul_cancel₀ _ hp.ne']; linarith)
  rw [← two_mul] at h
  refine h.trans_eq ?_
  rw [even_to_norm ha.le]
  ring

private theorem choose_up {n k : ℕ} (hk : k ≤ n) :
    ((n+1).choose k:ℝ) = (n.choose k:ℝ) * (n+1) / ((n:ℝ)+1-k) := by
  have h := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_mul_succ_eq n k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n+1)] at h
  push_cast at h
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  exact (eq_div_iff (by linarith : (n:ℝ)+1-k ≠ 0)).mpr h.symm

theorem norm_up {m a : ℕ} (ha : a ≤ m) :
    sizeSq (m+1) (counts (m+1) a) = 2*(2*((m:ℝ)-a)+1)/(m+1) *
      sizeSq m (counts m a) := by
  have h := counts_norm (m+1) a (by omega)
  rw [choose_up ha, show m+1-a=m-a+1 by omega] at h
  have hc : (((m-a:ℕ):ℝ)+1) * Nat.centralBinom (m-a+1) =
      2 * (2*((m-a:ℕ):ℝ)+1) * Nat.centralBinom (m-a) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (m-a)
  rw [Nat.cast_sub ha] at hc
  have hp : 0 < (m.choose a:ℝ) := by exact_mod_cast Nat.choose_pos ha
  have hm : (a:ℝ) ≤ m := by exact_mod_cast ha
  rw [← mul_div_assoc, div_eq_iff (by linarith : (m:ℝ)+1-a ≠ 0)] at h
  apply mul_right_cancel₀ hp.ne'
  rw [mul_assoc _ (sizeSq m _), counts_norm m a ha, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination h + (Nat.centralBinom a:ℝ) * hc

theorem odd_pair {g : ℝ → ℝ} (hg : IsAct g) {m a : ℕ} (ha : a ≤ m) :
    mass (2*m+3) (2*a+2) g + mass (2*m+3) (2*a+3) g ≤
      (2*(m:ℝ)+3)/(2*m+2) * evenMass m a := by
  have h := mass_scale hg (Nat.lt_succ_of_le ha) ha (le_refl 1) (by push_cast; linarith)
  rw [show m+1+m+2 = 2*m+3 by omega] at h
  refine h.trans_eq ?_
  rw [norm_up ha, choose_up (show 2*a+2 ≤ 2*m+2 by omega), even_to_norm ha,
    pow_succ (4:ℝ) (2*m+2)]
  push_cast
  have hm : (a:ℝ) ≤ m := by exact_mod_cast ha
  have hp : 0 < 2*(m:ℝ)+2+1-(2*a+2) := by linarith
  rw [show 2*((m:ℝ)-a)+1=2*m+2+1-(2*a+2) by ring]
  ring_nf
  have hn : 1+(m:ℝ)*2-a*2 ≠ 0 := by linarith
  field_simp [hn]
  ring

theorem even_endpoint {g : ℝ → ℝ} (hg : IsAct g) {m : ℕ} (hm : 0 < m) :
    mass (2*m+2) (2*m+2) g + mass (2*m+2) (2*m+3) g ≤ evenMass m m := by
  have h := adjacent_transform hg (show m-1 < m by omega) (le_refl m)
  rw [← two_mul, show m-1+m+1+2=2*m+2 by omega, show m-1+1=m by omega] at h
  have h0 := (le_add_of_nonneg_left (div_nonneg (sq_nonneg _)
    (counts_size_pos (Nat.sub_le m 1)).le)).trans h
  have hp := (div_le_iff₀ (counts_size_pos (le_refl m))).mp h0
  rw [even_to_norm le_rfl, mass, mass, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (by omega : 2*m+2 < 2*m+3)]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.cast_one, one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact hp.trans_eq (mul_comm _ _)


end ReluCube
