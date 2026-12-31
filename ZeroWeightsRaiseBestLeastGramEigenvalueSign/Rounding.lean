/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Construction
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Window

/-!
# Real mixture weights by integer replication

Multiply each quota by the number of labels and take the next larger
integer. The resulting finite construction costs at most one additional
unit of unnormalized mass.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

theorem normalized_lower {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (k : ι → ℕ) (hk : ∀ j, k j ≤ n)
    (b : ι → ℝ) (hb : ∀ j, b j ∈ ({0,1} : Set ℝ))
    (B : ℝ) (h : ∀ d ≤ n, frequency n d * (Fintype.card ι * B) ≤
      ∑ j, mass (k j) d (fun t => max 0 (t-b j))) :
    ∃ ν : Layer n {-1,0,1}, B ≤ ν.lamMin ∧
      ∃ β : ν.Ω → ℝ, Measurable β ∧
        ∀ ω, β ω ∈ ({0,1} : Set ℝ) ∧ ∀ t, ν.g ω t = max 0 (t - β ω) := by
  refine support_lower k hk b hb B fun d hd => ?_
  have he : (4:ℝ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (h d hd)
    (by positivity : (0:ℝ) ≤ 4^n)).trans_eq ?_)
  · rw [frequency, he]
    field_simp
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mass, show (4:ℝ)^n = 4^(n-k j)*4^(k j) by rw [← pow_add, Nat.sub_add_cancel (hk j)]]
  field_simp

theorem weighted_lower {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (k : ι → ℕ) (hk : ∀ j, k j ≤ n)
    (b : ι → ℝ) (hb : ∀ j, b j ∈ ({0,1} : Set ℝ))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : ∀ d ≤ n, frequency n d ≤ ∑ j, w j * mass (k j) d (fun t => max 0 (t-b j))) :
    ∃ ν : Layer n {-1,0,1}, 1/((∑ j, w j)+1) ≤ ν.lamMin ∧
      ∃ β : ν.Ω → ℝ, Measurable β ∧
        ∀ ω, β ω ∈ ({0,1} : Set ℝ) ∧ ∀ t, ν.g ω t = max 0 (t - β ω) := by
  let r := (Fintype.card ι : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  let count := fun j => ⌊r*w j⌋₊+1
  let J := Σ j, Fin (count j)
  have : Nonempty J := ⟨⟨Classical.arbitrary ι, ⟨0, Nat.succ_pos _⟩⟩⟩
  have hq : (Fintype.card J:ℝ) * (1/((∑ j, w j)+1)) ≤ r := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀
      (by have := sum_nonneg (s := univ) (fun j _ => hw j); positivity)]
    simp only [J, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, count, Nat.cast_succ]
    refine le_trans (sum_le_sum fun j _ =>
      add_le_add_left (Nat.floor_le (mul_nonneg hr (hw j))) 1) ?_
    simp [sum_add_distrib, ← mul_sum, r, mul_add]
  refine normalized_lower (fun i : J => k i.1) (fun i => hk _) (fun i => b i.1)
    (fun i => hb _) _ fun d hd => ?_
  refine (mul_le_mul_of_nonneg_left hq (by unfold frequency; positivity)).trans ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (h d hd) hr).trans ?_
  rw [mul_sum, Fintype.sum_sigma]
  refine sum_le_sum fun j _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, count, Nat.cast_succ]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by unfold mass; positivity)

end
end ReluCube
