/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Cost

/-!
# Location and value of the maximum cost

Once the transformed demand decreases it can never increase again.
Strict comparison with two fixed displacements therefore localizes
the maximizing indices without a separate estimate at either tail.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Finset
noncomputable section

theorem cost_drop {n p i j : ℕ} (hij : i ≤ j)
    (hi : cost n p (i+1) ≤ cost n p i) :
    cost n p (j+1) ≤ cost n p j := by
  by_cases h : j < lengthFor n p
  · exact after_drop (fun _ h => demand_pos h)
      (fun a b k hab _ => demand_ratio n p a b k hab) hij h hi
  simp [cost, abelSum, Nat.sub_eq_zero_of_le (le_of_not_gt h),
    Nat.sub_eq_zero_of_le (show lengthFor n p ≤ j+1 by omega)]

theorem cost_before {n p i j b : ℕ} (hij : i ≤ j) (hi : cost n p i < cost n p j)
    (hb : b ≤ i) : cost n p b ≤ cost n p i := by
  have hd (k : ℕ) (hk : k ≤ i) : cost n p k ≤ cost n p (k+1) := by
    by_contra! hc
    apply hi.not_ge
    clear hi
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (cost_drop (hk.trans hj) hc.le).trans ih
  clear hi hij
  induction i, hb using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => exact (ih (fun k hk => hd k (by omega))).trans (hd i (by omega))

theorem cost_le_total (n p i : ℕ) :
    cost n p i ≤ ∑ j ∈ range (lengthFor n p), quota n p j := by
  have he (k : ℕ) (hk : lengthFor n p ≤ k) : cost n p k = 0 := by
    simp [cost, abelSum, Nat.sub_eq_zero_of_le hk]
  by_cases h : i ≤ lengthFor n p
  · rw [← sum_range_add_sum_Ico (quota n p) h, sum_Ico_eq_sum_range]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => quota_nonneg ..) ?_
    refine le_trans (le_of_eq ?_) (sum_le_sum (fun j _ =>
      le_max_right 0 (cost n p (i+j) - cost n p (i+j+1))))
    rw [sum_sub_distrib, ← add_left_inj (cost n p (i+(lengthFor n p-i)))]
    have hs := sum_range_succ (fun j => cost n p (i+j)) (lengthFor n p-i)
    rw [sum_range_succ'] at hs
    simp only [Nat.add_zero, ← Nat.add_assoc, Nat.add_sub_of_le h, he _ le_rfl] at hs ⊢
    linarith
  rw [he i (by omega)]
  exact sum_nonneg fun _ _ => quota_nonneg ..

theorem displacement_mono (n : ℕ) : Monotone (fun i => displacement n (2*i)) := by
  intro i j hij
  simp only [displacement]
  gcongr

theorem cost_order (p : ℕ) {x y : ℝ} (h : M x < M y) :
    ∀ᶠ n in atTop, cost n p (startIndex x n) < cost n p (startIndex y n) := by
  filter_upwards [eventually_gt_atTop 0, (cost_limit (start_limit x) p).eventually_lt
    (cost_limit (start_limit y) p) h] with n hn he
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)^(3/4:ℝ))).mp he

theorem quota_limit {x : ℝ} (hx : ∀ t, t ≠ x → M t < M x) (p : ℕ) :
    Tendsto (fun n => (∑ i ∈ range (lengthFor n p), quota n p i)/(n:ℝ)^(3/4:ℝ))
      atTop (𝓝 (M x)) := by
  choose a _ ha using fun n => quota_total n p
  have hm (n i : ℕ) : cost n p i ≤ cost n p (a n) := (cost_le_total n p i).trans_eq (ha n)
  have ht : Tendsto (fun n => displacement n (2*a n)) atTop (𝓝 x) := by
    apply tendsto_order.mpr
    constructor
    · intro t ht
      obtain ⟨u,hu,hu'⟩ := exists_between ht
      filter_upwards [(start_limit u).eventually (lt_mem_nhds hu),
        (start_limit u).eventually_lt (start_limit x) hu',
        cost_order p (hx u hu'.ne)] with n hn hs hc
      refine hn.trans_le (displacement_mono n ?_)
      by_contra! he
      exact hc.not_ge ((hm n _).trans (cost_before
        (le_of_not_gt (fun h => hs.not_ge (displacement_mono n h.le))) hc he.le))
    · intro t ht
      obtain ⟨u,hu,hu'⟩ := exists_between ht
      filter_upwards [(start_limit u).eventually (gt_mem_nhds hu'),
        (start_limit x).eventually_lt (start_limit u) hu,
        cost_order p (hx u hu.ne')] with n hn hs hc
      refine lt_of_le_of_lt (displacement_mono n ?_) hn
      by_contra! he
      exact hc.not_ge (cost_before he.le (hc.trans_le (hm n _))
        (le_of_not_gt (fun h => hs.not_ge (displacement_mono n h.le))))
  simp_rw [ha]
  exact cost_limit ht p

end
end ReluCube
