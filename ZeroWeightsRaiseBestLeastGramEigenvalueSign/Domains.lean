/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Activation
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Gram
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Empirical
public import Mathlib.Tactic.FieldSimp

/-!
# The optimization domains and empirical bound

A test on two antipodal pairs gives a uniform finite upper bound, even
though the affine part of each activation is unrestricted. Null changes of
the weights preserve the Gram matrix.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

variable {n : ℕ} {A : Set ℝ}

private theorem pair_error {g : ℝ → ℝ} (hg : IsAct g) (t : ℝ) :
    |g t + g (-t) - 2 * g 0| ≤ 2 * |t| := by
  obtain ⟨c, hc⟩ := hg.affine_error
  have h := hc (-t)
  rw [abs_neg] at h
  rw [show g t + g (-t) - 2 * g 0 = (g t - g 0 - t * c) + (g (-t) - g 0 - -t * c) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hc t) h).trans (by linarith))

private theorem pair_bound (ν : Layer n A) (hA : A ⊆ ({-1, 0, 1} : Set ℝ))
    (x : Fin n → Bool) (ω : ν.Ω) :
    |ν.feat x ω + ν.feat (fun i => !x i) ω - 2 * ν.g ω 0| ≤ 2 * n := by
  have hneg (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]
  simp only [Layer.feat, hneg, mul_neg, Finset.sum_neg_distrib]
  refine (pair_error (ν.g_act ω) _).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hw := hA (ν.w_mem ω i)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with h|h|h <;> cases hx : x i <;> norm_num [sgn, h]
    _ = _ := by simp

/-- A direction annihilating affine features suffices for boundedness. -/
theorem lamMin_bounded (hn : 3 ≤ n) (hA : A ⊆ ({-1, 0, 1} : Set ℝ))
    (ν : Layer n A) : ν.lamMin ≤ (2 * (n : ℝ)) ^ 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let x : Fin n → Bool := fun _ => true
  let y : Fin n → Bool := fun i => decide (i = a)
  let z : Fin n → Bool := fun i => !x i
  let u : Fin n → Bool := fun i => !y i
  have hxy : x ≠ y := fun h => by simpa [x,y,b,a] using congrFun h b
  have hxz : x ≠ z := fun h => by simpa [x,z] using congrFun h a
  have hxu : x ≠ u := fun h => by simpa [x,u,y] using congrFun h a
  have hyz : y ≠ z := fun h => by simpa [y,z,x] using congrFun h a
  have hyu : y ≠ u := fun h => by simpa [y,u] using congrFun h a
  have hzu : z ≠ u := fun h => by simpa [z,u,x,y,b,a] using congrFun h b
  let v : (Fin n → Bool) → ℝ :=
    Pi.single x (1/2) + Pi.single z (1/2) - (Pi.single y (1/2) + Pi.single u (1/2))
  have hv : v ⬝ᵥ v = 1 := by
    norm_num [v, sub_dotProduct, add_dotProduct, single_dotProduct, Pi.single_apply,
      hxy, hxz, hxu, hyz, hyu, hzu, Ne.symm hxy, Ne.symm hxz, Ne.symm hxu, Ne.symm hyz,
      Ne.symm hyu, Ne.symm hzu]
  refine (ν.lamMin_le v hv).trans ?_
  have he : ∀ ω, ν.project v ω ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
    intro ω
    have h₁ := abs_le.mp (pair_bound ν hA x ω)
    have h₂ := abs_le.mp (pair_bound ν hA y ω)
    change -_ ≤ ν.feat x ω + ν.feat z ω - _ ∧ _ at h₁
    change -_ ≤ ν.feat y ω + ν.feat u ω - _ ∧ _ at h₂
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simp only [Layer.project, v, sub_dotProduct, add_dotProduct, single_dotProduct]
    rw [abs_le]
    constructor <;> linarith
  simpa using integral_mono (ν.project_integrable v)
    (integrable_const ((2 * (n : ℝ)) ^ 2)) he

theorem U_isLUB (hn : 3 ≤ n) (h1 : (1 : ℝ) ∈ A) (hA : A ⊆ ({-1, 0, 1} : Set ℝ)) :
    IsLUB (Set.range (fun ν : Layer n A => ν.lamMin)) (U n A) := by
  let : Nonempty (Layer n A) :=
    ⟨empirical (fun (_ : Fin 1) _ => 1) (fun _ t => max 0 (t - 0))
      (fun _ _ => h1) (fun _ => activation_rules.1 0)⟩
  apply isLUB_ciSup
  refine ⟨(2 * (n : ℝ)) ^ 2, ?_⟩
  rintro _ ⟨ν, rfl⟩
  exact lamMin_bounded hn hA ν

theorem sign_subset : ({-1, 1} : Set ℝ) ⊆ {-1, 0, 1} := by
  intro x hx
  simp at hx ⊢
  tauto

/-- Repair the exceptional weights one coordinate at a time. -/
theorem sign_repair (ν : Layer n {-1, 0, 1})
    (h : ∀ᵐ ω ∂ν.P, ∀ i, ν.w ω i ∈ ({-1, 1} : Set ℝ)) :
    ∃ μ : Layer n {-1, 1}, μ.gram = ν.gram := by
  let w : ν.Ω → Fin n → ℝ := fun ω i => if ν.w ω i = -1 then -1 else 1
  have he : w =ᵐ[ν.P] ν.w := by
    filter_upwards [h] with ω hw
    funext i
    have hi := hw i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with hi | hi <;> norm_num [w, hi]
  have hw : Measurable w := by
    apply Measurable.of_eval
    intro i
    exact Measurable.ite (measurableSet_eq_fun (ν.w_meas.eval (a := i)) measurable_const)
      measurable_const measurable_const
  let μ : Layer n {-1, 1} := {
    Ω := ν.Ω
    mΩ := ν.mΩ
    P := ν.P
    prob := ν.prob
    w := w
    g := ν.g
    w_meas := hw
    w_mem := by intro ω i; dsimp [w]; split <;> simp
    g_meas := ν.g_meas
    g_act := ν.g_act
    sq_int := by
      intro x
      apply (ν.sq_int x).ae_eq
      filter_upwards [he] with ω hω
      simp only [hω] }
  refine ⟨μ, ?_⟩
  ext x y
  simp only [μ, Layer.gram, Layer.feat]
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  simp only [hω]

/-- For either alphabet in the stated dimension range the real supremum
is a least upper bound. The sign optimum also covers almost sure support. -/
theorem optima_spec (n : ℕ) (_hn : 3 ≤ n) :
    IsLUB (Set.range (fun ν : Layer n {-1, 0, 1} => ν.lamMin)) (U n {-1, 0, 1}) ∧
    IsLUB (Set.range (fun ν : Layer n {-1, 1} => ν.lamMin)) (U n {-1, 1}) ∧
    IsLUB {r | ∃ ν : Layer n {-1, 0, 1},
      (∀ᵐ ω ∂ν.P, ∀ i, ν.w ω i ∈ ({-1, 1} : Set ℝ)) ∧ ν.lamMin = r} (U n {-1, 1}) := by
  have hs := U_isLUB _hn (by simp) sign_subset
  refine ⟨U_isLUB _hn (by simp) (Set.Subset.refl _), hs, ?_⟩
  suffices {r | ∃ ν : Layer n {-1, 0, 1},
      (∀ᵐ ω ∂ν.P, ∀ i, ν.w ω i ∈ ({-1, 1} : Set ℝ)) ∧ ν.lamMin = r} =
      Set.range (fun ν : Layer n {-1, 1} => ν.lamMin) by rwa [this]
  ext r
  constructor
  · rintro ⟨ν,h,rfl⟩
    obtain ⟨μ,hμ⟩ := sign_repair ν h
    exact ⟨μ, congrArg leastRayleigh hμ⟩
  · rintro ⟨μ,rfl⟩
    let ν : Layer n {-1, 0, 1} := {
      Ω := μ.Ω, mΩ := μ.mΩ, P := μ.P, prob := μ.prob, w := μ.w, g := μ.g
      w_meas := μ.w_meas, w_mem := fun ω i => sign_subset (μ.w_mem ω i)
      g_meas := μ.g_meas, g_act := μ.g_act, sq_int := μ.sq_int }
    exact ⟨ν, Eventually.of_forall μ.w_mem, rfl⟩

/-- For n ≥ 3 and either weight alphabet A, the least eigenvalue of the
unnormalized sum of feature outer products of W admissible neurons with
weights in A is at most W times the per-neuron supremum U n A. -/
theorem finite_layer_bound (n W : ℕ) (_hn : 3 ≤ n) (A : Set ℝ)
    (_hA : A = {-1, 0, 1} ∨ A = {-1, 1}) (w : Fin W → Fin n → ℝ) (g : Fin W → ℝ → ℝ)
    (_hw : ∀ j i, w j i ∈ A) (_hg : ∀ j, IsAct (g j)) :
    leastRayleigh (n := n) (fun x y => ∑ j,
      g j (∑ i, w j i * sgn (x i)) * g j (∑ i, w j i * sgn (y i))) ≤ (W : ℝ) * U n A := by
  by_cases hW : W = 0
  · subst W
    let : Nonempty {v : (Fin n → Bool) → ℝ // v ⬝ᵥ v = 1} :=
      ⟨⟨Pi.single (fun _ => true) 1, by simp⟩⟩
    simp [leastRayleigh, mulVec, dotProduct]
  have : NeZero W := ⟨hW⟩
  let ν := empirical w g _hw _hg
  have hν : ν.lamMin ≤ U n A := by
    have h := optima_spec n _hn
    rcases _hA with rfl|rfl
    · exact h.1.1 (Set.mem_range_self ν)
    · exact h.2.1.1 (Set.mem_range_self ν)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg W))
  rw [Layer.lamMin, ← leastRayleigh_smul _ (Nat.cast_nonneg W)]
  apply le_of_eq
  congr 1
  ext x y
  simp only [ν, Matrix.smul_apply, empirical_gram, Fintype.card_fin, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end ReluCube
