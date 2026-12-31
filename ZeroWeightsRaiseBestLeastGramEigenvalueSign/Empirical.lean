/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Definitions
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic.Positivity

/-!
# Finite layers

Normalized counting measure realizes a nonempty finite list of neurons as
a probability law. Repetitions in the list are allowed.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

variable {n : ℕ} {A : Set ℝ} {ι : Type} [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]

theorem finite_memLp (μ : Measure ι) [IsFiniteMeasure μ] (f : ι → ℝ) : MemLp f 2 μ := by
  refine MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ i, ‖f i‖) ?_
  exact Eventually.of_forall fun i =>
    Finset.single_le_sum (f := fun j => ‖f j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

variable [hι : Nonempty ι]

include hι

omit [MeasurableSingletonClass ι] in
theorem uniform_prob : IsProbabilityMeasure ((Fintype.card ι : ENNReal)⁻¹ • (Measure.count : Measure ι)) := by
    constructor
    have hc := Fintype.card_pos (α := ι)
    simp [Measure.smul_apply, ENat.card_eq_coe_fintype_card,
      ENNReal.inv_mul_cancel (show (Fintype.card ι : ENNReal) ≠ 0 by positivity)
        (ENNReal.natCast_ne_top _)]

/-- The empirical law on an arbitrary finite nonempty index space. -/
noncomputable abbrev empirical (w : ι → Fin n → ℝ) (g : ι → ℝ → ℝ)
    (hw : ∀ j i, w j i ∈ A) (hg : ∀ j, IsAct (g j)) : Layer n A where
  Ω := ι
  mΩ := inferInstance
  P := (Fintype.card ι : ENNReal)⁻¹ • Measure.count
  prob := uniform_prob
  w := w
  g := g
  w_meas := measurable_of_finite _
  w_mem := hw
  g_meas := fun _ => measurable_of_finite _
  g_act := hg
  sq_int := fun _ => by
    have : IsProbabilityMeasure ((Fintype.card ι : ENNReal)⁻¹ • (Measure.count : Measure ι)) :=
      uniform_prob
    exact finite_memLp _ _

theorem empirical_gram (w : ι → Fin n → ℝ) (g : ι → ℝ → ℝ)
    (hw : ∀ j i, w j i ∈ A) (hg : ∀ j, IsAct (g j)) (x y : Fin n → Bool) :
    (empirical w g hw hg).gram x y = (Fintype.card ι : ℝ)⁻¹ *
      ∑ j, g j (∑ i, w j i * sgn (x i)) * g j (∑ i, w j i * sgn (y i)) := by
  change (∫ j : ι, g j (∑ i, w j i * sgn (x i)) * g j (∑ i, w j i * sgn (y i))
    ∂(Fintype.card ι : ENNReal)⁻¹ • Measure.count) = _
  rw [integral_smul_measure]
  simp

end ReluCube
