/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Random features on the sign cube

A layer samples its weights and activation on one probability space. Only the
feature coordinates need finite second moments. The matrix uses counting
measure on cube vertices and probability measure on neurons.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix

/-- The two signs, with true representing the positive sign. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Local absolute continuity and a representative of the derivative with
total variation at most one on the whole real line. -/
def IsAct (g : ℝ → ℝ) : Prop :=
  (∀ a b, AbsolutelyContinuousOnInterval g a b) ∧
    ∃ h : ℝ → ℝ, eVariationOn h Set.univ ≤ 1 ∧ ∀ᵐ t, HasDerivAt g (h t) t

/-- A joint law of weights in the alphabet L and admissible activations,
with measurable weights and activation evaluations and square-integrable
feature values at all vertices. A law supported almost surely on L can be
represented using weights in L everywhere by changing them on a null set. -/
structure Layer (n : ℕ) (L : Set ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  w : Ω → Fin n → ℝ
  g : Ω → ℝ → ℝ
  w_meas : Measurable w
  w_mem : ∀ ω i, w ω i ∈ L
  g_meas : ∀ s, Measurable fun ω => g ω s
  g_act : ∀ ω, IsAct (g ω)
  sq_int : ∀ x : Fin n → Bool, MemLp (fun ω => g ω (∑ i, w ω i * sgn (x i))) 2 P

attribute [instance] Layer.mΩ Layer.prob

variable {n : ℕ} {L : Set ℝ}

/-- Output at vertex x of the neuron sampled at ω. -/
noncomputable def Layer.feat (ν : Layer n L) (x : Fin n → Bool) (ω : ν.Ω) : ℝ :=
  ν.g ω (∑ i, ν.w ω i * sgn (x i))

/-- The expected outer product per neuron, without centering or division by the cube size. -/
noncomputable def Layer.gram (ν : Layer n L) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  fun x y => ∫ ω, ν.feat x ω * ν.feat y ω ∂ν.P

/-- Infimum of the quadratic form on the Euclidean unit sphere.
For real symmetric matrices this is the least eigenvalue. -/
noncomputable def leastRayleigh (K : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) : ℝ :=
  ⨅ v : {v : (Fin n → Bool) → ℝ // v ⬝ᵥ v = 1}, v.1 ⬝ᵥ (K *ᵥ v.1)

/-- Least eigenvalue of the layer's symmetric Gram matrix. -/
noncomputable def Layer.lamMin (ν : Layer n L) : ℝ := leastRayleigh ν.gram

/-- Supremum of the least eigenvalue over layers with the given weight alphabet.
The two optimization problems use n ≥ 3 and the ternary or sign alphabet. -/
noncomputable def U (n : ℕ) (L : Set ℝ) : ℝ := ⨆ ν : Layer n L, ν.lamMin

/-- Number of nonzero weights of the sampled neuron, cast to the reals. -/
noncomputable def Layer.nnz (ν : Layer n L) (ω : ν.Ω) : ℝ :=
  (Set.ncard {i : Fin n | ν.w ω i ≠ 0} : ℝ)

/-- The integral whose peak determines the ternary constant and the limiting support law. -/
noncomputable def M (t : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * Real.exp (-2 * (t + s) ^ 2)

end ReluCube
