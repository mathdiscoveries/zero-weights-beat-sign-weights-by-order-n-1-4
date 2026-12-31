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
# Zero weights and the least Gram eigenvalue on the sign cube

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


/-- The sharp ternary and sign limits, a numerical enclosure for the ternary
constant, and the limiting survival probabilities for every asymptotically
optimal sequence of ternary layers, starting at the unique maximizer. -/
theorem ternary_weights_sharp :
    ∃ t₀ : ℝ, (∀ t, t ≠ t₀ → M t < M t₀) ∧
      (0.2762 : ℝ) < 1 / (2 * M t₀) ∧ 1 / (2 * M t₀) < 0.2763 ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) * U n {-1, 0, 1}) atTop (𝓝 (1 / (2 * M t₀))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * U n {-1, 1}) atTop (𝓝 (2 / Real.pi)) ∧
      ∀ ν : (n : ℕ) → Layer n {-1, 0, 1},
        Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) * (ν n).lamMin) atTop (𝓝 (1 / (2 * M t₀))) →
        ∀ t, t₀ ≤ t →
          Tendsto (fun n : ℕ => (ν n).P.real
              {ω | t < ((ν n).nnz ω - (n : ℝ) / 2) / Real.sqrt (n : ℝ)})
            atTop (𝓝 (M t / M t₀)) := by
  sorry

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
  sorry

/-- A sequence of ternary ReLU layers attaining the sharp limit using
biases in {0,1}, and the asymptotic ratio of the two optima. -/
theorem two_bias_layers_and_ratio :
    ∃ t₀ : ℝ, (∀ t, t ≠ t₀ → M t < M t₀) ∧
      (∃ ν : (n : ℕ) → Layer n {-1, 0, 1},
        (∀ n, ∃ b : (ν n).Ω → ℝ, @Measurable _ _ (ν n).mΩ _ b ∧
          ∀ ω, b ω ∈ ({0, 1} : Set ℝ) ∧ ∀ s, (ν n).g ω s = max 0 (s - b ω)) ∧
        Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) * (ν n).lamMin)
          atTop (𝓝 (1 / (2 * M t₀)))) ∧
      Tendsto (fun n : ℕ => (U n {-1, 0, 1} / U n {-1, 1}) / (n : ℝ) ^ (1 / 4 : ℝ))
        atTop (𝓝 (Real.pi * (1 / (2 * M t₀)) / 2)) := by
  sorry

/-- A common probability law above the peak location for the centered and
scaled support sizes of asymptotically optimal ternary layers, and convergence
in probability of their nonzero fractions to one half. -/
theorem optimal_sparsity :
    ∃ t₀ : ℝ, (∀ t, t ≠ t₀ → M t < M t₀) ∧
      ∃ Q : ProbabilityMeasure ℝ, (Q : Measure ℝ) (Set.Ioi t₀) = 1 ∧
        (∀ t, t₀ ≤ t → (Q : Measure ℝ).real (Set.Ioi t) = M t / M t₀) ∧
        ∀ ν : (n : ℕ) → Layer n {-1, 0, 1},
          Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) * (ν n).lamMin)
            atTop (𝓝 (1 / (2 * M t₀))) →
          @TendstoInDistribution ℕ ℝ ℝ (fun n => (ν n).Ω) (fun n => (ν n).mΩ) _ _ _ _
            (fun n ω => ((ν n).nnz ω - (n : ℝ) / 2) / Real.sqrt (n : ℝ))
            atTop (id : ℝ → ℝ) (fun n => (ν n).P) (fun n => (ν n).prob) (Q : Measure ℝ) inferInstance ∧
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun n : ℕ => (ν n).P.real {ω | ε < |(ν n).nnz ω / (n : ℝ) - 1 / 2|})
              atTop (𝓝 0) := by
  sorry

/-- Exact optima in dimensions three through five, including attainment
for both alphabets and the strict separation in dimension five. -/
theorem small_dimensions :
    U 3 {-1, 0, 1} = 1 / 2 ∧ U 3 {-1, 1} = 1 / 2 ∧
    U 4 {-1, 0, 1} = 1 / 4 ∧ U 4 {-1, 1} = 1 / 4 ∧
    U 5 {-1, 0, 1} = 9 / 58 ∧ U 5 {-1, 1} = 1 / 8 ∧
    U 5 {-1, 1} < U 5 {-1, 0, 1} ∧
    ∀ n : ℕ, 3 ≤ n → n ≤ 5 →
      (∃ ν : Layer n {-1, 0, 1}, ν.lamMin = U n {-1, 0, 1}) ∧
      (∃ ν : Layer n {-1, 1}, ν.lamMin = U n {-1, 1}) := by
  sorry

/-- An optimal ternary ReLU law in dimension five. At any fixed bias,
all ternary vectors of the same support size have equal joint point mass. -/
theorem five_attained :
    ∃ ν : Layer 5 {-1, 0, 1}, ∃ b : ν.Ω → ℝ, @Measurable _ _ ν.mΩ _ b ∧
      (∀ ω s, ν.g ω s = max 0 (s - b ω)) ∧
      ν.P.real {ω | ν.nnz ω = 4 ∧ b ω = 2} = 20 / 29 ∧
      ν.P.real {ω | ν.nnz ω = 4 ∧ b ω = 0} = 5 / 29 ∧
      ν.P.real {ω | ν.nnz ω = 5 ∧ b ω = 1} = 4 / 29 ∧
      (∀ (a : ℝ) (u v : Fin 5 → ℝ),
        (∀ i, u i ∈ ({-1, 0, 1} : Set ℝ)) → (∀ i, v i ∈ ({-1, 0, 1} : Set ℝ)) →
        Set.ncard {i | u i ≠ 0} = Set.ncard {i | v i ≠ 0} →
        ν.P.real {ω | ν.w ω = u ∧ b ω = a} = ν.P.real {ω | ν.w ω = v ∧ b ω = a}) ∧
      ν.lamMin = U 5 {-1, 0, 1} ∧ ν.lamMin = 9 / 58 := by
  sorry

/-- For either alphabet in the stated dimension range the real supremum
is a least upper bound. The sign optimum also covers almost sure support. -/
theorem optima_spec (n : ℕ) (_hn : 3 ≤ n) :
    IsLUB (Set.range (fun ν : Layer n {-1, 0, 1} => ν.lamMin)) (U n {-1, 0, 1}) ∧
    IsLUB (Set.range (fun ν : Layer n {-1, 1} => ν.lamMin)) (U n {-1, 1}) ∧
    IsLUB {r | ∃ ν : Layer n {-1, 0, 1},
      (∀ᵐ ω ∂ν.P, ∀ i, ν.w ω i ∈ ({-1, 1} : Set ℝ)) ∧ ν.lamMin = r} (U n {-1, 1}) := by
  sorry

/-- For n ≥ 3 and either weight alphabet A, the least eigenvalue of the
unnormalized sum of feature outer products of W admissible neurons with
weights in A is at most W times the per-neuron supremum U n A. -/
theorem finite_layer_bound (n W : ℕ) (_hn : 3 ≤ n) (A : Set ℝ)
    (_hA : A = {-1, 0, 1} ∨ A = {-1, 1}) (w : Fin W → Fin n → ℝ) (g : Fin W → ℝ → ℝ)
    (_hw : ∀ j i, w j i ∈ A) (_hg : ∀ j, IsAct (g j)) :
    leastRayleigh (n := n) (fun x y => ∑ j,
      g j (∑ i, w j i * sgn (x i)) * g j (∑ i, w j i * sgn (y i))) ≤ (W : ℝ) * U n A := by
  sorry

/-- All translated ReLUs are admissible, and adding an arbitrary affine
function preserves admissibility. -/
theorem activation_rules :
    (∀ b : ℝ, IsAct (fun s => max 0 (s - b))) ∧
    ∀ g : ℝ → ℝ, IsAct g → ∀ a c : ℝ, IsAct (fun s => a + c * s + g s) := by
  sorry

end ReluCube
