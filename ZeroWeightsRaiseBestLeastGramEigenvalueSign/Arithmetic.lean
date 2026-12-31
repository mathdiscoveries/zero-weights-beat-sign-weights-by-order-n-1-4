/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.NormNum

/-!
# Integer evaluation of the polynomial moments

One positive denominator is shared by the two sums and the current
moments. Each step processes two consecutive moment orders.
-/

@[expose] public section

namespace ReluCube



namespace Sample

/-- Integer numerators for two moments, a boundary term, and two accumulated sums. -/
structure State where
  den : ℤ
  evenTerm : ℤ
  oddTerm : ℤ
  boundary : ℤ
  evenSum : ℤ
  oddSum : ℤ

/-- Clear the two odd factors from integration by parts, the denominator
of the sample point twice, and the next factorial factor. -/
def advance (n : ℕ) (s : State) : State :=
  let p : ℤ := 2 * n + 2
  let d := 2*p + 1
  let e := d + 2
  let m := d * e * 250000^2 * (n+1 : ℤ)
  let u := s.boundary * 904381 + 2 * p * (-95619) * s.oddTerm
  let z := s.boundary * 904381 * d
  ⟨s.den*m, -2*u*e*250000, -2*(z*904381 + 2*(p+1)*(-95619)*u),
    -2*z*904381*e, (s.evenSum+s.evenTerm)*m, (s.oddSum+s.oddTerm)*m⟩

/-- State immediately before adding the term of order n. -/
def accum : ℕ → State
  | 0 => ⟨750000, 3000000, 2852572, 10852572, 0, 0⟩
  | n+1 => advance n (accum n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem integer_bounds :
    let s := accum 96
    0 < s.den ∧
    18099174 * s.den < 10000000 * s.evenSum ∧
    10000000 * s.evenSum < 18099175 * s.den ∧
    -52 * s.den < 100000000 * s.oddSum ∧
    100000000 * s.oddSum < -51 * s.den := by
  decide +kernel

end Sample
end ReluCube
