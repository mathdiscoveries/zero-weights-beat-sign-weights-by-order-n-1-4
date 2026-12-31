/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.TailTest
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Distribution
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Evaluation
public import ZeroWeightsRaiseBestLeastGramEigenvalueSign.Sharp

/-!
# The support law and the two sharp limits

The two parity charges converge at a translated displacement. As the
translation approaches the threshold from below, the penalty test and
the original test give matching bounds on the strict survival function.
-/

@[expose] public section

namespace ReluCube

open MeasureTheory Filter Topology Matrix


open Real Finset

theorem near_tail_upper {x t : ℝ} (ht : x < t) (ν : (n : ℕ) → Layer n {-1,0,1})
    (hν : Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)*(ν n).lamMin) atTop (𝓝 (1/(2*M x))))
    {b : ℝ} (hb : M t / M x < b) :
    ∀ᶠ n : ℕ in atTop, (ν n).P.real {ω | t < ((ν n).nnz ω - (n:ℝ)/2)/√(n:ℝ)} < b := by
  have hx := M_pos x
  have hcont : Continuous (fun u => (t-u)+2*M u-(1-(t-u))*b*(2*M x)) := by
    have := M_differentiable.continuous
    fun_prop
  have hlt : t-t+2*M t-(1-(t-t))*b*(2*M x) < 0 := by
    linarith [(div_lt_iff₀ hx).mp hb]
  have h0 : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  have h1 : ∀ᶠ u in 𝓝[<] t, x < u := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht)
  have h2 : ∀ᶠ u in 𝓝[<] t, t-1 < u :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by linarith))
  have h3 : ∀ᶠ u in 𝓝[<] t, (t-u)+2*M u-(1-(t-u))*b*(2*M x) < 0 :=
    (hcont.continuousWithinAt (s := Set.Iio t) (x := t)).tendsto.eventually (gt_mem_nhds hlt)
  obtain ⟨u,hu,hux,hut,hu1⟩ := (h3.and (h1.and (h0.and h2))).exists
  let ε := t-u
  have he : 0 < ε := sub_pos.mpr hut
  have he' : ε < 1 := by unfold ε; linarith
  have hs : 0 < u-x := sub_pos.mpr hux
  obtain ⟨C,hC,hpen⟩ := tail_penalty (x := x) hs (by linarith : x+(u-x)<t) he he'
  have hc : 0 < C := by linarith
  let c := 2*M x-ε/C
  have hcx : c < 2*M x := sub_lt_self _ (by positivity)
  have hg := grid_pair_limit x hs
  rw [show x+(u-x)=u by ring] at hg
  have hlim := (((cost_limit hg 0).add (cost_limit hg 1)).const_sub (C*c)).mul hν
  have hfinal : C-(1-ε)*b < (C*c - (M u+M u))*(1/(2*M x)) := by
    rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
    change ε+2*M u-(1-ε)*b*(2*M x) < 0 at hu
    unfold c
    rw [mul_sub, mul_div_cancel₀ _ hc.ne']
    linarith
  filter_upwards [eventually_gt_atTop 0, hpen, charge_lower x hcx,
    hlim.eventually (lt_mem_nhds hfinal),
    hν.eventually (lt_mem_nhds (show 0 < 1/(2*M x) by positivity))] with n hn hp hl h hp'
  have hv := hp (ν n) (nonneg_of_mul_nonneg_right hp'.le
    (by positivity : 0 < (n:ℝ)^(3/4:ℝ)))
  dsimp only at hv
  rw [add_div] at hv
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-ε by linarith)
  exact (sub_lt_sub_iff_left C).mp (h.trans_le ((mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left hl.le hc.le) le_rfl) hp'.le).trans hv))

theorem survival (x : ℝ) (ν : (n : ℕ) → Layer n {-1,0,1})
    (hν : Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)*(ν n).lamMin) atTop (𝓝 (1/(2*M x))))
    (t : ℝ) (ht : x ≤ t) :
    Tendsto (fun n : ℕ => (ν n).P.real {ω | t < ((ν n).nnz ω - (n:ℝ)/2)/√(n:ℝ)})
      atTop (𝓝 (M t / M x)) := by
  obtain rfl|ht := ht.eq_or_lt
  · rw [div_self (M_pos x).ne']
    exact near_tail_peak x ν hν
  exact tendsto_order.mpr ⟨fun _ => near_tail_lower x t ν hν, fun _ => near_tail_upper ht ν hν⟩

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
  obtain ⟨_,a,_,hm,_,_,_,_,hl,hu,_⟩ := critical_point
  exact ⟨a,hm,by linarith,by linarith,ternary_limit hm,sign_limit,survival a⟩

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
  obtain ⟨_,a,hd,hm,_⟩ := critical_point
  obtain ⟨Q,hQ,hl⟩ := profile_law ((hd a).mpr rfl)
  exact ⟨a,hm,Q,hQ,hl,fun ν hν => distribution_of_tails Q hl ν (survival a ν hν)⟩

end ReluCube
