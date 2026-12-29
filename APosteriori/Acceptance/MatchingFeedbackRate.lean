/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.Sec6
import APosteriori.Matching.Regularity
import APosteriori.PaperSpec.MatchingFeedbackRate

/-!
# First-order path regularity for nonlinear drifts and matching linear feedback: proofs

## Main statements

* `APosteriori.Acceptance.matching_feedback_rate` — `Reg(τ) ≤ K τ`.
* `APosteriori.Acceptance.matching_feedback_cont_rate` — the two-sided estimate at the rate `τ`.
* `APosteriori.Acceptance.matching_feedback_example` — the example and its assumptions.
* `APosteriori.Acceptance.matching_feedback_rate_hypotheses` — the example has a solution, and its
  coefficients do not depend on time.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law

universe u v w

/-- For coefficients with additive law terms and matching linear noise feedback, every solution
satisfies `Reg(τ) ≤ K τ` with a constant independent of the grid. -/
theorem matching_feedback_rate :
    APosteriori.PaperSpec.matching_feedback_rate.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm hd T hT L α β₁ β₂ κF G b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀
    ξ₀ C hJ _ h23 hG h25 X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  obtain ⟨K, hK, hb⟩ := exists_reg_matching_le hn hm hd hT hJ h23 hG h25 h
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun N _ => ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
  exact hb N

/-- For these coefficients, `(c Eπ − K τ)₊ ≤ Dc ≤ K (Eπ + τ)` on fine grids when
`ω(τ) = O(τ^{1/2})`, in particular when the coefficients do not depend on time. -/
theorem matching_feedback_cont_rate :
    APosteriori.PaperSpec.matching_feedback_cont_rate.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm hd T hT L α β₁ β₂ κF G b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀
    ξ₀ C hJ h22 h23 hG h25 hω X Y Z U hsol
  have hω' : ∃ Kω : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      timeModulus T C τ ≤ ENNReal.ofReal (Kω * τ ^ (1 / 2 : ℝ)) := by
    rcases hω with h | h
    · exact h
    · refine ⟨0, Eventually.of_forall fun τ => ?_⟩
      have hti : TimeIndependent T C := fun t ht s hs θ μ => by
        obtain ⟨e1, e2, e3, e4⟩ := h t ht s hs
        simp only [C, matchingLawCoeffs, e1, e2, e3, e4, and_self]
      rw [timeModulus_eq_zero_of_timeIndependent hti τ]
      exact zero_le
  obtain ⟨Kω, hKω⟩ := hω'
  have hKω' : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      timeModulus T C τ ≤ ENNReal.ofReal (|Kω| * τ ^ (1 / 2 : ℝ)) := by
    filter_upwards [hKω, self_mem_nhdsWithin] with τ h1 h2
    exact h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (le_of_lt h2) _)))
  obtain ⟨δ, hδ, hδω⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hKω'
  have hreg : CoeffTimeRegular T C := by
    have h0 : Tendsto (fun τ : ℝ => ENNReal.ofReal (|Kω| * τ ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun τ : ℝ => ENNReal.ofReal (|Kω| * τ ^ (1 / 2 : ℝ)) :=
        ENNReal.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) hKω'
  obtain ⟨KR, hKR, hR⟩ := matching_feedback_rate.{u, v, w} 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm hd T hT L
    α β₁ β₂ κF G b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀ ξ₀ hJ h22 h23 hG h25 X Y Z U hsol
  obtain ⟨τ₀, c, K, Kr, H⟩ := rem_cont_rate.{u, v, w}
  obtain ⟨⟨ht0, hc0, -, -, -⟩, h2⟩ := H 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22
    h23 hG h25 hreg X Y Z U hsol
  obtain ⟨h3, h4, h5⟩ := h2 |Kω| KR δ (abs_nonneg _) hKR hδ (fun τ h1 h2 => hδω ⟨h1, h2⟩)
    (fun N hN _ => hR N hN)
  exact ⟨_, _, _, lt_min ht0 hδ, hc0, h3, h4, h5⟩

/-- The example with `H₀(e) = e` over the infinite measure `e⁻² de` satisfies the assumptions with
`α = 0` and `β₁ = β₂ = ½`. -/
theorem matching_feedback_example :
    APosteriori.PaperSpec.matching_feedback_example.{u, w} := by
  refine ⟨nuInf_univ one_pos, memLp_idMark.coeFn_toLp, norm_idMark, ?_⟩
  intro Ω 𝒢₀ mΩ P _ D h𝒢₀ T σ₀ ξ₀ hξm hξ
  obtain ⟨h1, h2, h3, h4⟩ := matchingExample_assumptions (T := T) (σ₀ := σ₀) norm_idMark.le hξm hξ
  refine ⟨h1, h2, h3, by rw [Matrix.rank_one, Fintype.card_fin, min_self], ?_⟩
  rwa [one_div]

/-- **The hypotheses are satisfiable.** Over some probability space the example at `T = 1`,
`σ₀ = 1`, `X₀ = 0` satisfies the assumptions and has a solution in `𝒮`; its mark measure is
infinite, its coefficients do not depend on time, and its terminal map is not affine. -/
theorem matching_feedback_rate_hypotheses :
    nuInf 1 Set.univ = ⊤ ∧ (¬ ∃ a b : ℝ, ∀ x : ℝ, max x 0 = a * x + b)
      ∧ TimeIndependent 1
          (matchingExampleCoeffs (nuInf 1) (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) 1)
            idMark)
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (nuInf 1))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        let C := matchingExampleCoeffs (nuInf 1) (EuclideanSpace.single (0, 0) 1) idMark
        JointBorel 1 C ∧ Assumption22 (enlJoint ⊥ D bot_le) P 1 C (fun _ => 0)
          ∧ Assumption23 (enlJoint ⊥ D bot_le) P 1 2 C
          ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
          ∧ Assumption25 (enlJoint ⊥ D bot_le) P 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 2) (1 / 2)
              C
          ∧ PaperSpec.ContinuousSolution D bot_le hind₀ 1 C (fun _ => 0) X Y Z U := by
  refine ⟨nuInf_univ one_pos, ?_, fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · rintro ⟨a, b, h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h (-1)
    norm_num at h0 h1 h2
    linarith
  · obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyStochCalc.Driver.LevyDriver.exists 1 ℝ (nuInf 1)
    have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
    obtain ⟨h1, h2, h3, h4, h5⟩ := matching_feedback_example.{0, 0}.2.2.2 ⊥ P D bot_le 1
      (EuclideanSpace.single (0, 0) 1) (fun _ => 0) stronglyMeasurable_const (memLp_const 0)
    obtain ⟨⟨X, Y, Z, U, hsol⟩, -⟩ := sec6_continuous_wellposed.{0, 0, 0} ⊥ (nuInf 1) 1 1 1 P D
      bot_le hind₀ one_pos one_pos 1 one_pos one_pos 2 0 (1 / 2) (1 / 2) 1 _ _ h1 h2 h3 h4 h5
    exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, X, Y, Z, U, h1, h2, h3, h4, h5, hsol⟩

end APosteriori.Acceptance
