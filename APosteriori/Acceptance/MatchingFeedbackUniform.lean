/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.FiniteActivityUniform
import APosteriori.Acceptance.MatchingFeedbackRate
import APosteriori.PaperSpec.MatchingFeedbackUniform
import APosteriori.Uniform.MatchingRegularity

/-!
# First-order path regularity under matching noise feedback, uniformly in the data: proofs

## Main statements

* `APosteriori.Acceptance.matching_feedback_rate_uniform` — `Reg(τ) ≤ K τ`.
* `APosteriori.Acceptance.matching_feedback_rate_uniform_hypotheses` — bounds of the origin values
  of coefficients under Assumption 2.2, for the example with infinite activity among them.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law
  MVFBSDEJ.WellPosedness.Existence

universe u v w

/-- `Reg(τ) ≤ K τ` for matching noise feedback with `K` depending on the data only. -/
theorem matching_feedback_rate_uniform :
    APosteriori.PaperSpec.matching_feedback_rate_uniform.{u, v, w} := by
  intro n m d hn hm hd T hT L α β₁ β₂ κF G hG K₀ Kξ
  obtain ⟨K, hK, H⟩ :=
    exists_reg_matching_le_uniform.{u, v, w} hn hm hd hT L α β₁ β₂ κF hG K₀ Kξ
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀ ξ₀ C hJ h22 h23 h25 h0 hg0 hξ
    X Y Z U hsol N hN
  obtain ⟨γ, h⟩ := hsol
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
  refine H hJ h22.origin h23 h25 h0 ?_ (lintegral_esq_le_of_integral_le h22.initial_memLp hξ) h N
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hg0

/-- **The bounds of the data exist for every system.** Under Assumption 2.2 the squared origin
values have an integral over `[0, T]` that is finite, so a bound `K₀` as in
`matching_feedback_rate_uniform` exists; the remaining hypotheses hold in the example of
`matching_feedback_example`, whose mark measure is infinite. -/
theorem matching_feedback_rate_uniform_hypotheses :
    APosteriori.PaperSpec.matching_feedback_example.{u, w} ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] (ν : Measure E)
      [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (P : Measure Ω)
      (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (T : ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)), Assumption22 ℱ P T C ξ₀ →
      ∃ K₀ : ℝ, ∫⁻ t in Set.Icc (0 : ℝ) T, (‖C.b t 0 (P2.dirac 0)‖ₑ ^ 2
          + ‖C.σ t 0 (P2.dirac 0)‖ₑ ^ 2 + ‖C.h t 0 (P2.dirac 0)‖ₑ ^ 2
          + ‖C.f t 0 (P2.dirac 0)‖ₑ ^ 2) ≤ ENNReal.ofReal K₀
        ∧ ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀ := by
  refine ⟨matching_feedback_example, ?_⟩
  intro Ω _ E _ ν _ _ n m d P ℱ T C ξ₀ h
  have h1 := (lintegral_originSq_lt_top (originValues_iff_coeffOrigin.mp h.origin)).ne
  refine ⟨max (∫⁻ t in Set.Icc (0 : ℝ) T, originSq C t).toReal (‖C.g 0 (P2.dirac 0)‖ ^ 2), ?_,
    le_max_right _ _⟩
  exact (ENNReal.ofReal_toReal h1).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end APosteriori.Acceptance
