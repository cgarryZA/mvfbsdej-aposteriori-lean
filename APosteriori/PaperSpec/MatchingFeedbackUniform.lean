/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.MatchingFeedbackRate

/-!
# First-order path regularity under matching linear noise feedback, uniformly in the data

This statement is not in the manuscript at `4fe69c21`. It is the bound of `matching_feedback_rate`
with the constant chosen before the probability space, the driver, the mark space, the coefficients,
the initial value and the solution.

## Main definitions

* `APosteriori.PaperSpec.matching_feedback_rate_uniform` — `Reg(τ) ≤ K τ`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law

universe u v w

/-- Given the dimensions `n, m, d ≥ 1`, the horizon `T > 0`, the constants `L, α, β₁, β₂, κ_F`, a
matrix `G` of full rank and bounds `K₀, Kξ`, there is `K < ∞` such that for every driver, all
coefficients `b = b₁(t, x, y) + b₂(t, μ)`, `f = f₁(t, x, y) + f₂(t, μ)`, `g = g₁(x) + g₂(ρ)`,
`σ = σ₀ − κ_F Gᵀ z`, `h(e) = H₀(e) − κ_F Gᵀ u(e)` under joint Borel measurability and Assumptions
2.2–2.5 with these constants, `∫₀ᵀ (|b|² + |σ|² + ‖h‖² + |f|²)(t, 0, δ₀) dt ≤ K₀` and
`|g(0, δ₀)|² ≤ K₀`, every initial value with `𝔼|ξ₀|² ≤ Kξ` and every solution in `𝒮`,
`Reg(τ) ≤ K τ`, `τ = T / N`, on every uniform grid. The mark measure is σ-finite, infinite activity
included, and `K` does not depend on it. -/
def matching_feedback_rate_uniform : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ κF : ℝ) (G : Matrix (Fin m) (Fin n) ℝ), G.rank = min m n → ∀ K₀ Kξ : ℝ,
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
      [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (b₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (b₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin n))
      (f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (f₂ : ℝ → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin m))
      (g₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (g₂ : P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    let C := matchingLawCoeffs ν G κF b₁ b₂ f₁ f₂ g₁ g₂ σ₀ H₀
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    ∫⁻ t in Set.Icc (0 : ℝ) T, (‖C.b t 0 (P2.dirac 0)‖ₑ ^ 2 + ‖C.σ t 0 (P2.dirac 0)‖ₑ ^ 2
      + ‖C.h t 0 (P2.dirac 0)‖ₑ ^ 2 + ‖C.f t 0 (P2.dirac 0)‖ₑ ^ 2) ≤ ENNReal.ofReal K₀ →
    ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∀ N : ℕ, 0 < N →
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ ENNReal.ofReal (K * (T / N))

end APosteriori.PaperSpec
