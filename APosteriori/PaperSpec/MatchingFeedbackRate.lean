/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.Example
import APosteriori.PaperSpec.Sec6
import APosteriori.PaperSpec.Setting
import APosteriori.Reg

/-!
# First-order path regularity for nonlinear drifts and matching linear feedback

These statements are not in the manuscript at `4fe69c21`. They are the bound `Reg(τ) ≤ C τ` for
`b = b₁(t, x, y) + b₂(t, μ)`, `f = f₁(t, x, y) + f₂(t, μ)`, `g = g₁(x) + g₂(ρ)`,
`σ = σ₀ − κ_F Gᵀ z` and `h(e) = H₀(e) − κ_F Gᵀ u(e)`, the two-sided estimate that follows from it,
and an example with infinite jump activity.

## Main definitions

* `APosteriori.PaperSpec.matching_feedback_rate` — `Reg(τ)` is at most `C τ`.
* `APosteriori.PaperSpec.matching_feedback_cont_rate` — the two-sided estimate at the rate `τ`.
* `APosteriori.PaperSpec.matching_feedback_example` — the example and its assumptions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Let the coefficients have the form `b = b₁(t, x, y) + b₂(t, μ)`, `f = f₁(t, x, y) + f₂(t, μ)`,
`g = g₁(x) + g₂(ρ)`, `σ = σ₀ − κ_F Gᵀ z`, `h(e) = H₀(e) − κ_F Gᵀ u(e)`, with `κ_F ∈ ℝ`,
`σ₀ ∈ ℝ^{n×d}` and `H₀ ∈ L²(ν; ℝⁿ)` constant in time and `μ` the law of the full tuple. Under joint
Borel measurability and Assumptions 2.2, 2.3, 2.4 and 2.5, for every solution in `𝒮` there is a
constant `K < ∞`, independent of the grid, with `Reg(τ) ≤ K τ`, `τ = T / N`, on every uniform grid.
The mark measure is σ-finite, infinite activity included. -/
def matching_feedback_rate : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ κF : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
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
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 0 < N →
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ ENNReal.ofReal (K * (T / N))

/-- Under the assumptions of `matching_feedback_rate`, suppose that `ω(τ) = O(τ^{1/2})` as
`τ ↓ 0`, or that `b₁, b₂, f₁, f₂` do not depend on time on `[0, T]`. Then there are `τ₀ > 0` and
`0 < c ≤ K < ∞` such that `(c Eπ − K τ)₊ ≤ Dc ≤ K (Eπ + τ)` on every uniform grid with
`τ = T / N < τ₀` and for every candidate on it. -/
def matching_feedback_cont_rate : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ κF : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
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
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    ((∃ Kω : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), timeModulus T C τ ≤ ENNReal.ofReal (Kω * τ ^ (1 / 2 : ℝ)))
      ∨ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
          b₁ t = b₁ s ∧ b₂ t = b₂ s ∧ f₁ t = f₁ s ∧ f₂ t = f₂ s) →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∃ (τ₀ : ℝ) (c K : ℝ≥0∞), 0 < τ₀ ∧ 0 < c ∧ c ≤ K ∧ K < ⊤ ∧
      ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N < τ₀ →
      ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      c * ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a) - K * ENNReal.ofReal (T / N)
        ≤ contErr T X Y Z U Θ
      ∧ contErr T X Y Z U Θ
        ≤ K * (ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a) + ENNReal.ofReal (T / N))

/-- The example with `n = m = d = 1`, `G = 1`, `ν(de) = e⁻² de` on `(0, 1]`, `H₀(e) = e`,
`b = −y + 𝔼⟨U, H₀⟩`, `σ = σ₀ − z`, `h = H₀ − u`, `f = x + ½ sin x` and `g = max(x, 0)`: the mark
measure is infinite, `‖H₀‖ = 1`, and for every driver, horizon and square-integrable `ℱ₀`-measurable
initial datum the coefficients satisfy joint Borel measurability and Assumptions 2.2, 2.3, 2.4 and
2.5, the last with `α = 0` and `β₁ = β₂ = ½`. -/
def matching_feedback_example : Prop :=
  nuInf 1 Set.univ = ⊤ ∧ (idMark =ᵐ[nuInf 1] fun e => WithLp.toLp 2 fun _ => e) ∧ ‖idMark‖ = 1 ∧
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, 0, w} P 1 (nuInf 1)) (h𝒢₀ : 𝒢₀ ≤ mΩ) (T : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → MemLp ξ₀ 2 P →
    JointBorel T (matchingExampleCoeffs (nuInf 1) σ₀ idMark)
      ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T (matchingExampleCoeffs (nuInf 1) σ₀ idMark) ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T 2 (matchingExampleCoeffs (nuInf 1) σ₀ idMark)
      ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 2) (1 / 2)
          (matchingExampleCoeffs (nuInf 1) σ₀ idMark)

end APosteriori.PaperSpec
