/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.Benchmark
import APosteriori.EnlGridDrivers
import APosteriori.MonteCarloScore

/-!
# §7.1.1 and §7.1.4 of the a-posteriori paper: amplitude independence and componentwise
effectivity

Section and equation numbers refer to the a-posteriori paper at `aef0a71f`. The residual shares
and the predictions are population identities of §7.1.4, in the setting of Section 6 (the linear
benchmark of §6.1.1, `benchCoeffs`, whose arguments `β₁`, `β₂` are the feedback constants `κ_F`,
`κ_B`, on the grid drivers `levyL2GridDriversEnl` of the enlarged filtration, with the estimator
`Eπ` of Definition 3.6 and the true error `Dπ` of (1.2) of `HVecCand`). The amplitude independence
of §7.1.1 concerns the Monte Carlo estimates `D̂π`, `Êπ` on shared sample paths under the
control-variate law convention (`PathCand`). `Eπ` is the sum of four terms: the initial residual
energy `E|X̂₀ − ξ₀|²`, the terminal residual energy `E|Ŷ_N − g(X̂_N, Law X̂_N)|²`, and the maxima
over the steps of the cumulative forward and backward residual energies `E|Cˣᵢ|²` and `E|Cʸᵢ|²`.

## Main definitions

* `APosteriori.PaperSpec.sec9_matched_shares` — the four residual terms of an integrand-only
  perturbation: `0`, `0`, `κ_F² A`, `A`.
* `APosteriori.PaperSpec.sec9_matched_residual_path` — for an integrand-only perturbation,
  `Cˣᵢ = −κ_F Cʸᵢ` almost surely at every step.
* `APosteriori.PaperSpec.sec9_matched_predictions` — the predicted effectivities at
  `κ_F = 0.3` and `κ_F = 2`.
* `APosteriori.PaperSpec.sec9_matched_scaling` — on shared paths, `D̂π` and `Êπ` of
  `Θπ + ε (Θ¹ − Θπ)` are `ε²` times those of `Θ¹`, and the effectivity does not depend on
  `ε ≠ 0`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.Law

universe u v w

/-- §7.1.4, the residual shares of an integrand-only perturbation ("the forward and backward
residual contributions have ratio `κ_F² : 1`"), with `β₁ = κ_F`. Under the hypotheses of
`rem_exact_effectivity_ratio_corr` (the scalar linear benchmark `m = n = d = 1`, `G = 1`, an exact
discrete solution `Θπ` on the uniform grid `τ = T / N` with initial datum `ξ₀`, and a candidate `Θ`
with the forward and backward states and the martingale of `Θπ` and any square-integrable
node-adapted integrands `(Ẑᵢ, Ûᵢ)`), the four terms of `Eπ` are: the initial residual energy
`E|X̂₀ − ξ₀|² = 0`, the terminal residual energy `E|Ŷ_N − g(X̂_N, Law X̂_N)|² = 0`, the maximum
of the cumulative forward residual energies `maxᵢ E|Cˣᵢ|² = β₁² A` and the maximum of the cumulative
backward residual energies `maxᵢ E|Cʸᵢ|² = A`, where
`A = ∑ᵢ τ E(|Ẑᵢ − Zᵢ|² + ‖Ûᵢ − Uᵢ‖²_{L²(ν)})`. -/
def sec9_matched_shares : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (ξ₀ : Fin 1 → Ω → ℝ)
    (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    Θπ.IsScheme →
    Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) → (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂P = 0
      ∧ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) c ω) ^ 2 ∂P
        = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω ^ 2
            ∂P)
        = β₁ ^ 2 * ∑ i, T / N * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω ^ 2
            ∂P)
        = ∑ i, T / N * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P

/-- §7.1.4, the pathwise residuals of an integrand-only perturbation ("For integrand-only errors,
`Cˣᵢ = −κ_F Cʸᵢ` on each path"), with `β₁ = κ_F`. Under the hypotheses of `sec9_matched_shares`
(the scalar linear benchmark with `G = 1`, an exact discrete solution `Θπ` and a candidate `Θ`
with the forward and backward states and the martingale of `Θπ` and any square-integrable
node-adapted integrands), the cumulative forward and backward residual paths of `Θ` satisfy
`Cˣᵢ = −β₁ Cʸᵢ` almost surely at every step `i < N`. -/
def sec9_matched_residual_path : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
    (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    Θπ.IsScheme →
    Θπ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) → (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k) →
    (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k) →
    ∀ (i : Fin N) (a : Fin 1),
      Θ.resX (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
        =ᵐ[P] fun ω => -β₁ * Θ.resY
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω

/-- §7.1.4, the predicted effectivities ("Section 6.1.1 predicts effectivities of `1/2`,
approximately `0.917`, and `1/5` at `κ_F = 1, 0.3, 2`"). The effectivity `1 / (1 + κ_F²)` of §6.1.1
is `1 / 1.09`, which is `0.917` to three decimals, at `κ_F = 0.3`, and `1 / 5 = 0.2` at
`κ_F = 2`. -/
def sec9_matched_predictions : Prop :=
  1 / (1 + (0.3 : ℝ) ^ 2) = 1 / 1.09 ∧ |1 / (1.09 : ℝ) - 0.917| < 0.0005
    ∧ 1 / (1 + (2 : ℝ) ^ 2) = 1 / 5 ∧ (1 / 5 : ℝ) = 0.2

/-- §7.1.1, the amplitude independence of the Monte Carlo estimates ("For a fixed perturbation
direction in the linear benchmark, both `Dπ` and `Eπ` scale as `ε²`, so the effectivity is
independent of amplitude"), read for the estimates `D̂π`, `Êπ` formed on shared sample paths
under the control-variate law convention of the perturbation protocol of §6.1.1. The statement is
for the linear benchmark of §6.1.1 at every coupling matrix, mark measure `ν` and jump floor `h₀`.
For a coupling `G ∈ ℝ^{m×n}`, take `P` sample paths of the uniform grid `τ = T / N` with realised
increments `I_{p,i}`, linear in the integrand, and let the values `Θ^π` of the exact tuple on the
paths solve the scheme with these increments, the initial data `ξ_{p,0}` and the coefficients read
at the exact means `m^π_i`, `m^π_N` (`PathCand.SolvesAt` at their Dirac laws). Let `Θ¹` be a
candidate on the same paths, `ε` a real number, and `Θᵉ = Θ^π + ε (Θ¹ − Θ^π)` on every path in every
channel: the forward and backward states, the integrands `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` and the
orthogonal martingale. With the path average in place of each expectation, `D̂π` the estimate of the
true error against `Θ^π` (`PathCand.trueError`) and `Êπ` the estimate of the estimator under the
control-variate law convention (`PathCand.cvEstimate`): `D̂π(Θᵉ) = ε² D̂π(Θ¹)`,
`Êπ(Θᵉ) = ε² Êπ(Θ¹)`, and for `ε ≠ 0`, `D̂π(Θᵉ) / Êπ(Θᵉ) = D̂π(Θ¹) / Êπ(Θ¹)`. -/
def sec9_matched_scaling : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (P N n m d : ℕ) [NeZero N] (T : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (incr : Fin P → Fin N → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) →ₗ[ℝ] ℝ)
    (ξ₀ : Fin P → Fin n → ℝ) (mπ : Fin N → TupleH ν n m d) (mπT : EuclideanSpace ℝ (Fin n))
    (Θπ Θ₁ Θε : PathCand ν P N n m d) (ε : ℝ),
    Θπ.SolvesAt (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T incr ξ₀
      (fun i => P2.dirac (mπ i)) (P2.dirac mπT) →
    (∀ p a k, Θε.X p a k = Θπ.X p a k + ε * (Θ₁.X p a k - Θπ.X p a k)) →
    (∀ p c k, Θε.Y p c k = Θπ.Y p c k + ε * (Θ₁.Y p c k - Θπ.Y p c k)) →
    (∀ p c i, Θε.Z p c i = Θπ.Z p c i + ε • (Θ₁.Z p c i - Θπ.Z p c i)) →
    (∀ p c k, Θε.M p c k = Θπ.M p c k + ε * (Θ₁.M p c k - Θπ.M p c k)) →
    Θε.trueError Θπ (T / N) = ε ^ 2 * Θ₁.trueError Θπ (T / N)
      ∧ Θε.cvEstimate (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T incr Θπ ξ₀ mπ mπT
        = ε ^ 2 * Θ₁.cvEstimate (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T incr Θπ ξ₀ mπ mπT
      ∧ (ε ≠ 0 → Θε.trueError Θπ (T / N)
          / Θε.cvEstimate (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T incr Θπ ξ₀ mπ mπT
        = Θ₁.trueError Θπ (T / N)
          / Θ₁.cvEstimate (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T incr Θπ ξ₀ mπ mπT)

end APosteriori.PaperSpec
