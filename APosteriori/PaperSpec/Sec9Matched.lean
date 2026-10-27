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
# §7.1.6 of the a-posteriori paper: channel sensitivity at matched discrete error

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The residual shares
and the predictions are population identities the subsection invokes, in the setting of Section 6
(the linear benchmark of §6.1.1, `benchCoeffs`, on the grid drivers `levyL2GridDriversEnl` of the
enlarged filtration, with the estimator `Eπ` of Definition 3.7 and the true error `Dπ` of (1.2)
of `HVecCand`). The quadratic scaling concerns the Monte Carlo estimates `D̂π`, `Êπ` on shared
sample paths under the control-variate law convention (`PathCand`). `Eπ` is the sum of four
terms: the initial residual energy `E|X̂₀ − ξ₀|²`, the terminal residual energy
`E|Ŷ_N − g(X̂_N, Law X̂_N)|²`, and the maxima over the steps of the cumulative forward and
backward residual energies `E|Cˣᵢ|²` and `E|Cʸᵢ|²`. For an integrand-only
perturbation of the scalar benchmark the four terms are `0`, `0`, `β₁² A` and `A`, so the
cumulative residuals share `Eπ` as `β₁² : 1`; for a perturbation of the orthogonal martingale
alone the backward cumulative term is the only term that can be nonzero (it is `E|M̂_N|²`, zero
when `M̂ = 0`); the predicted effectivity `(1 + β₁²)⁻¹` of Remark 6.1 is `1/1.09 ≃ 0.9174` at
`β₁ = 0.3` and `1/5 = 0.2` at `β₁ = 2`; and along a perturbation direction scaled by `ε`, both
Monte Carlo estimates `D̂π` and `Êπ` scale with `ε²`.

## Main definitions

* `APosteriori.PaperSpec.sec9_matched_shares` — the four residual terms of an integrand-only
  perturbation: `0`, `0`, `β₁² A`, `A`.
* `APosteriori.PaperSpec.sec9_matched_predictions` — the predicted effectivities at
  `β₁ = 0.3` and `β₁ = 2`.
* `APosteriori.PaperSpec.sec9_matched_scaling` — on shared paths, `D̂π` and `Êπ` of
  `Θπ + ε (Θ¹ − Θπ)` are `ε²` times those of `Θ¹`, the calibrated `ε` reaches the target, and the
  effectivity does not depend on `ε ≠ 0`.
* `APosteriori.PaperSpec.sec9_matched_M_only` — the four residual terms of an M-only
  perturbation: `0`, `0`, `0`, `E|M̂_N|²`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.Law

universe u v w

/-- §7.1.6, the residual shares of an integrand-only perturbation. Under the hypotheses of
`rem_exact_effectivity` (the scalar linear benchmark `m = n = d = 1`, `G = 1`, an exact discrete
solution `Θπ` on the uniform grid `τ = T / N` with initial datum `ξ₀`, and a candidate `Θ` with the
forward and backward states and the martingale of `Θπ` and any square-integrable node-adapted
integrands `(Ẑᵢ, Ûᵢ)`), the four terms of `Eπ` are: the initial residual energy
`E|X̂₀ − ξ₀|² = 0`, the terminal residual energy `E|Ŷ_N − g(X̂_N, Law X̂_N)|² = 0`, the maximum
of the cumulative forward residual energies `maxᵢ E|Cˣᵢ|² = β₁² A` and the maximum of the
cumulative backward residual energies `maxᵢ E|Cʸᵢ|² = A`, where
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

/-- §7.1.6, the predicted effectivities. The effectivity `1 / (1 + β₁²)` of Remark 6.1 is
`1 / 1.09`, which is `0.9174` to four decimals, at `β₁ = 0.3`, and `1 / 5 = 0.2` at `β₁ = 2`. -/
def sec9_matched_predictions : Prop :=
  1 / (1 + (0.3 : ℝ) ^ 2) = 1 / 1.09 ∧ |1 / (1.09 : ℝ) - 0.9174| < 0.00005
    ∧ 1 / (1 + (2 : ℝ) ^ 2) = 1 / 5 ∧ (1 / 5 : ℝ) = 0.2

/-- §7.1.6, the quadratic scaling of the Monte Carlo estimates on shared paths ("Each perturbation
is rescaled by `ε = (d/D̂π(1))^{1/2}` to a common measured error `d ∈ {10⁻⁴, 10⁻³, 10⁻²}`; both
quantities scale quadratically, so their ratio is unchanged across targets to round-off"), the
estimates being formed on paths shared by calibration and scoring, which "unchanged across targets
to round-off" requires of Monte Carlo estimates, under the control-variate law convention of
§6.1.1. The printed instance is the continuous-mark benchmark of §6.1.4 (`n = m = d = 1`,
`G = 1`, `ν = Λ de` on `[0, 1]` and the jump floor `h₀ χ`, `χ(e) = 1 + (√2/2) cos(πe)`); the
statement is its general form, for the linear benchmark of §6.1.1 at every mark measure `ν` and jump
floor `h₀`. For a coupling `G ∈ ℝ^{m×n}`, take `P` sample paths of the uniform grid `τ = T / N` with
realised increments `I_{p,i}`, linear in the integrand, and let the values `Θ^π` of the exact tuple
on the paths solve the scheme with these increments, the initial data `ξ_{p,0}` and the coefficients
read at the exact means `m^π_i`, `m^π_N` (`PathCand.SolvesAt` at their Dirac laws). Let `Θ¹` be a
candidate on the same paths, `ε` a real number, and `Θᵉ = Θ^π + ε (Θ¹ − Θ^π)` on every path in every
channel: the forward and backward states, the integrands `(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν)` and the
orthogonal martingale. With the path average in place of each expectation, `D̂π` the estimate of the
true error against `Θ^π` (`PathCand.trueError`) and `Êπ` the estimate of the estimator under the
control-variate law convention (`PathCand.cvEstimate`): `D̂π(Θᵉ) = ε² D̂π(Θ¹)` and
`Êπ(Θᵉ) = ε² Êπ(Θ¹)`; for every target `d ≥ 0` with `D̂π(Θ¹) > 0`, the scaling
`ε = (d / D̂π(Θ¹))^{1/2}` gives `D̂π(Θᵉ) = d`; and for `ε ≠ 0`,
`D̂π(Θᵉ) / Êπ(Θᵉ) = D̂π(Θ¹) / Êπ(Θ¹)`. -/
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
      ∧ (∀ target : ℝ, 0 ≤ target → 0 < Θ₁.trueError Θπ (T / N) →
          ε = Real.sqrt (target / Θ₁.trueError Θπ (T / N)) →
          Θε.trueError Θπ (T / N) = target)
      ∧ (ε ≠ 0 → Θε.trueError Θπ (T / N)
          / Θε.cvEstimate (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T incr Θπ ξ₀ mπ mπT
        = Θ₁.trueError Θπ (T / N)
          / Θ₁.cvEstimate (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T incr Θπ ξ₀ mπ mπT)

/-- §7.1.6, the martingale channel contributes only to the backward cumulative residual ("`M` only
to the cumulative backward defect"). Under the hypotheses of `sec8_Mmode` (an exact discrete
solution `Θπ` following coefficients `C` with vanishing martingale and initial datum `ξ₀`, and a
candidate `Θ` with the states and the integrands of `Θπ`), the four terms of `Eπ` of `Θ` are: the
initial residual energy `E|X̂₀ − ξ₀|² = 0`, the terminal residual energy
`E|Ŷ_N − g(X̂_N, Law X̂_N)|² = 0`, the maximum of the cumulative forward residual energies
`maxᵢ E|Cˣᵢ|² = 0` and the maximum of the cumulative backward residual energies, which is the
terminal martingale energy `∑_c E|M̂_{c,N}|²`. -/
def sec9_matched_M_only : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N) (C : Coeffs ν n m d) (ξ₀ : Fin n → Ω → ℝ)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θπ.IsScheme → Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
    (∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0) →
    (∀ a, Θ.X a = (Θπ.fwd a).X) → (∀ c, Θ.Y c = (Θπ.bwd c).Y) →
    (∀ c, Θ.Z c = (Θπ.bwd c).Z) →
    ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂P = 0
      ∧ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂P = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂P) = 0
      ∧ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂P)
        = ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P

end APosteriori.PaperSpec
