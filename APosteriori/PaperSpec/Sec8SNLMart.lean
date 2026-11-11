/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSNL
import APosteriori.PaperSpec.Setting

/-!
# §6.2.5 of the a-posteriori paper: the exact solution at the printed data

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The printed data
of the state-nonlinear benchmark are `σ₀ = h₀ = ½`, `ν(E) = 1`, `T = 1`, `X₀ ∼ N(0, 1)` and
`N = 40`, on a Lévy driver with one Brownian coordinate and a finite mark measure on the enlarged
basis.

## Main definitions

* `APosteriori.PaperSpec.sec8_snl_exists` — the exact discrete solution exists at the printed
  data.
* `APosteriori.PaperSpec.sec8_snl_nonzero_M` — its orthogonal martingale is nonzero.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori
    APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- §6.2.5, the existence of the exact discrete solution that the passage presupposes ("The exact
discrete solution is Markov"), at the printed data. Over every Lévy driver with one Brownian
coordinate and a finite mark measure with `ν(E) = 1` on the enlarged basis, on the grid `N = 40`
of `T = 1`, for every initial datum `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)` with law `N(0, 1)`, the state-nonlinear
benchmark at `σ₀ = h₀ = ½` has an exact discrete solution with initial value `ξ₀`. -/
def sec8_snl_exists : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : 0 < (1 : ℝ) / (40 : ℕ))
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    ν.real Set.univ = 1 → StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → MemLp ξ₀ 2 P →
    HasLaw (fun ω => ξ₀ ω 0) (gaussianReal 0 1) P →
    ∃ Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ 40) 1 1,
      DiscreteSolution D h𝒢₀ hind₀ 1 40 hτ (snlCoeffs ν (1 / 2) (1 / 2)) ξ₀ Θ

/-- §6.2.5, the orthogonal martingale of the exact discrete solution ("Its martingale component
… is nonzero for this benchmark"), at the printed data. Over every Lévy driver with one Brownian
coordinate and a finite mark measure with `ν(E) = 1` on the enlarged basis, on the grid `N = 40`
of `T = 1`, every exact discrete solution of the state-nonlinear benchmark at `σ₀ = h₀ = ½` with
`X₀ ∼ N(0, 1)` has an orthogonal martingale that is not almost surely zero at every node. -/
def sec8_snl_nonzero_M : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : 0 < (1 : ℝ) / (40 : ℕ))
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ 40) 1 1),
    ν.real Set.univ = 1 →
    Θ.IsScheme → Θ.Follows (snlCoeffs ν (1 / 2) (1 / 2)) 1 →
    HasLaw ((Θ.fwd 0).X 0) (gaussianReal 0 1) P →
    ¬ ∀ k, (Θ.bwd 0).M k =ᵐ[P] 0

end APosteriori.PaperSpec
