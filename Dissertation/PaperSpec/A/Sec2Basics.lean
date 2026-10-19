/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.A.Setting
import Dissertation.WellPosedness.Spec.Assumptions

/-!
# Section 2 of the well-posedness paper: the setting

Statement and equation numbers refer to the well-posedness paper at `e939294`. The setting of §2
is a Lévy driver `D` (a `d`-dimensional Brownian motion and an independent Poisson random measure
with intensity `dt ⊗ ν(de)`, `ν` σ-finite) on `(Ω, P)`, and the usual augmentation `(ℱ_t)` of the
filtration of the driver enlarged at time `0` by a σ-algebra `ℱ₀` independent of it.

## Main definitions

* `Dissertation.PaperSpec.A.sec2_separable` — `L²(ν; ℝʲ)` is separable.
* `Dissertation.PaperSpec.A.RepresentsMart` — a predictable pair represents a martingale.
* `Dissertation.PaperSpec.A.sec2_prp` — the predictable representation property.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

namespace Dissertation.PaperSpec.A

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Enlarged
  Dissertation.WellPosedness.Spec

universe u v w

/-- §2, first paragraph: for `ν` σ-finite on a countably generated measurable space `(E, ℰ)`,
`L²(ν; ℝʲ)` is separable for every `j ≥ 1`. -/
def sec2_separable : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (j : ℕ), 1 ≤ j →
    TopologicalSpace.SeparableSpace (Lp (EuclideanSpace ℝ (Fin j)) 2 ν)

section Rep

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P]

open LevyStochCalc in
/-- `(Z, U)` represents `M` on `[0, T]` over the filtration `(ℱ_t)` of §2: `Z` and `U` are
predictable with finite energy and vanish off `[0, T]`, and for every `t ∈ [0, T]`, almost surely
`M_t = M_0 + ∫_0^t Z_s dW_s + ∫_0^t ∫_E U_s(e) Ñ(ds, de)`. -/
def RepresentsMart (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (M : ℝ → Ω → ℝ)
    (Z : ℝ → Ω → Fin d → ℝ) (U : ℝ → Ω → E → ℝ) : Prop :=
  ∃ (hZ : ∀ j, Probability.Predictable (enlJoint 𝒢₀ D h𝒢₀) fun ω s => Z s ω j)
    (hZv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → Z s ω = 0)
    (hZe : ∀ j, Brownian.Ito.energy P T (fun ω s => Z s ω j) ≠ ⊤)
    (hU : Probability.MarkedPredictable (enlJoint 𝒢₀ D h𝒢₀) ν fun ω s e => U s ω e)
    (hUv : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → U s ω e = 0)
    (hUe : Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e) ≠ ⊤),
    ∀ t ∈ Set.Icc (0 : ℝ) T, M t =ᵐ[P] fun ω => M 0 ω
      + Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W (enlJoint 𝒢₀ D h𝒢₀)
          (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) Z
          (fun j => Brownian.Ito.measurable_uncurry_of_predictable (hZ j))
          (progressivelyMeasurable_of_predictable_of_vanish hZ hZv)
          (BSDEJ.Solves.sq_int_global_of_vanishing hZv hZe) t ω
      + Poisson.Compensated.stochasticIntegral D.N (enlJoint 𝒢₀ D h𝒢₀)
          (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) (fun ω s e => U s ω e)
          (hU.mono (Probability.markedPredictableSigma_le _ ν) le_rfl)
          hU.markedProgressivelyMeasurable
          (BSDEJ.Solves.marked_sq_int_global_of_vanishing hUv hUe) t ω

end Rep

/-- §2, the Brownian–Poisson predictable representation property, passed to the independent
initial enlargement: for `d ≥ 1` and `T > 0`, every square-integrable `(ℱ_t)`-martingale `M` is
represented on `[0, T]` by a predictable square-integrable pair `(Z, U)`, and any two representing
pairs agree up to null sets (the energies of their differences vanish). -/
def sec2_prp : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] (ν : Measure E) [SigmaFinite ν]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P), 0 < d → ∀ T : ℝ, 0 < T →
    ∀ M : ℝ → Ω → ℝ, Martingale M (enlJoint 𝒢₀ D h𝒢₀) P → (∀ t, MemLp (M t) 2 P) →
      (∃ (Z : ℝ → Ω → Fin d → ℝ) (U : ℝ → Ω → E → ℝ), RepresentsMart D h𝒢₀ hind₀ T M Z U)
      ∧ ∀ (Z Z' : ℝ → Ω → Fin d → ℝ) (U U' : ℝ → Ω → E → ℝ),
        RepresentsMart D h𝒢₀ hind₀ T M Z U → RepresentsMart D h𝒢₀ hind₀ T M Z' U' →
        (∀ j, LevyStochCalc.Brownian.Ito.energy P T (fun ω s => Z s ω j - Z' s ω j) = 0)
          ∧ LevyStochCalc.Poisson.Compensated.markedEnergy P ν T
              (fun ω s e => U s ω e - U' s ω e) = 0

end Dissertation.PaperSpec.A
