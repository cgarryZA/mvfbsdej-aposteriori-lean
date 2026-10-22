/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkInfActivity
import LevyStochCalc.Poisson.RandomMeasure

/-!
# §6.1.5 of the a-posteriori paper: the rate of the simulated marks

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. The Lévy measure is
`ν(de) = Λ e⁻² de` on `(0, 1]` (`nuInf`), taken on `ℝ` and carried by `(0, 1]`, and the marks
above a cutoff `η` are simulated exactly. The marks are the points of a Poisson random measure `N`
on `[0, ∞) × ℝ` of intensity `dt ⊗ ν`, so the number of marks `e > η` in the time interval
`(s, t]` is `N((s, t] × (η, ∞))`.

## Main definitions

* `APosteriori.PaperSpec.sec8_infmark_rate` — the marks `e > η` have mass
  `ν((η, ∞)) = ∫_η^1 Λ e⁻² de = Λ (η⁻¹ − 1)`, their mean number per unit time is that mass, and
  at `Λ = 1`, `η = 10⁻³` it is `999`.
-/

open MeasureTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori

universe u w

/-- §6.1.5, the rate of the simulated marks ("we fix a cutoff `η` ... and simulate the marks
`e > η` explicitly. At `η = 10⁻³` their number per unit time per path has mean
`∫_η^1 Λ e⁻² de = Λ(η⁻¹ − 1) = 999`", with `Λ = 1`). For `Λ > 0` and `0 < η ≤ 1`:
`∫_η^1 Λ e⁻² de = Λ (η⁻¹ − 1)`; the marks `e > η` have mass `ν((η, ∞)) = Λ (η⁻¹ − 1)`; and every
Poisson random measure `N` of intensity `dt ⊗ ν` has, over any time interval `(s, t]` with
`0 ≤ s ≤ t`, mean count `E N((s, t] × (η, ∞)) = (t − s) Λ (η⁻¹ − 1)`. At `Λ = 1`,
`η = 10⁻³ = 1/1000` the integral, `Λ (η⁻¹ − 1)` and the mass are `999`. -/
def sec8_infmark_rate : Prop :=
  (∀ Λ η : ℝ, 0 < Λ → 0 < η → η ≤ 1 →
    ∫ e in η..1, Λ / e ^ 2 = Λ * (η⁻¹ - 1)
    ∧ nuInf Λ (Set.Ioi η) = ENNReal.ofReal (Λ * (η⁻¹ - 1))
    ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{u, 0, w} P (nuInf Λ)) (s t : ℝ),
      0 ≤ s → s ≤ t →
        ∫⁻ ω, N.N ω (Set.Ioc s t ×ˢ Set.Ioi η) ∂P = ENNReal.ofReal ((t - s) * (Λ * (η⁻¹ - 1))))
  ∧ ∫ e in (1 / 1000 : ℝ)..1, 1 / e ^ 2 = 999
  ∧ (1 : ℝ) * ((1 / 1000 : ℝ)⁻¹ - 1) = 999
  ∧ nuInf 1 (Set.Ioi (1 / 1000)) = 999

end APosteriori.PaperSpec
