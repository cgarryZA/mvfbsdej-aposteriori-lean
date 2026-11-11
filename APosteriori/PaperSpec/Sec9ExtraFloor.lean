/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.EnlGridDrivers

/-!
# §7.2.1 of the a-posteriori paper: the martingale floor of the true error

Section and equation numbers refer to the a-posteriori paper at `aef0a71f`.

## Main definitions

* `APosteriori.PaperSpec.sec9_martingale_floor` — with `M̂ = 0`, the true error is at least the
  terminal energy of the reference martingale.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u v w

/-- §7.2.1, the martingale floor ("With `M̂ = 0`, the reference martingale contributes an
irreducible error"). On the grid drivers of the enlarged filtration of a Lévy driver, on the
uniform grid `τ = T / N`, for every candidate `Θ̂` whose orthogonal martingale vanishes at the
terminal node and every reference `Θ` (the exact tuple in the paper), the true error (1.2) of `Θ̂`
against `Θ` is at least `𝔼|M_N|²`, the terminal energy of the martingale of `Θ`, whatever the
other components of `Θ̂`. -/
def sec9_martingale_floor : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) (hτ : 0 < T / N) {n m : ℕ}
    (Θ Θ' : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    (∀ c, Θ.M c (Fin.last N) =ᵐ[P] 0) →
    ∑ c, ∫ ω, Θ'.M c (Fin.last N) ω ^ 2 ∂P ≤ Θ.Dpi Θ'

end APosteriori.PaperSpec
