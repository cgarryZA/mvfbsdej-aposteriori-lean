/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InfMark

/-!
# §7.1.2 of the a-posteriori paper: the full-measure norm of an off-profile perturbation

Section and equation numbers refer to the a-posteriori paper at `aef0a71f`. On the
infinite-activity benchmark of §6.1.6, with `ν(de) = Λ e⁻² de` on `(0, 1]` (`nuInf`), the
off-profile perturbation direction is the weighted feature `q₂(e) = e φ₂(e) = √2 e cos(2πe)`
(`weightedFeature 2`), the small-jump Gram is `Σ(η) = (∫_{(0,η]} qⱼ qₖ dν)ⱼₖ` (`markGram`), and
the truncated norm charges the energy of a jump integrand on the simulated marks `(η, ∞)` only.

## Main definitions

* `APosteriori.PaperSpec.sec9_inftrap_factor` — the factor `Λ / (Λ − Σ(η)₂₂)` between the full
  and the truncated norm at `η = 0.05` and its value `1.11`.
-/

open MeasureTheory

namespace APosteriori.PaperSpec
open APosteriori APosteriori.PaperSpec

universe u

/-- §7.1.2, the factor at the largest cutoff ("Evaluating `Dπ` with the full measure on the same
paths raises the effectivity to `0.552`, a factor of `1.11` as predicted in Section 6.1.6", with
§6.1.6: "Using the full norm in `Dπ` therefore multiplies the effectivity `Dπ/Eπ` by
`Λ / (Λ − Σ(η)₂₂)`"). `Λ > 0` at `η = 0.05`: the small-jump Gram entry of the off-profile feature is
`Σ(η)₂₂ = ∫_{(0,η]} q₂² dν = Λ (η + sin(4πη)/(4π))`; for a grid of `N` steps of length `τ` and
coefficients `aᵢ`, the off-profile perturbation `δUᵢ = aᵢ q₂` has full-measure energy
`∑ᵢ τ E‖δUᵢ‖²_{L²(ν)}` equal to `Λ / (Λ − Σ(η)₂₂)` times its truncated energy
`∑ᵢ τ E‖δUᵢ‖²_{L²(ν|_{(η,∞)})}`, which at a common `Eπ` is the factor on the effectivity; and
`Λ / (Λ − Σ(η)₂₂) = 1 / (0.95 − sin(π/5)/(4π))`, which is `1.11` to two decimals. -/
def sec9_inftrap_factor : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Λ : ℝ), 0 < Λ →
    ∀ (N : ℕ) (τ : ℝ) (a : Fin N → Ω → ℝ) (Dfull Dtrunc : ℝ),
    Dfull = ∑ i, τ * ∫ ω, ∫ e, (a i ω * weightedFeature 2 e) ^ 2 ∂nuInf Λ ∂P →
    Dtrunc = ∑ i, τ * ∫ ω, ∫ e in Set.Ioi 0.05, (a i ω * weightedFeature 2 e) ^ 2 ∂nuInf Λ ∂P →
      markGram (nuInf Λ) (Set.Ioc 0 0.05) 4 2 2
          = Λ * (0.05 + Real.sin (4 * Real.pi * 0.05) / (4 * Real.pi))
      ∧ Dfull = Λ / (Λ - markGram (nuInf Λ) (Set.Ioc 0 0.05) 4 2 2) * Dtrunc
      ∧ Λ / (Λ - markGram (nuInf Λ) (Set.Ioc 0 0.05) 4 2 2)
          = 1 / (0.95 - Real.sin (Real.pi / 5) / (4 * Real.pi))
      ∧ |1 / (0.95 - Real.sin (Real.pi / 5) / (4 * Real.pi)) - 1.11| < 0.005

end APosteriori.PaperSpec
