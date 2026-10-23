/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InfMark

/-!
# §7.1.6 of the a-posteriori paper: the inflation of truncation-only scoring

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. On the
infinite-activity benchmark of §6.1.5, with `ν(de) = Λ e⁻² de` on `(0, 1]` (`nuInf`), the
off-profile perturbation direction is the weighted feature `q₂(e) = e φ₂(e) = √2 e cos(2πe)`
(`weightedFeature 2`), the small-jump Gram is `Σ(η) = (∫_{(0,η]} qⱼ qₖ dν)ⱼₖ` (`markGram`), and
truncation-only scoring charges the energy of a jump integrand on the simulated marks `(η, ∞)`
only.

## Main definitions

* `APosteriori.PaperSpec.sec9_inftrap_factor` — the inflation factor `Λ / (Λ − Σ(η)₂₂)` of
  truncation-only scoring at `η = 0.05` and its value `1.11`.
-/

open MeasureTheory

namespace APosteriori.PaperSpec
open APosteriori APosteriori.PaperSpec

universe u

/-- §7.1.6, the inflation of truncation-only scoring at the largest cutoff ("Truncation-only
scoring inflates it by a factor of `1.11` at `η = 0.05`", with §6.1.5: discarding the sub-`η`
marks "inflates the off-profile ratio over matched scoring by exactly `Λ / (Λ − Σ(η)₂₂)`"). For
`Λ > 0` at `η = 0.05`: the small-jump Gram entry of the off-profile feature is
`Σ(η)₂₂ = ∫_{(0,η]} q₂² dν = Λ (η + sin(4πη)/(4π))`; for a grid of `N` steps of length `τ` and
coefficients `aᵢ`, the off-profile perturbation `δUᵢ = aᵢ q₂` has full-measure energy
`∑ᵢ τ E‖δUᵢ‖²_{L²(ν)}`, the charge of matched scoring, equal to `Λ / (Λ − Σ(η)₂₂)` times its
truncated energy `∑ᵢ τ E‖δUᵢ‖²_{L²(ν|_{(η,∞)})}`, the charge of truncation-only scoring; and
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
