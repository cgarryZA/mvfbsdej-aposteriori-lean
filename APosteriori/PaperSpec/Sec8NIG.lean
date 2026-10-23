/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InfMark
import Mathlib.Probability.Distributions.Gaussian.Real
import APosteriori.PaperSpec.Sec4

/-!
# §6.1.6 of the a-posteriori paper: the NIG mark distribution

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The modified Bessel
function `K₁` is defined by its integral representation `K₁(z) = ∫_{t>0} e^{−z cosh t} cosh t dt`,
`z > 0`; the NIG Lévy density and measure and the inverse-Gaussian variance mixing law are defined
from it.

## Main definitions

* `APosteriori.PaperSpec.nigK1`, `nigDensity`, `nigMeasure` — `K₁`, the NIG Lévy density and
  measure.
* `APosteriori.PaperSpec.nigMixDensity`, `nigMixMeasure` — the inverse-Gaussian mixing density
  and law.
* `APosteriori.PaperSpec.sec8_nig_asymptotic`, `sec8_nig_moments`, `sec8_nig_cutoff`,
  `sec8_nig_exponent`, `sec8_nig_mixture`, `sec8_nig_types`, `sec8_nig_profile` — the clauses of
  §6.1.6.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Positive-real integral representation of the modified Bessel function K₁. -/
noncomputable def nigK1 (z : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh t

/-- The symmetric NIG Lévy density, set to zero at the excluded origin. -/
noncomputable def nigDensity (α δ e : ℝ) : ℝ :=
  if e = 0 then 0 else δ * α / Real.pi * nigK1 (α * |e|) / |e|

/-- The one-type symmetric NIG Lévy measure on ℝ, with zero mass at the origin. -/
noncomputable def nigMeasure (α δ : ℝ) : Measure ℝ :=
  volume.withDensity (fun e => ENNReal.ofReal (nigDensity α δ e))

/-- Inverse-Gaussian mixing density with mean a/α and shape a². -/
noncomputable def nigMixDensity (α a v : ℝ) : ℝ :=
  if 0 < v then a / Real.sqrt (2 * Real.pi * v ^ 3) *
    Real.exp (a * α - a ^ 2 / (2 * v) - α ^ 2 * v / 2) else 0

/-- The positive variance mixing law for a NIG cell of length τ, a = δτ. -/
noncomputable def nigMixMeasure (α a : ℝ) : Measure ℝ :=
  volume.withDensity (fun v => ENNReal.ofReal (nigMixDensity α a v))

/-- §6.1.6: the Bessel asymptote and the resulting small-jump density asymptote. -/
def sec8_nig_asymptotic : Prop :=
  Tendsto (fun z => z * nigK1 z) (𝓝[>] 0) (𝓝 1) ∧
  ∀ α δ : ℝ, 0 < α → 0 < δ →
    Tendsto (fun e => e ^ 2 * nigDensity α δ e) (𝓝[≠] 0) (𝓝 (δ / Real.pi))

/-- §6.1.6, the NIG Lévy measure `ν₀` with parameters `α, δ > 0`: it is σ-finite, has no atom at
`0`, has infinite mass and infinite first absolute moment, and its second moment is `δ / α`. -/
def sec8_nig_moments : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ →
    SigmaFinite (nigMeasure α δ) ∧ nigMeasure α δ {0} = 0 ∧
    nigMeasure α δ Set.univ = ⊤ ∧
    (∫⁻ e, ENNReal.ofReal |e| ∂nigMeasure α δ) = ⊤ ∧
    (∫⁻ e, ENNReal.ofReal (e ^ 2) ∂nigMeasure α δ) = ENNReal.ofReal (δ / α)

/-- §6.1.6: every symmetric cutoff has an integrable zero compensator, and the omitted
small-jump quadratic energy tends to zero. -/
def sec8_nig_cutoff : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ →
    (∀ η : ℝ, 0 < η →
      IntegrableOn (fun e : ℝ => e) {e | η < |e|} (nigMeasure α δ) ∧
      (∫ e in {e : ℝ | η < |e|}, e ∂nigMeasure α δ) = 0) ∧
    Tendsto (fun η => ∫⁻ e in {e : ℝ | |e| ≤ η}, ENNReal.ofReal (e ^ 2) ∂nigMeasure α δ)
      (𝓝[>] 0) (𝓝 0)

/-- §6.1.6: the symmetric Lévy exponent, without a finite first-moment assumption. -/
def sec8_nig_exponent : Prop :=
  ∀ α δ u : ℝ, 0 < α → 0 < δ →
    Integrable (fun e => Real.cos (u * e) - 1) (nigMeasure α δ) ∧
    (∫ e, (Real.cos (u * e) - 1) ∂nigMeasure α δ) =
      δ * (α - Real.sqrt (α ^ 2 + u ^ 2))

/-- §6.1.6: the variance mixture is a probability law with the exact NIG cell
characteristic function; the product law supplies independence of V and ξ. -/
def sec8_nig_mixture : Prop :=
  ∀ α δ τ : ℝ, 0 < α → 0 < δ → 0 < τ →
    IsProbabilityMeasure (nigMixMeasure α (δ * τ)) ∧
    (∀ u : ℝ, (∫ v, Real.exp (-(u ^ 2) * v / 2) ∂nigMixMeasure α (δ * τ)) =
      Real.exp (δ * τ * (α - Real.sqrt (α ^ 2 + u ^ 2)))) ∧
    ∀ u : ℝ,
      (∫ p : ℝ × ℝ, Complex.exp (Complex.I * (u * Real.sqrt p.1 * p.2 : ℝ))
        ∂((nigMixMeasure α (δ * τ)).prod (gaussianReal 0 1))) =
      Complex.exp (δ * τ * (α - Real.sqrt (α ^ 2 + u ^ 2)) : ℝ)

/-- §6.1.6, the mark types ("By disjointness and the normalisation `δ = α`,
`q_j(k, e) := 1_{j = k} e` satisfies `⟨q_j, q_k⟩ = δ_jk`"; "The fourth type has zero driving
coefficient and provides the off-profile perturbation direction"). For `α > 0` and `J ≥ 1`
disjoint types each carrying `ν₀ = NIG(α, δ = α)`, `ν = ∑_j δ_j ⊗ ν₀` has infinite mass and
`∫ e² dν = J`, the `q_j` are orthonormal in `L²(ν)` and `∫ (a_j e)² dν(j, e) = ∑_j a_j²` for every
profile `a`; and at the reported `J = 4` the fourth type `q₄` is orthogonal in `L²(ν)` to the
driving profile `χ_NIG(j, e) = a_j e`, `a = (1, 0.7, 0.4, 0)/√1.65`. -/
def sec8_nig_types : Prop :=
  ∀ α : ℝ, 0 < α →
    (∀ J : ℕ, 0 < J →
      let ν := (Measure.count : Measure (Fin J)).prod (nigMeasure α α)
      (ν Set.univ = ⊤) ∧
      (∫⁻ p : Fin J × ℝ, ENNReal.ofReal (p.2 ^ 2) ∂ν) = (J : ℝ≥0∞) ∧
      (∀ j k : Fin J,
        (∫ p : Fin J × ℝ, (if p.1 = j then p.2 else 0) * (if p.1 = k then p.2 else 0) ∂ν)
          = if j = k then 1 else 0) ∧
      (∀ a : Fin J → ℝ,
        (∫ p : Fin J × ℝ, (a p.1 * p.2) ^ 2 ∂ν) = ∑ j, a j ^ 2))
    ∧ let ν := (Measure.count : Measure (Fin 4)).prod (nigMeasure α α)
      let a : Fin 4 → ℝ := fun j => (![1, 0.7, 0.4, 0] : Fin 4 → ℝ) j / Real.sqrt 1.65
      (∫ p : Fin 4 × ℝ, (if p.1 = 3 then p.2 else 0) * (a p.1 * p.2) ∂ν) = 0

/-- The printed four-type coefficient vector has norm one and zero fourth coordinate. -/
def sec8_nig_profile : Prop :=
  let a : Fin 4 → ℝ := fun j => (![1, 0.7, 0.4, 0] : Fin 4 → ℝ) j / Real.sqrt 1.65
  (∑ j, a j ^ 2) = 1 ∧ a 3 = 0

end APosteriori.PaperSpec
