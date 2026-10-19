/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.EnlGridDrivers
import Dissertation.Aposteriori.JumpCellIdent
import Dissertation.Aposteriori.JumpGridSum

/-!
# The grid steps over the enlarged filtration as stochastic integrals

Over the enlarged filtration `enlJoint 𝒢₀ D h𝒢₀`, for `𝒢₀` independent of the whole joint
filtration of the Lévy driver `D = (W, N)`, every Brownian coordinate is a Brownian motion and `N`
is a Poisson random measure, so the `L²` Itô integral and the compensated integral are defined
over it. The increment step of the grid drivers at the node `i`, over the cell
`(tᵢ, tᵢ₊₁] = (iτ, (i+1)τ]`, is expressed through them:

* on a Brownian integrand `(z, 0)` with `z` square-integrable and measurable at `tᵢ`, it is the
  increment across the cell of `r ↦ ∫_0^r 1_{(tᵢ,tᵢ₊₁]} z · dW`;
* on a jump integrand `(0, a)` with `a` a square-integrable random mark profile measurable at
  `tᵢ`, it is the increment across the cell of `r ↦ ∫_0^r ∫ 1_{(tᵢ,tᵢ₊₁]} u dÑ`, for any
  representative `u` of `a` measurable for `enlJoint 𝒢₀ D h𝒢₀ tᵢ ⊗ 𝓔`.

## Main statements

* `levyL2GridDriversEnl_step_I_ae_eq_increment` — a grid step on `(z, a)` as the sum of the two
  integrals over the cell.
* `strictMono_gridNode` — the uniform grid nodes increase strictly.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

open LevyStochCalc LevyStochCalc.Driver LevyStochCalc.Poisson.Compensated
  Dissertation.CoupledFBSDEJ Dissertation.OneStep Dissertation.WellPosedness.Enlarged

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {n : ℕ}

/-- **A grid step over the enlarged filtration as stochastic integrals.** For a square-integrable
row `z` and a square-integrable random mark profile `a : Ω → L²(ν)`, both measurable for the
enlarged filtration at `tᵢ = iτ`, and a representative `u` of `a` measurable for that σ-algebra
tensor `𝓔`, the step at the node `i` sends `(z, a)` to the sum of the increments across
`(tᵢ, tᵢ₊₁]` of the multidimensional Itô integral of `r ↦ 1_{(tᵢ,tᵢ₊₁]}(r) z` and of the
compensated integral of `(r, e) ↦ 1_{(tᵢ,tᵢ₊₁]}(r) u(e)`, both over the enlarged filtration,
almost surely. -/
theorem levyL2GridDriversEnl_step_I_ae_eq_increment (i : Fin n)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : MemLp z 2 P)
    (hzm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] z) {u : Ω → E → ℝ}
    (hum : Measurable[(enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)).prod mE] (Function.uncurry u))
    {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a)
    (hau : ∀ᵐ ω ∂P, ⇑(a ω) =ᵐ[ν] u ω)
    (hU : MemLp (fun ω => (WithLp.toLp 2 (z ω, a ω) : LevyL2Integrand d ν)) 2 P)
    (hUm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      fun ω => (WithLp.toLp 2 (z ω, a ω) : LevyL2Integrand d ν))
    (hmW : ∀ j, Measurable (Function.uncurry fun ω r =>
      frozenCellVec (gridNode τ i) (gridNode τ (i + 1)) (fun ω j => z ω j) r ω j))
    (hpW : ∀ j, Probability.ProgressivelyMeasurable (enlJoint 𝒢₀ D h𝒢₀) fun ω r =>
      frozenCellVec (gridNode τ i) (gridNode τ (i + 1)) (fun ω j => z ω j) r ω j)
    (hqW : ∀ j, ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖frozenCellVec (gridNode τ i) (gridNode τ (i + 1)) (fun ω j => z ω j) r ω j‖₊
        : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hmN : Measurable fun p : Ω × ℝ × E =>
      frozenMark (gridNode τ i) (gridNode τ (i + 1)) u p.1 p.2.1 p.2.2)
    (hpN : Probability.MarkedProgressivelyMeasurable (enlJoint 𝒢₀ D h𝒢₀)
      (frozenMark (gridNode τ i) (gridNode τ (i + 1)) u))
    (hqN : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖frozenMark (gridNode τ i) (gridNode τ (i + 1)) u ω r e‖₊ : ℝ≥0∞) ^ 2
        ∂ν ∂volume ∂P < ⊤) :
    (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ n).step i).I (toLpMeas _ hU hUm) : Ω → ℝ)
      =ᵐ[P] fun ω => (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W
            (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
            (frozenCellVec (gridNode τ i) (gridNode τ (i + 1)) fun ω j => z ω j) hmW hpW hqW
            (gridNode τ (i + 1)) ω
          - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W
            (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
            (frozenCellVec (gridNode τ i) (gridNode τ (i + 1)) fun ω j => z ω j) hmW hpW hqW
            (gridNode τ i) ω)
        + (stochasticIntegral D.N (enlJoint 𝒢₀ D h𝒢₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
            (frozenMark (gridNode τ i) (gridNode τ (i + 1)) u) hmN hpN hqN (gridNode τ (i + 1)) ω
          - stochasticIntegral D.N (enlJoint 𝒢₀ D h𝒢₀)
            (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
            (frozenMark (gridNode τ i) (gridNode τ (i + 1)) u) hmN hpN hqN (gridNode τ i) ω) :=
  levyL2StepOver_I_ae_eq_increment D (enlJoint 𝒢₀ D h𝒢₀) (filtration_le_enlJoint D h𝒢₀)
    (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
    (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)
    (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) hz hzm hum ha ham hau hU hUm hmW hpW hqW hmN hpN
    hqN

include hτ in
/-- The uniform grid nodes `iτ` increase strictly for `τ > 0`. -/
theorem strictMono_gridNode : StrictMono (gridNode τ) := fun a b hab => by
  simp only [gridNode]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) hτ

end Dissertation.Aposteriori
