/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Stability.IntegrableDrift
import Dissertation.WellPosedness.System.PaperWeakS2

/-!
# The means of the Brownian and compensated Poisson integrals

The Brownian and the compensated Poisson integrals are martingales vanishing at time `0`, so they
have mean zero at every time `t ≥ 0`.

## Main statements

* `integral_eq_zero_of_martingale` — a martingale vanishing at `0` has mean zero.
* `integral_multidimStochasticIntegral_eq_zero`, `integral_compensatedStochasticIntegral_eq_zero`
  — the Brownian and the compensated Poisson integrals have mean zero.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace Dissertation.WellPosedness.System

open LevyStochCalc

/-! ### The means of the stochastic integrals -/

section Martingale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A real martingale that vanishes almost surely at time `0` has mean `0` at every `t ≥ 0`. -/
theorem integral_eq_zero_of_martingale {F : Filtration ℝ ‹MeasurableSpace Ω›} {M : ℝ → Ω → ℝ}
    (hM : Martingale M F P) (h0 : M 0 =ᵐ[P] 0) {t : ℝ} (ht : 0 ≤ t) : ∫ ω, M t ω ∂P = 0 := by
  have h := hM.setIntegral_eq ht MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae h0] at h
  simpa using h.symm

/-- **The multidimensional Itô integral has mean zero** at every time `t ≥ 0`:
`𝔼 ∫_0^t σ_s dW_s = 0`. -/
theorem integral_multidimStochasticIntegral_eq_zero {d : ℕ}
    (W : Brownian.Multidim.MultidimBrownianMotion P d) {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    (hℱ : ∀ j, Brownian.IsBrownianFiltration (W.W j) ℱ) (σ : ℝ → Ω → Fin d → ℝ)
    (hm : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => σ s ω j))
    (hp : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => σ s ω j)
    (hq : ∀ j : Fin d, ∀ T' : ℝ, 0 < T' →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', (‖σ s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ σ hm hp hq t ω ∂P
      = 0 := by
  unfold Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral
    Brownian.Ito.stochasticIntegral
  rw [integral_finsetSum _ fun j _ => (Brownian.Ito.stochasticIntegralBrownian_memLp (W.W j) ℱ
    (hℱ j) _ (hm j) (hp j) (hq j) t).integrable one_le_two]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact integral_eq_zero_of_martingale
    (Brownian.Ito.martingale_stochasticIntegralBrownian (W.W j) ℱ (hℱ j) _ (hm j) (hp j) (hq j))
    (Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos (W.W j) ℱ (hℱ j) _ (hm j) (hp j)
      (hq j) le_rfl) ht

/-- **The compensated Poisson integral has mean zero** at every time `t ≥ 0`:
`𝔼 ∫_0^t ∫_E φ_s(e) Ñ(ds, de) = 0`. -/
theorem integral_compensatedStochasticIntegral_eq_zero {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [SigmaFinite ν] (N : Poisson.PoissonRandomMeasure P ν)
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (hℱ : Poisson.IsPoissonFiltration N ℱ)
    (φ : Ω → ℝ → E → ℝ) (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hq : ∀ T' : ℝ, 0 < T' →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e, (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Poisson.Compensated.stochasticIntegral N ℱ hℱ φ hm hp hq t ω ∂P = 0 :=
  integral_eq_zero_of_martingale
    (Poisson.Compensated.martingale_stochasticIntegral_rightCont N ℱ hℱ φ hm hp hq)
    ((Poisson.Compensated.stochasticIntegral_ae_eq_process N ℱ hℱ φ hm hp hq 0).trans
      (Poisson.Compensated.process_ae_zero_of_nonpos N ℱ hℱ φ hm hp hq le_rfl)) ht

end Martingale

end Dissertation.WellPosedness.System
