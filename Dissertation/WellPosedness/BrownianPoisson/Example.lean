/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.BrownianPoisson.Estimate
import Dissertation.WellPosedness.MarkCoding.Coding
import Dissertation.WellPosedness.BrownianPoisson.Hypotheses
import Dissertation.WellPosedness.MarkCoding.Integral
import LevyStochCalc.Driver.Existence
import LevyStochCalc.Driver.AugJointRightCont

/-!
# The multidimensional Itô integral of the zero integrand

The multidimensional Itô integral against a `d`-dimensional Brownian motion is the sum of its
coordinate integrals, each of which vanishes almost surely for the zero integrand. Hence the
integral of the zero integrand vanishes almost surely at each time `r`.

## Main statements

* `multidimStochasticIntegral_zero_ae` — the integral of the zero integrand vanishes a.s.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Dissertation.WellPosedness.BrownianPoisson

open LevyStochCalc.BSDEJ.Solves LevyStochCalc

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

/-- The multidimensional Itô integral of the zero integrand vanishes almost surely. -/
theorem multidimStochasticIntegral_zero_ae (W : Brownian.Multidim.MultidimBrownianMotion P d)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱ : ∀ i, Brownian.IsBrownianFiltration (W.W i) ℱ)
    (hm : ∀ i : Fin d, Measurable (Function.uncurry fun (_ : Ω) (_ : ℝ) =>
      (0 : Fin d → ℝ) i))
    (hp : ∀ i : Fin d, Probability.ProgressivelyMeasurable ℱ fun (_ : Ω) (_ : ℝ) =>
      (0 : Fin d → ℝ) i)
    (hq : ∀ i : Fin d, ∀ T : ℝ, 0 < T →
      ∫⁻ _ω, ∫⁻ _s in Set.Icc (0 : ℝ) T, (‖(0 : Fin d → ℝ) i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (r : ℝ) :
    Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ (fun _ _ => 0) hm hp hq r
      =ᵐ[P] 0 := by
  have h : ∀ i : Fin d, ∀ᵐ ω ∂P, Brownian.Ito.stochasticIntegralBrownian (W.W i) ℱ (hℱ i)
      (fun _ _ => (0 : ℝ)) (hm i) (hp i) (hq i) r ω = 0 := fun i =>
    Brownian.Ito.stochasticIntegralBrownian_ae_zero (W.W i) ℱ (hℱ i) (hm i) (hp i) (hq i) r
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact Finset.sum_eq_zero fun i _ => hω i

end Dissertation.WellPosedness.BrownianPoisson
