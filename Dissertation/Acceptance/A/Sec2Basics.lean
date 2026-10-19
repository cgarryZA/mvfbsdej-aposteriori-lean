/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.A.Sec2Basics
import LevyStochCalc.Poisson.Compensator
import Dissertation.WellPosedness.Enlarged.Representation
import Dissertation.WellPosedness.Enlarged.PredictableRepresentation
import Dissertation.WellPosedness.Enlarged.RepresentationUnique
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Dissertation.WellPosedness.Existence.AffineExample

/-!
# Section 2 of the well-posedness paper: proofs for the setting

## Main statements

* `Dissertation.Acceptance.A.sec2_separable` — `L²(ν; ℝʲ)` is separable.
* `Dissertation.Acceptance.A.sec2_prp` — the predictable representation property.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

namespace Dissertation.Acceptance.A

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Enlarged
  Dissertation.WellPosedness.BrownianPoisson

universe u v w

/-- §2, `L²(ν; ℝʲ)` is separable. -/
theorem sec2_separable : PaperSpec.A.sec2_separable.{v} :=
  fun _ _ _ _ _ => inferInstance

/-- §2, the predictable representation property over the enlarged filtration. -/
theorem sec2_prp : PaperSpec.A.sec2_prp.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ _ ν _ d P _ D h𝒢₀ hind₀ hd T hT M hM hM2
  set ℱ := enlJoint 𝒢₀ D h𝒢₀ with hℱ
  have hW := isBrownianFiltration_enlJoint D h𝒢₀ hind₀
  have hN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀
  refine ⟨?_, ?_⟩
  · have hMm : AEStronglyMeasurable[ℱ T] (M T) P := (hM.1 T).aestronglyMeasurable
    obtain ⟨G, K, hrep⟩ := exists_jointIntegral_enlJoint D h𝒢₀ hind₀ hd hT (hM2 T) hMm
    obtain ⟨G', K', hG'p, hK'p, hG'K'⟩ :=
      exists_predictable_of_jointIntegral_enlJoint D h𝒢₀ hind₀ hT G K
    have hrep' : M T =ᵐ[P] fun ω => P[M T | ℱ 0] ω
        + LevyStochCalc.Driver.LevyDriver.jointIntegral hW hN G' K' ω := by
      filter_upwards [hrep, hG'K'] with ω h1 h2
      rw [h1, h2]
    refine ⟨fun s ω j => (G' j).toFun ω s, fun s ω e => K'.toFun ω s e, hG'p,
      fun ω s hs => funext fun j => (G' j).vanishing ω s hs, fun j => (G' j).energy_ne_top,
      hK'p, fun ω s e hs => K'.vanishing ω s e hs, K'.energy_ne_top, fun t ht => ?_⟩
    have hc := condExp_enlJoint_eq_jointIntegralProcess D h𝒢₀ hind₀ G' K' hrep' ht.2
    filter_upwards [hc, hM.condExp_ae_eq ht.2, hM.condExp_ae_eq (ht.1.trans ht.2)] with ω h1 h2 h3
    rw [← h2, h1, h3, add_assoc]
    rfl
  · intro Z Z' U U' ⟨hZ, hZv, hZe, hU, hUv, hUe, hrep⟩ ⟨hZ', hZv', hZe', hU', hUv', hUe', hrep'⟩
    let G : ∀ _ : Fin d, LevyStochCalc.Brownian.Ito.HorizonIntegrand P ℱ T := fun j =>
      ⟨fun ω s => Z s ω j, LevyStochCalc.Brownian.Ito.measurable_uncurry_of_predictable (hZ j),
        progressivelyMeasurable_of_predictable_of_vanish hZ hZv j,
        fun ω s hs => by simp only [hZv ω s hs, Pi.zero_apply], hZe j⟩
    let G' : ∀ _ : Fin d, LevyStochCalc.Brownian.Ito.HorizonIntegrand P ℱ T := fun j =>
      ⟨fun ω s => Z' s ω j, LevyStochCalc.Brownian.Ito.measurable_uncurry_of_predictable (hZ' j),
        progressivelyMeasurable_of_predictable_of_vanish hZ' hZv' j,
        fun ω s hs => by simp only [hZv' ω s hs, Pi.zero_apply], hZe' j⟩
    let K : LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T :=
      ⟨fun ω s e => U s ω e, hU.mono (LevyStochCalc.Probability.markedPredictableSigma_le _ ν)
        le_rfl, hU.markedProgressivelyMeasurable, fun ω s e hs => hUv ω s e hs, hUe⟩
    let K' : LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T :=
      ⟨fun ω s e => U' s ω e, hU'.mono (LevyStochCalc.Probability.markedPredictableSigma_le _ ν)
        le_rfl, hU'.markedProgressivelyMeasurable, fun ω s e hs => hUv' ω s e hs, hUe'⟩
    have hc : AEStronglyMeasurable[ℱ 0] (M 0) P := (hM.1 0).aestronglyMeasurable
    have heq : (fun ω => M 0 ω + LevyStochCalc.Driver.LevyDriver.jointIntegral hW hN G K ω)
        =ᵐ[P] fun ω => M 0 ω + LevyStochCalc.Driver.LevyDriver.jointIntegral hW hN G' K' ω := by
      filter_upwards [hrep T ⟨hT.le, le_rfl⟩, hrep' T ⟨hT.le, le_rfl⟩] with ω h1 h2
      have e1 : M 0 ω + LevyStochCalc.Driver.LevyDriver.jointIntegral hW hN G K ω = M T ω := by
        rw [h1, add_assoc]
        rfl
      have e2 : M 0 ω + LevyStochCalc.Driver.LevyDriver.jointIntegral hW hN G' K' ω = M T ω := by
        rw [h2, add_assoc]
        rfl
      rw [e1, e2]
    obtain ⟨-, hZ0, hU0⟩ := add_jointIntegral_unique_enlJoint D h𝒢₀ hind₀ hT hc hc heq
    exact ⟨hZ0, hU0⟩

end Dissertation.Acceptance.A
