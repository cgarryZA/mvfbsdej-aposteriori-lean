/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.FullRicRec
import LevyStochCalc.Poisson.CompensatedProfile
import Dissertation.Aposteriori.MarkProfileFeedback
import Dissertation.Aposteriori.InfMarkFeatures
import Dissertation.Aposteriori.Spec.FullTuple
import LevyStochCalc.Poisson.CompensatedProfileMoments
import Dissertation.Aposteriori.BenchmarkInstances

/-!
# The continuous mark measure

The measure `Λ de` on `[0, 1]` of the continuous-mark benchmark of §8.1.4 is finite.

## Main statements

* `isFiniteMeasure_smul_restrict_Icc` — `Λ de` on `[0, 1]` is a finite measure.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ LevyStochCalc.Driver

/-- The measure `Λ de` on `[0, 1]` is finite. -/
theorem isFiniteMeasure_smul_restrict_Icc (Λ : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal Λ • volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

end Dissertation.Aposteriori
