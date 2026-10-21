/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecDpiTuple
import APosteriori.NonlinearMean
import LevyStochCalc.Driver.GaussianInitial

/-!
# Coordinates of the state mean

The coordinate of the state mean of the law of a square-integrable tuple is the mean of the
coordinate.

## Main statements

* `fst_tupleMean_lawP2_apply` — `(m_X(Law Θ))_a = 𝔼 X_a`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec APosteriori.Spec APosteriori.CoupledFBSDEJ MVFBSDEJ.Law
        APosteriori.Law LevyStochCalc.Driver

/-- The coordinate of the state mean of the law of a square-integrable tuple is the mean of the
coordinate. -/
theorem fst_tupleMean_lawP2_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {Θ : Ω → TupleH ν n m d}
    (hΘ : MemLp Θ 2 P) (a : Fin n) :
    (tupleMean (lawP2 P Θ)).1 a = ∫ ω, (Θ ω).1 a ∂P := by
  have h := hΘ.integrable one_le_two
  rw [tupleMean_lawP2 hΘ, fst_integral h]
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm h.fst
  simpa using hc.symm

end APosteriori
