/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Spec.Bridge22
import Dissertation.WellPosedness.Spec.Bridge25
import Dissertation.WellPosedness.Examples.MeanField
import Dissertation.WellPosedness.Robustness.JumpMargin
import Dissertation.WellPosedness.Examples.MeanFieldWP

/-!
# The barycentre of a Dirac mass

The barycentre `𝔟(δ_x)` of the Dirac mass at a point `x ∈ ℝⁿ` is `x`.

## Main statements

* `barycentre_dirac` — the barycentre of a Dirac mass is its point.
-/

open MeasureTheory Filter Dissertation.Law Matrix

namespace Dissertation.WellPosedness.Spec

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Existence

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E]

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-! ### Dirac masses -/

/-- The barycentre of a Dirac mass is its point. -/
theorem barycentre_dirac {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    barycentre (P2.dirac x) = x := by
  simp [barycentre, P2.dirac]

end Dissertation.WellPosedness.Spec
