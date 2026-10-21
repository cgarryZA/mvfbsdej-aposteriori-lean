/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Spec.Bridge22
import MVFBSDEJ.WellPosedness.Spec.Bridge25
import MVFBSDEJ.WellPosedness.Examples.MeanField
import MVFBSDEJ.WellPosedness.Robustness.JumpMargin
import MVFBSDEJ.WellPosedness.Examples.MeanFieldWP
import MVFBSDEJ.WellPosedness.Spec.NotAssumption25
import APosteriori.WellPosedness.Existence.GlobalEnl
import APosteriori.NodewiseRegular

/-!
# The barycentre of a Dirac mass: further results

Results on the objects of `MVFBSDEJ.WellPosedness.Spec.NotAssumption25` that this paper uses.

## Main statements

* `Spec.barycentre_dirac` — the barycentre of a Dirac mass is its point.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.WellPosedness.Spec
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
    APosteriori.WellPosedness.Existence

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E]

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-! ### Dirac masses -/

/-- The barycentre of a Dirac mass is its point. -/
theorem barycentre_dirac {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    barycentre (P2.dirac x) = x := by
  simp [barycentre, P2.dirac]

end APosteriori.WellPosedness.Spec
