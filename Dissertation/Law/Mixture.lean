/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Law.Assumptions
import Dissertation.Law.LipschitzFunctional
import Dissertation.Law.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Dissertation.Law.Triangle

/-!
# The 2-Wasserstein distance of two Dirac masses

The squared 2-Wasserstein distance of a law to a Dirac mass `δ_b` is its second moment about
`b`, so the 2-Wasserstein distance of two Dirac masses `δ_a` and `δ_b` is the distance
`‖a − b‖` of their points.

## Main statements

* `Dissertation.Law.w2_dirac_dirac`: the distance of two Dirac masses is that of their points.
-/

namespace Dissertation.Law

open MeasureTheory
open scoped ENNReal

/-! ### The distance of two Dirac masses -/

section Dirac

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The 2-Wasserstein distance of two Dirac masses is the distance of their points. -/
theorem w2_dirac_dirac (a b : E) : w2 (Measure.dirac a) (Measure.dirac b) = ‖a - b‖ := by
  have hm : Measurable fun x : E => ENNReal.ofReal (‖x - b‖ ^ 2) := by fun_prop
  rw [w2, w2sq_dirac, lintegral_dirac' _ hm, ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

end Dirac

end Dissertation.Law
