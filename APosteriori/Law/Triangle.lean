/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import MVFBSDEJ.Law.Gluing
import MVFBSDEJ.Law.P2
import MVFBSDEJ.Law.Triangle

/-!
# The triangle inequality for the 2-Wasserstein distance: further results

Results on the objects of `MVFBSDEJ.Law.Triangle` that this paper uses.

## Main statements

* `Law.w2P_dirac_dirac` — the 2-Wasserstein distance between two Dirac masses is the distance
  between their points.
-/

namespace APosteriori.Law
open MVFBSDEJ APosteriori MVFBSDEJ.Law APosteriori.Law

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Infima and real powers in `ℝ≥0∞` -/

section ENNRealAux

end ENNRealAux

/-! ### Minkowski's inequality for the three-point cost -/

section Minkowski

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

end Minkowski

/-! ### The triangle inequality -/

section Triangle

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

end Triangle

/-! ### The distance of two Dirac masses -/

section Dirac

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSingletonClass E]

omit [CompleteSpace E] in
/-- The 2-Wasserstein distance between two Dirac masses is the distance between their points. -/
theorem w2P_dirac_dirac (a b : E) : w2P (P2.dirac a) (P2.dirac b) = ‖a - b‖ := by
  have h : w2sq (Measure.dirac a) (Measure.dirac b) = ENNReal.ofReal (‖a - b‖ ^ 2) := by
    rw [w2sq_dirac, lintegral_dirac]
  rw [w2P, P2.dirac, P2.dirac, w2]
  simp only
  rw [h, ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (norm_nonneg _)]

end Dirac

end APosteriori.Law
