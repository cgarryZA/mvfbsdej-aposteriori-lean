/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Law.Mixture
import Dissertation.WellPosedness.System.HilbertW2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Hilbert-norm distance of two Dirac masses

On the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`, the `W₂` distance `w2H` for the Hilbert
norm of `H` between two Dirac masses `δ_θ` and `δ_θ'` is the Hilbert norm `|θ − θ'|_H` of the
difference of their points.

## Main statements

* `w2H_dirac_dirac` — the Hilbert-norm distance of two Dirac masses.
-/

open MeasureTheory Dissertation.Law

namespace Dissertation.WellPosedness.System

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}

/-- The Hilbert-norm distance of two Dirac masses is the Hilbert norm of the difference of their
points. -/
theorem w2H_dirac_dirac (θ θ' : TupleH ν n m d) :
    w2H (P2.dirac θ) (P2.dirac θ') = ‖toL2 (θ - θ')‖ := by
  rw [w2H, P2.dirac, P2.dirac]
  simp only
  rw [Measure.map_dirac' measurable_toL2, Measure.map_dirac' measurable_toL2, toL2_sub]
  exact w2_dirac_dirac (toL2 θ) (toL2 θ')

end Dissertation.WellPosedness.System
