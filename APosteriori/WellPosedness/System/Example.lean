/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.CrossEval
import MVFBSDEJ.WellPosedness.System.Uniqueness
import MVFBSDEJ.WellPosedness.BrownianPoisson.Example
import MVFBSDEJ.WellPosedness.BrownianPoisson.LegIsometry
import LevyStochCalc.BSDEJ.CadlagLegs
import APosteriori.WellPosedness.System.Tuple
import APosteriori.WellPosedness.Stability.Sub
import APosteriori.WellPosedness.Stability.ForcingYoung

/-!
# The coupling operator of the identity matrix

The coupling operator `GX G : ℝⁿ → ℝᵐ`, `x ↦ G x`, of the identity matrix `G = I` is the
identity.

## Main statements

* `GX_one` — the coupling operator of the identity matrix is the identity.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.System
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

open LevyStochCalc LevyStochCalc.BSDEJ.Solves MVFBSDEJ.WellPosedness.BrownianPoisson
    MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability

universe u v w

/-! ### The identity coupling matrix -/

section Coefficients

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (n d : ℕ)

variable {ν n d}

/-- The coupling operator of the identity matrix is the identity. -/
theorem _root_.MVFBSDEJ.WellPosedness.System.GX_one : GX (1 : Matrix (Fin n) (Fin n) ℝ) =
    ContinuousLinearMap.id ℝ _ := by
  ext x : 1
  rw [← WithLp.toLp_ofLp 2 x, GX_toLp, Matrix.one_mulVec]
  rfl

end Coefficients

end APosteriori.WellPosedness.System
