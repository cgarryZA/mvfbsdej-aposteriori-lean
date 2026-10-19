/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Examples.MeanField
import Dissertation.WellPosedness.Existence.AffineExample
import Dissertation.WellPosedness.Existence.GlobalEnl
import Dissertation.WellPosedness.System.PaperUniquenessInt
import LevyStochCalc.Driver.GaussianInitial

/-!
# The rank of the identity matrix

The identity matrix `1 ∈ ℝ^{n×n}` has rank `n = min(n, n)`, so the coupling matrix `G = 1` has
full rank.

## Main statements

* `rank_one_eq_min` — the identity matrix has full rank.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal

namespace Dissertation.WellPosedness.Existence

open Dissertation.WellPosedness.BrownianPoisson Dissertation.WellPosedness.Stability
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Enlarged LevyStochCalc
  LevyStochCalc.BSDEJ.Solves

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The identity matrix has full rank. -/
theorem rank_one_eq_min : (1 : Matrix (Fin n) (Fin n) ℝ).rank = min n n := by
  rw [Matrix.rank_one, Fintype.card_fin, min_self]

end Dissertation.WellPosedness.Existence
