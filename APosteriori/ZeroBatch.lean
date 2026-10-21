/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TrainingBatch
import APosteriori.Benchmark

/-!
# The zero training batch

The batch of one particle at the origin on one step, with zero integrands and zero realised
increments.

## Main definitions

* `zeroBatch` — the zero batch.
-/

open MeasureTheory
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.Law APosteriori.Law

/-- The batch of one particle at the origin on one step, with zero integrands and zero realised
increments. -/
noncomputable def zeroBatch : TrainBatch PUnit (Measure.dirac (0 : ℝ)) 1 1 1 1 1 where
  X _ _ _ _ := 0
  Y _ _ _ _ := 0
  Z _ _ _ _ := 0
  incr _ _ _ _ := 0

end APosteriori
