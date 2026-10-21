/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Robustness.LawPerturb
import MVFBSDEJ.WellPosedness.Existence.AffineExample
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Moments.Variance
import MVFBSDEJ.WellPosedness.System.HilbertLipschitz
import Mathlib.MeasureTheory.Measure.Support
import MVFBSDEJ.WellPosedness.Remarks.Pointwise
import APosteriori.WellPosedness.System.Tuple
import APosteriori.WellPosedness.Stability.Sub
import APosteriori.Law.Triangle

/-!
# Pointwise `G`-monotonicity and the integrability of the interior pairing: further results

Results on the objects of `MVFBSDEJ.WellPosedness.Remarks.Pointwise` that this paper uses.

## Main statements

* `System.tupleNorm_le_four_mul_norm` — the sum of the channel norms is at most four times the
  maximum norm of the tuple space.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law
open scoped ENNReal

namespace APosteriori.WellPosedness.System
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

section Integrable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ Θ' : Ω → TupleH ν n m d}

end Integrable

/-! ### Measurable sections of cut-off coefficients -/

section Implication

variable {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The sum of the channel norms is at most four times the maximum norm of the tuple space. -/
theorem tupleNorm_le_four_mul_norm (θ : TupleH ν n m d) : tupleNorm θ ≤ 4 * ‖θ‖ := by
  have h1 : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
  have h2 : ‖θ.2.1‖ ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
  have h3 : ‖θ.2.2.1‖ ≤ ‖θ‖ := ((norm_fst_le θ.2.2).trans (norm_snd_le θ.2)).trans (norm_snd_le θ)
  have h4 : ‖θ.2.2.2‖ ≤ ‖θ‖ := ((norm_snd_le θ.2.2).trans (norm_snd_le θ.2)).trans (norm_snd_le θ)
  unfold tupleNorm
  linarith

end Implication

/-! ### Example 5.1(i) -/

section Examples

end Examples

end APosteriori.WellPosedness.System
