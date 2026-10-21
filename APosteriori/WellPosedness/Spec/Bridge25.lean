/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Spec.Bridge23
import MVFBSDEJ.WellPosedness.Robustness.Margin
import APosteriori.NodewiseRegular
import MVFBSDEJ.WellPosedness.Spec.Bridge25

/-!
# Assumption 2.5 in the forms the proofs consume: further results

Results on the objects of `MVFBSDEJ.WellPosedness.Spec.Bridge25` that this paper uses.

## Main statements

* `Spec.assumption25_iff` — a further result.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.WellPosedness.Spec
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}

/-! ### The printed integrand and the right-hand side of (2.7) -/

section Consumed

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

namespace Assumption25
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
        MVFBSDEJ.WellPosedness.Spec.Assumption25 APosteriori.WellPosedness.Spec.Assumption25

end Assumption25

end Consumed

/-! ### From the consumed form to the printed assumption -/

section Printed

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

theorem assumption25_iff (hJ : JointBorel T C) (h23 : Assumption23 ℱ P T L C) :
    Assumption25 ℱ P T G α β₁ β₂ C
      ↔ DiagonalMonotone ℱ P T G β₁ β₂ C ∧ TerminalMonotone ℱ P T G α C.g
        ∧ Constants n m α β₁ β₂ :=
  ⟨fun h => ⟨h.diagonalMonotone, h.terminalMonotone, h.constants⟩,
    fun h => Assumption25.of_monotone hJ h23 h.2.2 h.1 h.2.1⟩

end Printed

end APosteriori.WellPosedness.Spec
