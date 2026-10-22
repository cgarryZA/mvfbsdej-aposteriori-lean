/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.Convention31
import APosteriori.LinearGenerator
import APosteriori.WellPosedness.Spec.NotAssumption23

/-!
# Remark 3.2, first paragraph, of the a-posteriori paper under the printed assumptions

**Remark 3.2, first paragraph.** Under the coefficient time-regularity of Assumption 5.4, the
interior conditions of Assumptions 2.3 and 2.5, imposed for almost every `t ∈ [0, T]`, hold at every
`t < T`, so in particular at the nodes of Convention 3.1. `nodeHyps_of_assumptions` states it with
the hypotheses of the paper: the joint Borel measurability of §2.2, Assumption 2.3 with a constant
`L`, Assumption 2.5 with `G, α, β₁, β₂` and Assumption 5.4, `CoeffTimeRegular`, for a horizon
`T > 0`. Its conclusion is `NodeHyps`, the form the discrete layer consumes, with the same constants
on every grid; `convention31_of_assumptions` is the printed Convention 3.1, through
`NodeHyps.convention31`.

## Main statements

* `nodeHyps_of_assumptions` — Remark 3.2, first paragraph, under the printed assumptions.
* `convention31_of_assumptions` — Remark 3.2, first paragraph, with the printed Convention 3.1 as
  conclusion.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L α β₁ β₂ t : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-! ### Remark 3.2, first paragraph -/

/-- **Remark 3.2, first paragraph, under the printed assumptions.** For a horizon `T > 0`, let the
coefficients satisfy the joint Borel measurability of §2.2, Assumption 2.3 with a constant `L`,
Assumption 2.5 with `G` and constants `α, β₁, β₂`, and Assumption 5.4. Then the interior conditions
of Assumptions 2.3 and 2.5 hold at the nodes `t_i`, `i < N`, of the uniform grid with any number `N`
of steps, in the form `NodeHyps`, with the same constants. -/
theorem nodeHyps_of_assumptions
    (hT : 0 < T) (hJ : JointBorel T C) (h23 : Assumption23 ℱ P T L C)
    (h25 : Assumption25 ℱ P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C) (N : ℕ) :
    NodeHyps ℱ P T N G L α β₁ β₂ C :=
  nodeHyps_of_coeffTimeRegular
    (hT := hT)
    (hB := (jointBorel_iff.mp hJ).1)
    (hreg := hreg)
    (hL := lipInterior_iff_diagonalLipschitzH.mp h23.interior)
    (hLT := lipTerminal_iff_terminalLipschitz.mp h23.terminal)
    (hM := h25.diagonalMonotone)
    (hMT := h25.terminalMonotone)
    (N := N)

/-- **Remark 3.2, first paragraph, with the printed Convention 3.1 as conclusion.** Under the
hypotheses of `nodeHyps_of_assumptions`, Convention 3.1 holds on the uniform grid with any number
`N` of steps, with the constants of Assumptions 2.3 and 2.5. -/
theorem convention31_of_assumptions (hT : 0 < T) (hJ : JointBorel T C)
    (h23 : Assumption23 ℱ P T L C) (h25 : Assumption25 ℱ P T G α β₁ β₂ C)
    (hreg : CoeffTimeRegular T C) (N : ℕ) : Convention31 ℱ P T N G L β₁ β₂ C :=
  (nodeHyps_of_assumptions hT hJ h23 h25 hreg N).convention31 hT.le hJ

end APosteriori.Spec
