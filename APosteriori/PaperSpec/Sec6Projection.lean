/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellPythagoras
import APosteriori.ContError
import APosteriori.PaperSpec.Sec4

/-!
# Definition 5.2 of the a-posteriori paper: the cell projection

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The grid-sampled
tuple is a definition; that its cell averages are the `L²`-projections onto the `ℱ_{tᵢ}`-measurable
constants, which Definition 5.2 asserts, is a statement.

## Main definitions

* `APosteriori.PaperSpec.def_reg_projection` — the conditional cell average is the unique adapted
  `L²` minimiser.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Definition 5.2: the conditional cell average is the unique adapted L² minimiser.
The Pythagoras identity supplies both optimality and uniqueness for a nonzero cell length. -/
def def_reg_projection : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ mΩ) {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (V : Ω → ℝ → H) (a b : ℝ),
    a < b → StronglyMeasurable (Function.uncurry V) →
    (∫⁻ ω, ∫⁻ t in Set.Icc a b, ‖V ω t‖ₑ ^ 2 ∂volume ∂P) < ⊤ →
    StronglyMeasurable[ℱ a] (cellAvg ℱ P V a b) ∧ MemLp (cellAvg ℱ P V a b) 2 P ∧
    ∀ A : Ω → H, AEStronglyMeasurable[ℱ a] A P → MemLp A 2 P →
    let err := fun Z : Ω → H => ∫⁻ ω, ∫⁻ t in Set.Icc a b, ‖Z ω - V ω t‖ₑ ^ 2 ∂volume ∂P
    err A = ENNReal.ofReal (b-a) * (∫⁻ ω, ‖A ω - cellAvg ℱ P V a b ω‖ₑ ^ 2 ∂P) +
      err (cellAvg ℱ P V a b) ∧
    err (cellAvg ℱ P V a b) ≤ err A ∧
    (err A = err (cellAvg ℱ P V a b) ↔ A =ᵐ[P] cellAvg ℱ P V a b)

end APosteriori.PaperSpec
