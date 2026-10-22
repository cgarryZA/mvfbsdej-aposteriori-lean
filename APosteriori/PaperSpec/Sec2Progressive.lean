/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2
import MVFBSDEJ.WellPosedness.Existence.CoeffBorel
import MVFBSDEJ.WellPosedness.Existence.CoeffBorelW2
import APosteriori.PaperSpec.Sec4

/-!
# §2.3 of the a-posteriori paper: measurability of the coefficient evaluations

Statement and equation numbers refer to the a-posteriori paper at `0f005307`. The coefficients are
deterministic Borel maps, so progressively measurable inputs and Borel law flows give progressively
measurable coefficient processes; the jump coefficient, evaluated at the predictable tuple, is
predictable as an `L²(ν)`-valued process.

## Main definitions

* `APosteriori.PaperSpec.sec2_progressive` — the progressive measurability of `b`, `σ` and `f`.
* `APosteriori.PaperSpec.sec2_predictable_jump` — the predictability of the jump coefficient.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §2: Borel coefficient maps send progressive tuples to progressive b, σ and f processes. -/
def sec2_progressive : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (n m d : ℕ) (T : ℝ) (C : Coeffs ν n m d),
    JointBorel T C → MVFBSDEJ.WellPosedness.Existence.CoeffRegular ℱ P T C

/-- §2: the L²-valued jump coefficient evaluated at a predictable tuple and Borel
law flow is predictable on the horizon. -/
def sec2_predictable_jump : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (T : ℝ) (C : Coeffs ν n m d)
    (Θ : Ω → ℝ → TupleH ν n m d) (ρ : ℝ → TupleP2WH ν n m d),
    JointBorel T C → LevyStochCalc.Probability.Predictable ℱ Θ → Measurable ρ →
    LevyStochCalc.Probability.Predictable ℱ (fun ω s =>
      (Set.Icc (0 : ℝ) T).indicator (fun t => C.h t (Θ ω t) (ρ t).toP2) s)

end APosteriori.PaperSpec
