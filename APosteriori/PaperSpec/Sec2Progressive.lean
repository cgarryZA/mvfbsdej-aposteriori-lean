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
# §2.2 of the a-posteriori paper: the predictable jump coefficient

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. The coefficients are
deterministic Borel maps, and the jump coefficient evaluated along the predictable tuple
`(Θ⁻_s, μ⁻_s)` is a predictable `L²(ν)`-valued process.

## Main definitions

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

/-- §2.2, "evaluation along `(Θ⁻_s, μ⁻_s)` yields a predictable `L²(ν; ℝⁿ)`-valued process":
the `L²(ν)`-valued jump coefficient evaluated at a predictable tuple and a Borel law flow is
predictable on the horizon. -/
def sec2_predictable_jump : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (T : ℝ) (C : Coeffs ν n m d)
    (Θ : Ω → ℝ → TupleH ν n m d) (ρ : ℝ → TupleP2WH ν n m d),
    JointBorel T C → LevyStochCalc.Probability.Predictable ℱ Θ → Measurable ρ →
    LevyStochCalc.Probability.Predictable ℱ (fun ω s =>
      (Set.Icc (0 : ℝ) T).indicator (fun t => C.h t (Θ ω t) (ρ t).toP2) s)

end APosteriori.PaperSpec
