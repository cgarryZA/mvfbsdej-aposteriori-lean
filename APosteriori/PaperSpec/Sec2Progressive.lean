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

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The coefficients are
deterministic Borel maps, and the jump coefficient evaluated along `(Θ⁻_s, μ⁻_s)` is a predictable
`L²(ν)`-valued process: `Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s)` is predictable, and the coefficient
along a predictable tuple and a Borel law flow is.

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
predictable on the horizon, and the tuple `Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s)` of adapted càdlàg
`X, Y` and predictable integrands `Z, U` of finite energy is predictable. -/
def sec2_predictable_jump : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ),
    (∀ (T : ℝ) (C : Coeffs ν n m d) (Θ : Ω → ℝ → TupleH ν n m d) (ρ : ℝ → TupleP2WH ν n m d),
      JointBorel T C → LevyStochCalc.Probability.Predictable ℱ Θ → Measurable ρ →
      LevyStochCalc.Probability.Predictable ℱ (fun ω s =>
        (Set.Icc (0 : ℝ) T).indicator (fun t => C.h t (Θ ω t) (ρ t).toP2) s)) ∧
    ∀ (P : Measure Ω) (T : ℝ) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
      CadlagPredTuple ℱ P ν T X Y Z U →
      LevyStochCalc.Probability.Predictable ℱ
        (fun ω s => tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s ω)

end APosteriori.PaperSpec
