/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2Progressive
import MVFBSDEJ.WellPosedness.Existence.CoeffPredictable
import MVFBSDEJ.WellPosedness.System.LawFlowPredictable

/-!
# The predictable jump coefficient, §2.2 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec2_predictable_jump` — along a predictable tuple and a Borel law
  flow, the `L²(ν)`-valued jump coefficient cut off to the horizon is predictable.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence

universe u v

/-- §2.2, the `L²(ν)`-valued jump coefficient along a predictable tuple and a Borel law flow is
predictable, cut off to the horizon, and `Θ⁻` is predictable: its image in the tuple space with
the Hilbert norm is, and `ofL2` is continuous. -/
theorem sec2_predictable_jump : APosteriori.PaperSpec.sec2_predictable_jump.{u, v} := by
  intro Ω mΩ ℱ E _ ν _ _ n m d
  refine ⟨fun T C Θ ρ hJ hΘ hρ => hJ.predictable_jump hΘ hρ, fun P T X Y Z U hΘ => ?_⟩
  have h := hΘ.predictable_toL2_tupleAt_leftLim
  have hc : Continuous (ofL2 : TupleL2 _ _ _ _ → TupleH ν n m d) := by
    unfold ofL2
    fun_prop
  exact hc.comp_stronglyMeasurable h

end APosteriori.Acceptance
