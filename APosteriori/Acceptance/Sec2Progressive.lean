/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2Progressive
import MVFBSDEJ.WellPosedness.Existence.CoeffPredictable

/-!
# Progressive and predictable coefficient processes, §2.3 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec2_progressive` — Borel coefficients send progressive tuples to
  progressive drift, diffusion and driver processes, with a marked progressive representative of
  the jump coefficient.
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

/-- §2.3, Borel coefficients send progressive tuples to progressive coefficient processes. -/
theorem sec2_progressive : APosteriori.PaperSpec.sec2_progressive.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T C hJ
  exact hJ.coeffRegular ℱ P

/-- §2.3, the `L²(ν)`-valued jump coefficient along a predictable tuple and a Borel law flow is
predictable, cut off to the horizon. -/
theorem sec2_predictable_jump : APosteriori.PaperSpec.sec2_predictable_jump.{u, v} := by
  intro Ω mΩ ℱ E _ ν _ _ n m d T C Θ ρ hJ hΘ hρ
  exact hJ.predictable_jump hΘ hρ

end APosteriori.Acceptance
