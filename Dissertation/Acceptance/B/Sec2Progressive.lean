/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec2Progressive
import Dissertation.WellPosedness.Existence.CoeffPredictable

/-!
# Progressive and predictable coefficient processes, §2.4 of the a-posteriori paper: proofs

## Main statements

* `Dissertation.Acceptance.B.sec2_progressive` — Borel coefficients send progressive tuples to
  progressive drift, diffusion and driver processes, with a marked progressive representative of
  the jump coefficient.
* `Dissertation.Acceptance.B.sec2_predictable_jump` — along a predictable tuple and a Borel law
  flow, the `L²(ν)`-valued jump coefficient cut off to the horizon is predictable.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.Spec Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Existence

universe u v

/-- §2.4, Borel coefficients send progressive tuples to progressive coefficient processes. -/
theorem sec2_progressive : PaperSpec.B.sec2_progressive.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T C hJ
  exact hJ.coeffRegular ℱ P

/-- §2.4, the `L²(ν)`-valued jump coefficient along a predictable tuple and a Borel law flow is
predictable, cut off to the horizon. -/
theorem sec2_predictable_jump : PaperSpec.B.sec2_predictable_jump.{u, v} := by
  intro Ω mΩ ℱ E _ ν _ _ n m d T C Θ ρ hJ hΘ hρ
  exact hJ.predictable_jump hΘ hρ

end Dissertation.Acceptance.B
