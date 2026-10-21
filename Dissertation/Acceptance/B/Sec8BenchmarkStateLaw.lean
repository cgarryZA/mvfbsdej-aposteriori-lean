/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8BenchmarkStateLaw
import Dissertation.Aposteriori.BenchmarkStateLaw

/-!
# §8.1.1 of the a-posteriori paper: the linear benchmark is a state-law system, proof

## Main statements

* `Dissertation.Acceptance.B.sec8_benchmark_state_law` — the benchmark is the lift of state-law
  coefficients that read the state law only through its barycentre.
-/

open MeasureTheory

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.System Dissertation.Aposteriori Dissertation.Law

universe v

/-- §8.1.1, the state-law specialisation. -/
theorem sec8_benchmark_state_law : PaperSpec.B.sec8_benchmark_state_law.{v} := by
  intro E _ ν _ _ n m d G abar cbar Gbar β₁ β₂ σ₀ h₀
  exact benchCoeffs_eq_ofStateLaw ν G abar cbar Gbar β₁ β₂ σ₀ h₀

end Dissertation.Acceptance.B
