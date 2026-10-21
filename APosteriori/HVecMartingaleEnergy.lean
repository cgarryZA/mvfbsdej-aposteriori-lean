/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecDefect
import APosteriori.CoupledFBSDEJ.HGridCoefficients
import APosteriori.CoupledFBSDEJ.HCellTemplate

/-!
# The martingale error energy between bare candidates

On every backward coordinate the martingale error energy `E (M_{c,k} − M'_{c,k})²` between two
bare candidates is nondecreasing along the grid, so it is largest at the terminal node.

## Main statements

* `HVecCand.integral_M_sub_sq_le` — the martingale error energy between two bare candidates is
  nondecreasing along the grid.
-/

open MeasureTheory ProbabilityTheory Filter APosteriori.OneStep MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecCand
open MVFBSDEJ APosteriori

section Completion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m K : ℕ}
  {D : HGridDrivers μ N H} {𝒞 : HCellSigma D}

/-- The martingale error energy between two bare candidates is nondecreasing along the grid:
`E (M_{c,k} − M'_{c,k})² ≤ E (M_{c,N} − M'_{c,N})²` on every backward coordinate. -/
theorem integral_M_sub_sq_le (Θ Θ' : HVecCand D n m) (c : Fin m) (k : Fin (N + 1)) :
    ∫ ω, (Θ.M c k ω - Θ'.M c k ω) ^ 2 ∂μ
      ≤ ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ := by
  have h := (Θ.toTuple.bwdTuple c).norm_dM_sq_le (Θ'.toTuple.bwdTuple c) k
  rw [HGridTuple.norm_dM_sq, HGridTuple.norm_dM_sq] at h
  exact h

end Completion

end HVecCand

end APosteriori.CoupledFBSDEJ
