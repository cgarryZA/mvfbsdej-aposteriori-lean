/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkInstances

/-!
# The true discrete error of two tuples

The true discrete error of a tuple against another is the sum
`max_k E|δX_k|² + max_k E|δY_k|² + ∑ᵢ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²` of the aggregates of the
stability estimate.

## Main statements

* `cand_Dpi_cand_eq` — `Dπ` of two tuples as the sum of the aggregates.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ APosteriori.Spec LevyStochCalc.Driver

/-- The true discrete error of a tuple against another,
`max_k E|δX_k|² + max_k E|δY_k|² + ∑ᵢ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|²`. -/
theorem cand_Dpi_cand_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} {HB HJ : Type*} [NormedAddCommGroup HB]
    [InnerProductSpace ℝ HB] [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ]
    {D : HGridDrivers μ N (WithLp 2 (HB × HJ))} {n m : ℕ} (Θ Θ' : HVecTuple D n m) :
    Θ.cand.Dpi Θ'.cand = Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ' := by
  rw [← HVecTuple.Dpi_apostOf]
  change Finset.univ.sup' Finset.univ_nonempty (Θ.eX Θ')
      + Finset.univ.sup' Finset.univ_nonempty (Θ.eY Θ')
      + (∑ i, D.τ * (Θ.eZ Θ' i + Θ.eU Θ' i)) + Θ.eMN Θ' = _
  simp only [HVecTuple.eZ_add_eU]
  rfl

end APosteriori
