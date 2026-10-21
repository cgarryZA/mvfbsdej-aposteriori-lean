/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecMartingaleEnergy

/-!
# The martingale term of the true discrete error as a maximum over the nodes

The martingale error energy `k ↦ ∑_c E (M_{c,k} − M'_{c,k})²` between two bare candidates is
nondecreasing along the grid, so its maximum over the nodes `0, …, N` is its value at the terminal
node. The term `E|δM_N|²` of the true discrete error `Dπ` is therefore `maxₖ E|δMₖ|²`, the
martingale term of the squared norm of the discrete solution space `𝒮_π`.

## Main statements

* `HVecCand.sup_M_sub_sq_eq_last` — `maxₖ ∑_c E|δM_{c,k}|² = ∑_c E|δM_{c,N}|²`.
-/

open MeasureTheory

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecCand
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ}
  {D : HGridDrivers μ N H}

/-- The maximum over the nodes of the martingale error energy between two bare candidates is its
value at the terminal node: `maxₖ ∑_c E|δM_{c,k}|² = ∑_c E|δM_{c,N}|²`. -/
theorem sup_M_sub_sq_eq_last (Θ Θ' : HVecCand D n m) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ c, ∫ ω, (Θ.M c k ω - Θ'.M c k ω) ^ 2 ∂μ)
      = ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ :=
  le_antisymm
    (Finset.sup'_le _ _ fun k _ =>
      Finset.sum_le_sum fun c _ => Θ.integral_M_sub_sq_le Θ' c k)
    (Finset.le_sup' (fun k => ∑ c, ∫ ω, (Θ.M c k ω - Θ'.M c k ω) ^ 2 ∂μ)
      (Finset.mem_univ (Fin.last N)))

end HVecCand

end APosteriori.CoupledFBSDEJ
