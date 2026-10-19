/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecMartingaleEnergy

/-!
# The martingale term of the true discrete error as a maximum over the nodes

The martingale error energy `k ↦ ∑_c E (M_{c,k} − M'_{c,k})²` between two bare candidates is
nondecreasing along the grid, so its maximum over the nodes `0, …, N` is its value at the terminal
node. The term `E|δM_N|²` of the true discrete error `Dπ` is therefore `maxₖ E|δMₖ|²`, the
martingale term of the squared norm of the discrete solution space `𝒮_π`.

## Main statements

* `HVecCand.sup_M_sub_sq_eq_last` — `maxₖ ∑_c E|δM_{c,k}|² = ∑_c E|δM_{c,N}|²`.
* `HVecCand.Dpi_eq_sup_M` — `Dπ` with its martingale term written as the maximum over the nodes.
-/

open MeasureTheory

namespace Dissertation.CoupledFBSDEJ

namespace HVecCand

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

/-- **The true discrete error with the martingale term as a maximum over the nodes**:
`Dπ = maxₖ E|δXₖ|² + maxₖ E|δYₖ|² + ∑ᵢ τ ∑_c E‖δZ_{c,i}‖² + maxₖ E|δMₖ|²`. -/
theorem Dpi_eq_sup_M (Θ Θ' : HVecCand D n m) :
    Θ.Dpi Θ' = Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂μ)
      + Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂μ)
      + ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂μ
      + Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ c, ∫ ω, (Θ.M c k ω - Θ'.M c k ω) ^ 2 ∂μ) := by
  rw [sup_M_sub_sq_eq_last]
  rfl

end HVecCand

end Dissertation.CoupledFBSDEJ
