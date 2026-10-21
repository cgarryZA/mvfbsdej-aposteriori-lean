/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridLinearBase
import APosteriori.CoupledFBSDEJ.GridExistence

/-!
# The integrand energy as a distance, with Hilbert-valued integrands

Let the integrands take values in a real inner product space `H`. The state space of discrete
existence by continuation (Lemma A.2) carries the square-integrable adapted `H`-valued integrands
at every step as elements of `L²(ℱᵢ; H)`, and the integrand energy `E‖δZᵢ‖²` of two grid tuples
is the squared distance of their integrands there.

## Main statements

* `HGridTuple.eδZ_eq_norm_Zv_sub_sq` — the integrand energy as a squared distance in `L²(ℱᵢ; H)`.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The state space of the continuation -/

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H}

/-- The integrand energy `E‖δZᵢ‖²` is the squared distance of the integrands in `L²(ℱᵢ; H)`. -/
theorem eδZ_eq_norm_Zv_sub_sq (Θ Θ' : HGridTuple D) (i : Fin N) :
    Θ.eδZ Θ' i = ‖Θ.Zv i - Θ'.Zv i‖ ^ 2 := by
  unfold Zv
  rw [← toLpMeas_sub, norm_toLpMeas_sq]
  rfl

end HGridTuple

end APosteriori.CoupledFBSDEJ
