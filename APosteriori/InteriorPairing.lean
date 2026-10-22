/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.RedefineInvariant
import APosteriori.Spec.Rem32YAbsY
import APosteriori.BenchmarkInstances

/-!
# The printed integrand of the interior inequality

The printed integrand of the interior inequality of Assumption 2.5 is the interior pairing of the
channel differences, for any mark measure.

## Main statements

* `pairing27_eq_interiorPairing` — the printed integrand is `interiorPairing` of `diagDiff`.
-/

open MeasureTheory
open scoped Matrix

namespace APosteriori
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness
        APosteriori.WellPosedness MVFBSDEJ.Law APosteriori.Law

/-- The printed integrand of the interior inequality of Assumption 2.5 is the pairing of the channel
differences, for any mark measure. -/
theorem pairing27_eq_interiorPairing {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {n m d : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d) (t : ℝ)
    (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    pairing27 G C t θ θ' μ μ'
      = interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' μ μ') := by
  have hU : inner ℝ (C.h t θ μ - C.h t θ' μ')
        (ContinuousLinearMap.adjoint (GU G ν) (θ.2.2.2 - θ'.2.2.2))
      = ∫ e, inner ℝ (C.h t θ μ e - C.h t θ' μ' e) (GX Gᵀ (θ.2.2.2 e - θ'.2.2.2 e)) ∂ν := by
    rw [adjoint_GU, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (C.h t θ μ) (C.h t θ' μ'),
      coeFn_GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2), Lp.coeFn_sub θ.2.2.2 θ'.2.2.2] with e h1 h2 h3
    rw [h1, h2, h3, Pi.sub_apply, Pi.sub_apply]
  unfold pairing27 interiorPairing
  simp only [diagDiff]
  rw [adjoint_GX, adjoint_GZ, hU]

end APosteriori
