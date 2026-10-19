/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecBare
import Dissertation.Aposteriori.EnlGridDrivers
import LevyStochCalc.Driver.GaussianInitial

/-!
# The candidate with a constant integrand

The bare candidate with zero states and martingales and a constant integrand `z`.

## Main definitions

* `constIntegrandCand` — the candidate.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ LevyStochCalc.Driver

/-- The candidate with zero states and martingales and the constant integrand `z`. -/
noncomputable def constIntegrandCand {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} (D : HGridDrivers μ N H) (n m : ℕ) (z : H) : HVecCand D n m where
  X _ _ _ := 0
  Y _ _ _ := 0
  Z _ _ _ := z
  M _ _ _ := 0
  memLp_X _ _ := memLp_const 0
  adapted_X _ _ := stronglyMeasurable_const
  memLp_Y _ _ := memLp_const 0
  adapted_Y _ _ := stronglyMeasurable_const
  memLp_Z _ _ := memLp_const z
  adapted_Z _ _ := stronglyMeasurable_const
  memLp_M _ _ := memLp_const 0
  adapted_M _ _ := stronglyMeasurable_const
  M_zero _ := Filter.EventuallyEq.rfl
  M_mart _ _ := by simp; rfl
  M_orth _ _ U := by simp

end Dissertation.Aposteriori
