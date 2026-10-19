/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecBare
import Dissertation.OneStep.L2IncrementKW
import Dissertation.Aposteriori.EnlGridDrivers
import Dissertation.Aposteriori.Spec.Convention31
import Dissertation.Aposteriori.CutoffCompletion
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Second moments of sums of grid increments

Increments of the grid drivers at an earlier and a later step are orthogonal, so the energy of a
sum of increments over a set of steps is `τ` times the sum of the integrand energies.

## Main statements

* `inner_I_I_of_lt` — increments at different steps are orthogonal.
* `norm_sum_I_sq` — the energy of a sum of increments.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ Dissertation.OneStep LevyStochCalc.Driver

section Increments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} (D : HGridDrivers P N H)
  (U : ∀ i : Fin N, lpMeas H ℝ (D.ℱ i.castSucc) 2 P)

/-- Increments at an earlier and a later step are orthogonal. -/
theorem inner_I_I_of_lt {i j : Fin N} (hij : i < j) :
    inner ℝ ((D.step i).I (U i)) ((D.step j).I (U j)) = 0 := by
  have hle : D.ℱ i.succ ≤ D.ℱ j.castSucc := D.mono (Fin.succ_le_castSucc_iff.mpr hij)
  have hmem : (D.step i).I (U i) ∈ lpMeas ℝ ℝ (D.ℱ j.castSucc) 2 P :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp ((D.step i).mem_next (U i))).mono hle)
  exact (D.step j).inner_past (U j) ⟨_, hmem⟩

/-- The energy of a sum of increments over a set of steps is `τ` times the sum of the
integrand energies. -/
theorem norm_sum_I_sq (s : Finset (Fin N)) :
    ‖∑ i ∈ s, (D.step i).I (U i)‖ ^ 2 = D.τ * ∑ i ∈ s, ‖(U i : Lp H 2 P)‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have horth : ∑ j ∈ s, inner ℝ ((D.step a).I (U a)) ((D.step j).I (U j)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rcases lt_or_gt_of_ne (fun h : a = j => ha (h ▸ hj)) with h | h
        · exact inner_I_I_of_lt D U h
        · rw [real_inner_comm]
          exact inner_I_I_of_lt D U h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih, inner_sum, horth,
      (D.step a).norm_sq]
    have e : ‖U a‖ = ‖(U a : Lp H 2 P)‖ := rfl
    rw [e]
    ring

end Increments

end Dissertation.Aposteriori
