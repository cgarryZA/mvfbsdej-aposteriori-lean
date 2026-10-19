/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec9SecondMoments
import Dissertation.Aposteriori.EnlGridDrivers

/-!
# The second moments of §9: proofs

## Main statements

* `Dissertation.Acceptance.B.sec9_second_moments` — the polarised isometry of one step, the
  energy of a sum of increments, and its invariance between drivers with the same step and node
  σ-algebras.
* `Dissertation.Acceptance.B.sec9_second_moments_hypotheses` — the grid drivers of a Lévy driver
  supply an instance.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.OneStep Dissertation.Aposteriori LevyStochCalc.Driver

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

/-- §9, the second moments of the increments. -/
theorem sec9_second_moments : PaperSpec.B.sec9_second_moments := by
  intro Ω mΩ P _ H _ _ _ N D D' hτ hℱ U V U' hU
  refine ⟨fun i => (D.step i).inner_I_I (U i) (V i), fun s => ⟨norm_sum_I_sq D U s, ?_⟩⟩
  rw [norm_sum_I_sq D U s, norm_sum_I_sq D' U' s, hτ]
  simp only [hU]

/-- **The hypotheses of §9's second moments hold.** Over a probability space carrying a Lévy
driver with `d = 1` and `ν = δ_∗`, the grid drivers of one step of length `1` exist; with `D' = D`
and `U' = U` they meet the hypotheses. -/
theorem sec9_second_moments_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : HGridDrivers P 1 (LevyL2Integrand 1 (Measure.dirac ()))), D.τ = 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 Unit (Measure.dirac ())
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hτ : 0 < (1 : ℝ) / (1 : ℕ) := by norm_num
  refine ⟨Ω, inferInstance, P, inferInstance, levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ 1, ?_⟩
  change (1 : ℝ) / ((1 : ℕ) : ℝ) = 1
  norm_num

end Dissertation.Acceptance.B
