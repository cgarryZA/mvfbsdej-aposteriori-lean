/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec9SecondMoments
import Dissertation.Aposteriori.GridIncrementMoments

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
