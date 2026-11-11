/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8ExtraMean

/-!
# §6.1.1 of the a-posteriori paper, the coupling commutes with the mean: proofs

## Main statements

* `APosteriori.Acceptance.sec8_benchmark_mean_commute` — `G 𝔼X = 𝔼[G X]`, and
  `sec8_benchmark_mean_commute_hypotheses` — its hypothesis holds for a nonzero state.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

universe u

/-- §6.1.1, `G 𝔼X = 𝔼[GX]`. -/
theorem sec8_benchmark_mean_commute : APosteriori.PaperSpec.sec8_benchmark_mean_commute.{u} := by
  intro Ω _ P n m G X hX
  exact ((GX G).integral_comp_comm hX).symm

/-- **The hypothesis of `sec8_benchmark_mean_commute` holds for a nonzero state**: the constant
state `e₀ ∈ ℝ¹` is integrable under the Dirac probability on a point. -/
theorem sec8_benchmark_mean_commute_hypotheses :
    Integrable (fun _ : Unit => (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) (Measure.dirac ())
      ∧ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
  refine ⟨integrable_const _, ?_⟩
  simp

end APosteriori.Acceptance
