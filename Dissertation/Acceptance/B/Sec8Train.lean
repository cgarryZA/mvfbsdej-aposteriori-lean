/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8Train
import Dissertation.Aposteriori.Benchmark

/-!
# §8.2.1 of the a-posteriori paper: proofs

## Main statements

* `Dissertation.Acceptance.B.eq_training_backward_bound` — (8.1).
* `Dissertation.Acceptance.B.sec8_training_bound` — `Eπ^train ≤ max(1, T) 𝓛`.
* `Dissertation.Acceptance.B.sec8_training_bound_hypotheses` — a forward-simulated batch of the
  linear benchmark.
-/

open MeasureTheory
open scoped ENNReal

namespace Dissertation.Acceptance.B

open Dissertation.Aposteriori Dissertation.WellPosedness.System Dissertation.Law

universe u v

/-- (8.1). -/
theorem eq_training_backward_bound : PaperSpec.B.eq_training_backward_bound.{u, v} := by
  intro Ω _ E _ ν _ _ B N n m d _ _ T 𝔅 C μ hρ i
  exact ⟨TrainBatch.backward_bound hρ i, fun hT => TrainBatch.natCast_mul_eq hT _⟩

/-- §8.2.1, the training-loss bound. -/
theorem sec8_training_bound : PaperSpec.B.sec8_training_bound.{u, v} := by
  intro Ω _ E _ ν _ _ B N n m d _ _ T 𝔅 C μ ξ₀ hT h hρ
  exact TrainBatch.estimator_le_loss hT h hρ

/-- The batch of one particle at the origin on one step, with zero integrands and zero realised
increments. -/
noncomputable def zeroBatch : TrainBatch PUnit (Measure.dirac (0 : ℝ)) 1 1 1 1 1 where
  X _ _ _ _ := 0
  Y _ _ _ _ := 0
  Z _ _ _ _ := 0
  incr _ _ _ _ := 0

/-- **The hypotheses of the training-loss bound hold at the linear benchmark.** For the linear
benchmark of §8.1.1 at `n = m = d = 1`, `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 0`,
`h₀ = 0`, with `ν = δ₀` on `ℝ` and `T = 1`, the batch of one particle at the origin with zero
integrands and zero realised increments is forward simulated from `0` (the benchmark drift
vanishes at the origin and at its empirical law), and its defects are almost everywhere
measurable for the Dirac mass of its sample. -/
theorem sec8_training_bound_hypotheses :
    (0 : ℝ) < 1
      ∧ zeroBatch.IsForwardSimulated (benchCoeffs (Measure.dirac (0 : ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1 0 0) 1 (fun _ _ _ => 0)
      ∧ ∀ b j c, AEMeasurable (zeroBatch.defect (benchCoeffs (Measure.dirac (0 : ℝ))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1 0 0) 1 b j c)
          (Measure.dirac PUnit.unit) := by
  refine ⟨one_pos, ⟨fun _ _ _ => rfl, fun b a i ω => ?_⟩,
    fun _ _ _ => TrainBatch.aemeasurable_dirac _ _⟩
  have h0 : (fun _ : Fin 1 => (0 : ℝ)) = 0 := rfl
  simp [zeroBatch, TrainBatch.drift, TrainBatch.lawHat, TrainBatch.nodeState, TrainBatch.xAt,
    P2.empirical, empiricalMeasure, tupleMean, benchCoeffs, h0]
  rw [integral_dirac' (fun θ => θ) _ stronglyMeasurable_id]
  simp

end Dissertation.Acceptance.B
