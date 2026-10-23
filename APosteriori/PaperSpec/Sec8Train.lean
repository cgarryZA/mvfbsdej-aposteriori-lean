/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TrainingBatch

/-!
# §6.2.1 of the a-posteriori paper: the training-loss bound

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. A training batch of
`B ≥ 1` particles on the uniform grid of `N ≥ 1` steps of size `τ = T / N` (`TrainBatch`) reads
the McKean–Vlasov terms at the same-batch empirical laws: the tuple law `μ̂ᵢ` of the batch at
each interior node and the terminal law `ρ̂_N` of its forward states. The per-step defects `ρᵢ`,
the terminal mismatches, the training loss `𝓛` and the estimator `Eπ^train` (Definition 3.7 with
the coefficients read at `μ̂ᵢ`, `ρ̂_N`) average over the particles; the expectations are
`[0, ∞]`-valued integrals against a measure `μ` on the sample space.

## Main definitions

* `APosteriori.PaperSpec.eq_training_backward_bound` — (6.1).
* `APosteriori.PaperSpec.sec8_training_bound` — `Eπ^train ≤ max(1, T) 𝓛`.
-/

open MeasureTheory
open scoped ENNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

universe u v

/-- (6.1): for every training batch with almost everywhere measurable defects and no orthogonal
martingale, at every node `i`, `E|Cʸᵢ|² ≤ N ∑ⱼ E|ρⱼ|²`, uniformly in `i`, and for `T > 0`,
`N ∑ⱼ E|ρⱼ|² = T ∑ⱼ τ⁻¹ E|ρⱼ|²`, the expectations averaged over the particles. -/
def eq_training_backward_bound : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] (B N n m d : ℕ) [NeZero B]
    [NeZero N] (T : ℝ) (𝔅 : TrainBatch Ω ν B N n m d) (C : Coeffs ν n m d) (μ : Measure Ω),
    (∀ b j c, AEMeasurable (𝔅.defect C T b j c) μ) →
    ∀ i : Fin N,
      (B : ℝ≥0∞)⁻¹ * ∑ b, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.resY C T b i c ω ^ 2) ∂μ
        ≤ ENNReal.ofReal N
          * ((B : ℝ≥0∞)⁻¹ * ∑ b, ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.defect C T b j c ω ^ 2) ∂μ)
      ∧ (0 < T → ENNReal.ofReal N
          * ((B : ℝ≥0∞)⁻¹ * ∑ b, ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.defect C T b j c ω ^ 2) ∂μ)
        = ENNReal.ofReal T * ((ENNReal.ofReal (T / N))⁻¹
          * ((B : ℝ≥0∞)⁻¹ * ∑ b, ∑ j, ∑ c, ∫⁻ ω, ENNReal.ofReal (𝔅.defect C T b j c ω ^ 2) ∂μ)))

/-- §6.2.1, the training-loss bound: for a forward-simulated training batch with no orthogonal
martingale and almost everywhere measurable defects, on the grid `τ = T / N`, `T > 0`,
`Eπ^train ≤ max(1, T) 𝓛`. -/
def sec8_training_bound : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] (B N n m d : ℕ) [NeZero B]
    [NeZero N] (T : ℝ) (𝔅 : TrainBatch Ω ν B N n m d) (C : Coeffs ν n m d) (μ : Measure Ω)
    (ξ₀ : Fin B → Fin n → Ω → ℝ),
    0 < T → 𝔅.IsForwardSimulated C T ξ₀ → (∀ b j c, AEMeasurable (𝔅.defect C T b j c) μ) →
    𝔅.estimator C T μ ξ₀ ≤ ENNReal.ofReal (max 1 T) * 𝔅.loss C T μ

end APosteriori.PaperSpec
