/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecStatPlugIn
import APosteriori.Benchmark
import APosteriori.NonlinearMean
import APosteriori.BenchmarkInventory

/-!
# Appendix C of the a-posteriori paper: the statistics of the solver benchmarks

Statement numbers refer to the a-posteriori paper at `aef0a71f`. The hypotheses of Corollary C.2
(`StatFactor`, and `σ`, `h` free of the law) for the coefficients of the solver studies of §6.2.

## Main definitions

* `APosteriori.PaperSpec.app_statbridge_benchmarks` — the law dependence of the linear,
  nonlinear-mean and inventory benchmarks factors through the nodewise means, by maps globally
  Lipschitz in them.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec APosteriori.CoupledFBSDEJ

universe v

/-- The paragraph after Corollary C.2 ("In the reported solver studies, the law dependence factors
through the nodewise mean of `X`, and additionally that of `Y` in the inventory driver; the
displayed coefficients are globally Lipschitz in these statistics"): the hypotheses of
Corollary C.2 on every grid. For the linear benchmark of §6.1.1 (`benchCoeffs`, at every mark
measure, coupling and parameters) and the benchmark with nonlinear mean dependence of §6.2.2
(`nonlinMeanCoeffs`, at every finite mark measure and `λ`), with the statistic `Sᵢ(μ) = m_X(μ)`
at every node and `S_N(ρ) = 𝔟(ρ)` at the terminal time, and for the scalar inventory benchmark of
§6.2.4 (`inventoryCoeffs` with `n = 1`, at every mark measure and parameters), with
`Sᵢ(μ) = (m_X(μ), m_Y(μ)) ∈ ℝ²` and `S_N(ρ) = 𝔟(ρ)`, there are maps `b̃, f̃, g̃` and constants
`K_b, K_f, K_g` such that on every grid `tᵢ = i T / N` the coefficients factor through the
statistics by `b̃, f̃, g̃`, Lipschitz in the statistic in the Euclidean norm with these constants
and measurable in the state, and `σ`, `h` take the same values under any two laws. -/
def app_statbridge_benchmarks : Prop :=
  (∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
      [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
      (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    ∃ (bt : ℝ → TupleH ν n m d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (ft : ℝ → TupleH ν n m d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (gt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (Kb Kf Kg : ℝ),
      (∀ (T : ℝ) (N : ℕ), StatFactor (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T N
        (fun _ μ => (tupleMean μ).1) barycentre bt ft gt Kb Kf Kg)
      ∧ ∀ (t : ℝ) (θ : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)),
        (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ μ
            = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ μ'
          ∧ (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ μ
            = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ μ')
  ∧ (∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
      [MeasurableSpace.CountablyGenerated E] (lam : ℝ),
    ∃ (bt : ℝ → TupleH ν 1 1 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ft : ℝ → TupleH ν 1 1 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Kb Kf Kg : ℝ),
      (∀ (T : ℝ) (N : ℕ), StatFactor (nonlinMeanCoeffs ν lam) T N
        (fun _ μ => (tupleMean μ).1) barycentre bt ft gt Kb Kf Kg)
      ∧ ∀ (t : ℝ) (θ : TupleH ν 1 1 1) (μ μ' : P2 (TupleH ν 1 1 1)),
        (nonlinMeanCoeffs ν lam).σ t θ μ = (nonlinMeanCoeffs ν lam).σ t θ μ'
          ∧ (nonlinMeanCoeffs ν lam).h t θ μ = (nonlinMeanCoeffs ν lam).h t θ μ')
  ∧ ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
      [MeasurableSpace.CountablyGenerated E] {d : ℕ} (κ abar R Q Qbar QT QbarT : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    ∃ (bt : ℝ → TupleH ν 1 1 d → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (ft : ℝ → TupleH ν 1 1 d → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (gt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Kb Kf Kg : ℝ),
      (∀ (T : ℝ) (N : ℕ), StatFactor (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T N
        (fun _ μ => WithLp.toLp 2 ![(tupleMean μ).1 0, (tupleMean μ).2.1 0]) barycentre
        bt ft gt Kb Kf Kg)
      ∧ ∀ (t : ℝ) (θ : TupleH ν 1 1 d) (μ μ' : P2 (TupleH ν 1 1 d)),
        (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).σ t θ μ
            = (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).σ t θ μ'
          ∧ (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).h t θ μ
            = (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).h t θ μ'

end APosteriori.PaperSpec
