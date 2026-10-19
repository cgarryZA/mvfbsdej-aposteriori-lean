/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8Riccati
import Dissertation.Aposteriori.MModeAffine
import Dissertation.PaperSpec.B.Sec4

/-!
# The orthogonal-martingale perturbation of §8.1.1

The candidate retains the exact forward/backward states and both integrands. Its M channel
remains an admissible martingale, as required by the paper's candidate class.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace Dissertation.PaperSpec.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.Enlarged Dissertation.Aposteriori
  Dissertation.Aposteriori.Spec Dissertation.CoupledFBSDEJ Dissertation.Law

universe u v w

/-- §8.1.1: the affine benchmark's exact orthogonal martingale vanishes. -/
def sec8_affine_M_zero : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N)
      (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    0 ≤ β₁ → 0 ≤ β₂ → Θπ.IsScheme → Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    ∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0

/-- §8.1.1: an M-only perturbation has equal estimator and error, equal to its M energy. -/
def sec8_Mmode : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N) (C : Coeffs ν n m d)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θπ.IsScheme → Θπ.Follows C T →
    (∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0) →
    (∀ a, Θ.X a = (Θπ.fwd a).X) → (∀ c, Θ.Y c = (Θπ.bwd c).Y) →
    (∀ c, Θ.Z c = (Θπ.bwd c).Z) →
    Θ.Dpi Θπ.cand = (∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P) ∧
    Θ.Epi C T (fun a => (Θπ.fwd a).X 0) = (∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P)

/-- §8.1.1: every reliability constant valid for all candidates is at least one. -/
def sec8_reliability_ge_one : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    0 < d → ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N) (C : Coeffs ν n m d)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) (K : ℝ),
    Θπ.IsScheme → Θπ.Follows C T →
    (∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      Θ.Dpi Θπ.cand ≤ K * Θ.Epi C T (fun a => (Θπ.fwd a).X 0)) → 1 ≤ K

end Dissertation.PaperSpec.B
