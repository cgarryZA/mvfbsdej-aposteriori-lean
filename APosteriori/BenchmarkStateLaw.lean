/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Benchmark
import APosteriori.StateLaw

/-!
# The linear benchmark as a state-law system

The state mean of a law `μ` on the tuple space is the barycentre of its `X`-marginal,
`m_X(μ) = 𝔟(μ^X)`, so the coefficients of the linear benchmark of §8.1.1 are the lift
`ofStateLaw` of the state-law coefficients

`b = ā G⁺G 𝔟(ρ) − β₁ Gᵀ y`, `σ = σ₀ − β₁ G_Zᵀ z`, `h = h₀ − β₁ G_Uᵀ u`,
`f = β₂ G x + c̄ G 𝔟(ρ)`, `g(x, ρ) = G x + Ḡ G 𝔟(ρ)`,

which read the state law `ρ` only through its barycentre.

## Main statements

* `fst_tupleMean_eq_barycentre_margX` — `m_X(μ) = 𝔟(μ^X)`.
* `benchCoeffs_eq_ofStateLaw` — the benchmark is the lift of its state-law coefficients.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}

/-- **The state mean of a law is the barycentre of its `X`-marginal**: `m_X(μ) = 𝔟(μ^X)`. -/
theorem fst_tupleMean_eq_barycentre_margX (μ : P2 (TupleH ν n m d)) :
    (tupleMean μ).1 = barycentre (margX μ) := by
  rw [tupleMean, fst_integral μ.integrable_id, barycentre, margX_law,
    integral_map (f := fun x : EuclideanSpace ℝ (Fin n) => x) measurable_projXH.aemeasurable
      aestronglyMeasurable_id]
  rfl

variable (ν) (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)

/-- **The linear benchmark is a state-law system**: its coefficients are the lift `ofStateLaw` of
the state-law coefficients that read the state law `ρ` through its barycentre `𝔟(ρ)`. -/
theorem benchCoeffs_eq_ofStateLaw :
    benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ =
      ofStateLaw
        (fun _ θ ρ => abar • kerPerpProj G (barycentre ρ)
          - β₁ • ContinuousLinearMap.adjoint (GX G) θ.2.1)
        (fun _ θ _ => σ₀ - β₁ • ContinuousLinearMap.adjoint (GZ G) θ.2.2.1)
        (fun _ θ _ => h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) θ.2.2.2)
        (fun _ θ ρ => β₂ • GX G θ.1 + cbar • GX G (barycentre ρ))
        (fun x ρ => GX G x + Gbar • GX G (barycentre ρ)) := by
  simp only [benchCoeffs, ofStateLaw, fst_tupleMean_eq_barycentre_margX]

end APosteriori
