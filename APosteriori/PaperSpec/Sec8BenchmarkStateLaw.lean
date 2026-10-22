/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Benchmark
import APosteriori.StateLaw

/-!
# §6.1.1 of the a-posteriori paper: the linear benchmark is a state-law system

Statement and equation numbers refer to the a-posteriori paper at `0f005307`. The linear
benchmark (`benchCoeffs`) has the coefficients
`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h(e) = h₀ − β₁ Gᵀ U(e)`,
`f = β₂ G X + c̄ G 𝔼X`, `g = G X + Ḡ G 𝔼X`; the state-law case of §2.2 is the lift `ofStateLaw`,
which reads the interior law argument at its `X`-marginal.

## Main definitions

* `APosteriori.PaperSpec.sec8_benchmark_state_law` — the benchmark is the lift of state-law
  coefficients that read the state law only through its barycentre.
-/

open MeasureTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori MVFBSDEJ.Law
    APosteriori.Law

universe v

/-- §6.1.1, the state-law specialisation ("The mean field enters only through the state mean
`𝔼X ∈ ℝⁿ`, so this benchmark is the state-law specialisation of §2.2"): for every coupling
`G ∈ ℝ^{m×n}`, scalars `ā, c̄, Ḡ, β₁, β₂`, diffusion floor `σ₀` and jump floor `h₀`, the
coefficients of the linear benchmark are the lift `ofStateLaw` of the state-law coefficients
`b = ā G⁺G 𝔟(ρ) − β₁ Gᵀ y`, `σ = σ₀ − β₁ G_Zᵀ z`, `h = h₀ − β₁ G_Uᵀ u`,
`f = β₂ G x + c̄ G 𝔟(ρ)`, `g(x, ρ) = G x + Ḡ G 𝔟(ρ)`, which read the state law `ρ` only through
its barycentre `𝔟(ρ)`. -/
def sec8_benchmark_state_law : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ =
      ofStateLaw
        (fun _ θ ρ => abar • kerPerpProj G (barycentre ρ)
          - β₁ • ContinuousLinearMap.adjoint (GX G) θ.2.1)
        (fun _ θ _ => σ₀ - β₁ • ContinuousLinearMap.adjoint (GZ G) θ.2.2.1)
        (fun _ θ _ => h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) θ.2.2.2)
        (fun _ θ ρ => β₂ • GX G θ.1 + cbar • GX G (barycentre ρ))
        (fun x ρ => GX G x + Gbar • GX G (barycentre ρ))

end APosteriori.PaperSpec
