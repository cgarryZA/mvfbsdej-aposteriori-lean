/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecFollows
import Dissertation.Aposteriori.EnlGridDrivers
import Dissertation.Aposteriori.BenchmarkFullTuple

/-!
# §8.1.2 of the a-posteriori paper: the exact discrete reference of the full-tuple-law variant

Statement and equation numbers refer to the a-posteriori paper at `7bff188a`. The full-tuple-law
variant is the scalar system `n = m = d = 1`, `G = 1`, with `b = 𝔪(μ) − β₁ Y`, `σ = σ₀ − β₁ Z`,
`h = h₀ − β₁ U`, `f = β₂ X`, `g = X` and the statistic
`𝔪(μ) = λ_X 𝔼X + λ_Y 𝔼Y + λ_Z 𝔼Z + λ_U 𝔼∫_E U dν` (`correctedFullTupleCoeffs`), on the grid
drivers of the enlarged filtration over a finite Lévy measure.

## Main definitions

* `Dissertation.PaperSpec.B.sec8_fulllaw_reference` — the exact discrete solution has the affine
  form `Yᵢ = Aᵢ Xᵢ + Cᵢ` with the scalar Riccati recursion `A`, deterministic feedbacks, no
  martingale, and the printed mean and offset recursions.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.PaperSpec.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori

universe u v w

/-- §8.1.2, the exact discrete reference of the full-tuple-law variant. On the uniform grid
`τ = T / N`, for `β₁, β₂ ≥ 0`, let `A` satisfy the scalar Riccati recursion of the linear
benchmark, `A_N = 1`, `Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})`, and let `Θ` be an exact discrete
solution of the full-tuple-law variant. Then the denominators `1 + τ β₁ A_{i+1}` and
`1 + β₁ A_{i+1}` are at least `1`, and there is an offset `C` with `C_N = 0` such that, almost
surely, `Yₖ = Aₖ Xₖ + Cₖ` at every node, the integrands are the deterministic feedbacks
`Zᵢ = κ_{i+1} σ₀` and `Uᵢ(e) = κ_{i+1} h₀(e)` for `ν`-almost every mark, `κ = A / (1 + β₁ A)`,
the martingale vanishes, and with `x̄ₖ = 𝔼Xₖ` and
`𝔪ᵢ = λ_X x̄ᵢ + λ_Y (Aᵢ x̄ᵢ + Cᵢ) + λ_Z κ_{i+1} σ₀ + λ_U κ_{i+1} ∫_E h₀ dν`:

`x̄_{i+1} = x̄ᵢ + τ (𝔪ᵢ − β₁ (Aᵢ x̄ᵢ + Cᵢ))`,   `(1 + β₁ τ A_{i+1}) Cᵢ = C_{i+1} + τ A_{i+1} 𝔪ᵢ`. -/
def sec8_fulllaw_reference : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) (hτ : 0 < T / N)
    (β₁ β₂ lX lY lZ lU : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (A : Fin (N + 1) → ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    0 ≤ β₁ → 0 ≤ β₂ → A (Fin.last N) = 1 →
    (∀ i : Fin N, A i.castSucc = (A i.succ + T / N * β₂) / (1 + T / N * β₁ * A i.succ)) →
    Θ.IsScheme → Θ.Follows (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T →
    (∀ i : Fin N, 1 ≤ 1 + T / N * β₁ * A i.succ ∧ 1 ≤ 1 + β₁ * A i.succ)
    ∧ ∃ C : Fin (N + 1) → ℝ, C (Fin.last N) = 0
      ∧ (∀ k, (Θ.bwd 0).Y k =ᵐ[P] fun ω => A k * (Θ.fwd 0).X k ω + C k)
      ∧ (∀ i : Fin N, ∀ᵐ ω ∂P,
          ((Θ.bwd 0).Z i ω).fst 0 = A i.succ / (1 + β₁ * A i.succ) * σ₀ (0, 0)
          ∧ ∀ᵐ e ∂ν, ((Θ.bwd 0).Z i ω).snd e = A i.succ / (1 + β₁ * A i.succ) * h₀ e 0)
      ∧ (∀ k, (Θ.bwd 0).M k =ᵐ[P] 0)
      ∧ ∀ (x : Fin (N + 1) → ℝ), (∀ k, x k = ∫ ω, (Θ.fwd 0).X k ω ∂P) →
        ∀ (m : Fin N → ℝ), (∀ i, m i = lX * x i.castSucc
            + lY * (A i.castSucc * x i.castSucc + C i.castSucc)
            + lZ * (A i.succ / (1 + β₁ * A i.succ) * σ₀ (0, 0))
            + lU * (A i.succ / (1 + β₁ * A i.succ) * ∫ e, h₀ e 0 ∂ν)) →
        ∀ i : Fin N,
          x i.succ
            = x i.castSucc + T / N * (m i - β₁ * (A i.castSucc * x i.castSucc + C i.castSucc))
          ∧ (1 + β₁ * (T / N) * A i.succ) * C i.castSucc = C i.succ + T / N * A i.succ * m i

end Dissertation.PaperSpec.B
