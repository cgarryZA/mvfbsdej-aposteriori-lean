/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.Spec.SineExamples
import Dissertation.Aposteriori.BenchmarkSineEnergy

/-!
# §9.1.5 of the a-posteriori paper: the conditional energy of the orthogonal martingale

Statement and equation numbers refer to the a-posteriori paper at `7bff188a`. The sine-terminal
benchmark of §8.1.3 (`sineCoeffs`) has `X_{i+1} = Xᵢ + σ₀ΔWᵢ + h₀ΔÑᵢ`, `f(x) = β₂x` and
`g(x) = ax + ε sin(kx)` (`ε` is the paper's `c_sin`); on the grid drivers of the enlarged
filtration the martingale increment of an exact discrete solution is `ΔM̄ᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)`
(`sineDMbar`), with `Ψᵢ₊₁ = φ(k)^{N − i − 1}`, `φ(k)` the one-step characteristic factor
(`sineStepChar`) and `Rᵢ` the one-step remainder (`sineCellRem`), independent of the state.

## Main definitions

* `Dissertation.PaperSpec.B.fig_mmart_conditional_energy` — the conditional energy of the
  martingale increment given the state has period `π/k` in the state, its closed form, and it
  takes two values exactly when `ε E[Rᵢ²] ≠ 0`.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.PaperSpec.B

open Dissertation.WellPosedness.Enlarged Dissertation.Aposteriori Dissertation.CoupledFBSDEJ

universe u v w

/-- Figure 4, the conditional energy of the orthogonal martingale of the sine-terminal benchmark
("Left: `vᵢ(x) = E[|ΔM^π_i|² | X^π_i = x]` ..., in closed form from the one-step characteristic
function of `σ₀ΔWᵢ + h₀ΔÑᵢ`. The nonlinear terminal datum produces an orthogonal component whose
conditional energy varies periodically with the state"). For the benchmark of §8.1.3 with
frequency `k ≠ 0` on the grid drivers of the enlarged filtration, every exact discrete solution
`Θ` and every step `i` satisfy, with `vᵢ(x)` the energy of the martingale increment `sineDMbar`
with the state frozen at `x`: `E[|ΔMᵢ|² | Xᵢ] = vᵢ(Xᵢ)` almost surely;
`vᵢ(x) = (ε²/2) (|Ψᵢ₊₁|² E|Rᵢ|² − ℜ(e^{2ikx} Ψᵢ₊₁² E[Rᵢ²]))`; `vᵢ(x + π/k) = vᵢ(x)`; and `vᵢ`
takes two different values if and only if `ε ≠ 0` and `E[Rᵢ²] ≠ 0`. -/
def fig_mmart_conditional_energy : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    ∀ (β₂ a ε k : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (N : ℕ) [NeZero N] (hτ : 0 < T / N)
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    k ≠ 0 → Θ.IsScheme → Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T →
    ∀ i : Fin N,
      let v : ℝ → ℝ := fun x => ∫ ω, sineDMbar D σ₀ h₀ ε k T (fun _ _ => x) i ω ^ 2 ∂P
      let Ψ : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))
      P[fun ω => ((Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω) ^ 2 |
          MeasurableSpace.comap ((Θ.fwd 0).X i.castSucc) inferInstance]
        =ᵐ[P] (fun ω => v ((Θ.fwd 0).X i.castSucc ω))
      ∧ (∀ x, v x = ε ^ 2 / 2 * (‖Ψ‖ ^ 2 * ∫ ω, ‖sineCellRem D σ₀ h₀ k (T / N) i ω‖ ^ 2 ∂P
          - (Complex.exp (Complex.I * ((2 * k * x : ℝ) : ℂ))
            * (Ψ ^ 2 * ∫ ω, sineCellRem D σ₀ h₀ k (T / N) i ω ^ 2 ∂P)).re))
      ∧ (∀ x, v (x + Real.pi / k) = v x)
      ∧ ((∃ x y, v x ≠ v y) ↔ ε ≠ 0 ∧ ∫ ω, sineCellRem D σ₀ h₀ k (T / N) i ω ^ 2 ∂P ≠ 0)

end Dissertation.PaperSpec.B
