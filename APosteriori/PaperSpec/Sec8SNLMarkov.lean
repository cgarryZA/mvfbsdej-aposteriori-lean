/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSNL
import APosteriori.BenchmarkSNLValue
import APosteriori.EnlGridDrivers

/-!
# §6.2.5 of the a-posteriori paper: the Markov form of the exact solution

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The setting is that
of `APosteriori.PaperSpec.sec8_sine_reference`: a Lévy driver with one Brownian coordinate and a
finite mark measure `ν`, the enlarged filtration with an independent initial σ-algebra, and the
grid drivers of `N ≥ 1` steps of size `τ = T / N > 0`.

## Main definitions

* `APosteriori.PaperSpec.sec8_snl_markov` — every exact discrete solution has `Yᵢ = vᵢ(Xᵢ)`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori
    APosteriori.CoupledFBSDEJ

universe u v w

/-- §6.2.5, the Markov form of the exact discrete solution ("The exact discrete solution is
Markov, `Y_i = v_i(X_i)`, `v_N = g`", with `v_i` determined by
`v_i(x) = H_i(x − τ tanh v_i(x)) + τ f(x)`). Over every Lévy driver with one Brownian coordinate
and a finite mark measure `ν` on the enlarged basis, on every grid of `N ≥ 1` steps of size
`τ = T / N > 0`, for all `σ₀, h₀` and every family `v_0, …, v_N` with `v_N = g` and
`v_i(x) = H[v_{i+1}](x − τ tanh v_i(x)) + τ f(x)`, `H` the one-step map at `λ = ν(E)`: every exact
discrete solution of the state-nonlinear benchmark has `Y_k = v_k(X_k)` almost surely at every
node `k`, whatever its initial value. -/
def sec8_snl_markov : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (σ₀ h₀ : ℝ) (vv : Fin (N + 1) → ℝ → ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    vv (Fin.last N) = snlF →
    (∀ (i : Fin N) (x : ℝ), vv i.castSucc x
      = snlH σ₀ h₀ (T / N) (ν.real Set.univ) (vv i.succ)
          (x - T / N * Real.tanh (vv i.castSucc x)) + T / N * snlF x) →
    Θ.IsScheme → Θ.Follows (snlCoeffs ν σ₀ h₀) T →
    ∀ k, (Θ.bwd 0).Y k =ᵐ[P] fun ω => vv k ((Θ.fwd 0).X k ω)

end APosteriori.PaperSpec
