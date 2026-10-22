/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Preamble
import APosteriori.RegState
import APosteriori.RegIntegrand
import MVFBSDEJ.WellPosedness.Examples.MeanField
import MVFBSDEJ.WellPosedness.Existence.AffineExample
import APosteriori.WellPosedness.Existence.GlobalEnl
import MVFBSDEJ.WellPosedness.System.PaperUniquenessInt
import LevyStochCalc.Driver.GaussianInitial
import APosteriori.WellPosedness.System.Example
import LevyStochCalc.Driver.Existence

/-!
# Lemma 5.3: the path-regularity modulus vanishes

Lemma 5.3 of the a-posteriori paper: for every solution `Θ = (X, Y, Z, U)` of the system (1.1)
in the class `𝒮`, under Assumptions 2.2–2.3,

`Reg(τ) → 0` as `τ → 0`,

on the uniform grid `τ = T / N`, `N → ∞`. The state part vanishes by the absolute continuity of
the integral of the energy density along the solution (`tendsto_regState`), the integrand part
by the convergence of the conditional cell averages in `L²` (`tendsto_regIntegrand`).

The statement holds for every solution in `ℍ²_weak` over a filtration for which the drivers are
Brownian and Poisson, which contains the solutions in `𝒮` and in `ℍ²`. Assumptions 2.2–2.3 enter
only through the measurability and the finite energies of the coefficient processes along the
solution, conditions of the solution predicate which the well-posedness paper derives from (2.5)
and Assumptions 2.2–2.3 (Remark 3.2); no rate of convergence is assumed.

## Main statements

* `tendsto_reg` — Lemma 5.3 for a solution in `ℍ²_weak`.
* `SolutionS.tendsto_reg` — Lemma 5.3 for a solution in `𝒮`, whose path-regularity modulus is
  finite on every grid.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {C : Coeffs ν n m d}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}

/-- **Lemma 5.3: the path-regularity modulus vanishes.** Let `(X, Y, Z, U)` be a solution of
(1.1) in `ℍ²_weak`, with coefficients `C`, over a filtration `ℱ` for which the drivers are
Brownian and Poisson, on the horizon `[0, T]`, `T > 0`. Then on the uniform grid with `N` steps,
`τ = T / N`,

`Reg(τ) = max_{i < N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t − X_{t_i}|² + 𝔼|Y_t − Y_{t_i}|²)`
`       + ∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²_{L²(ν)}) ds → 0`

as `N → ∞`. -/
theorem tendsto_reg (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T) :
    Tendsto (fun N => reg ℱ P ν T N X Y Z U) atTop (𝓝 0) := by
  have h0 := (tendsto_regState h hT).add (tendsto_regIntegrand h.toPaperWeakTuple hT)
  rw [add_zero] at h0
  exact h0

/-- **Lemma 5.3 for a solution in the class `𝒮`**: for `T > 0`, `Reg(T / N) → 0` as `N → ∞`, and
`Reg(T / N)` is finite for every `N`. -/
theorem SolutionS.tendsto_reg (h : SolutionS D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T) :
    Tendsto (fun N => reg ℱ P ν T N X Y Z U) atTop (𝓝 0)
      ∧ ∀ N, reg ℱ P ν T N X Y Z U < ⊤ :=
  ⟨APosteriori.tendsto_reg h.toPaperWeakSolution hT, fun _ =>
    reg_lt_top h.toPaperWeakTuple hT.le h.X_supE h.Y_supE⟩

end APosteriori
