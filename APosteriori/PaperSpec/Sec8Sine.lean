/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.SineExamples
import APosteriori.BenchmarkSineEnergy
import APosteriori.PaperSpec.Sec4

/-!
# §6.1.3 of the a-posteriori paper: the sine-terminal benchmark

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`, which prints the
data `a = 1`, `c_sin = 0.3`, `k = 2`, `σ₀ = 0.4`, `h₀ = 0.3`, `ν(E) = 1`, `X₀ ∼ N(0.3, 0.5²)` and
the constants `α = 0.4`, `β₁ = 0`, `β₂ = 0.5`. The general statements hold under their
hypotheses: the monotonicity for `ε ≥ 0`, `k ≥ 0`, `a − εk > 0` and `β₂ > 0`, and the nonzero
martingale under nondegenerate noise (`ε ≠ 0`, `k ≠ 0`, and `σ₀ ≠ 0` or `sin(k h₀) ≠ 0` on a set
of positive `ν`-measure), which the printed data meet. The coefficient `c_sin` of the terminal
datum `g(x) = ax + c_sin sin(kx)` is written `ε` here.

## Main definitions

* `APosteriori.PaperSpec.sec8_sine_monotonicity` — the positive terminal slope gives
  `α = a − εk` and `β₁ = 0`.
* `APosteriori.PaperSpec.sec8_sine_reference` — the exact nonlinear discrete reference.
* `APosteriori.PaperSpec.sec8_sine_nonzero_M` — its orthogonal martingale is nonzero on every
  grid.
* `APosteriori.PaperSpec.sec8_sine_printed_data` — at the printed data, the arithmetic checks
  and two of the three general statements, the monotonicity with Assumption 2.5 and the nonzero
  martingale.
* `APosteriori.PaperSpec.sec8_sine_M_mass` — §7.1.1, the energy `E|M^π_N|²` of the martingale at
  the printed data on the grid `N = 80`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §6.1.3: the positive terminal slope gives α = a − εk, β₁ = 0. -/
def sec8_sine_monotonicity : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (T β₂ a ε k : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    0 ≤ ε → 0 ≤ k → 0 < a - ε*k → 0 < β₂ →
    (∀ x : ℝ, a - ε*k ≤ a + ε*k * Real.cos (k*x)) ∧
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - ε*k) 0 β₂
      (sineCoeffs ν β₂ a ε k σ₀ h₀)

/-- §6.1.3, the exact nonlinear discrete reference: every exact discrete solution of the
sine-terminal benchmark has the printed closed form `Ȳ` of its value process, and the integrand
pair and martingale increments `Z̄, Ū, ΔM̄` that the passage evaluates through Lemma 3.4 without
printing them. -/
def sec8_sine_reference : Prop :=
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
    Θ.IsScheme → Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T →
    (∀ j, (Θ.bwd 0).Y j =ᵐ[P] sineYbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X j) ∧
    (∀ i, (Θ.bwd 0).Z i =ᵐ[P] sineZbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X i) ∧
    (∀ i : Fin N, (fun ω => (Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω)
      =ᵐ[P] sineDMbar D σ₀ h₀ ε k T (Θ.fwd 0).X i)

/-- §6.1.3: the nonlinear reference itself has a nonzero martingale on every grid,
including a single step and arbitrary initial data, under nondegenerate noise. -/
def sec8_sine_nonzero_M : Prop :=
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
    ε ≠ 0 → k ≠ 0 →
    (σ₀ (0, 0) ≠ 0 ∨ ¬ ∀ᵐ e ∂ν, Real.sin (k * h₀ e 0) = 0) →
    Θ.IsScheme → Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T →
    0 < ∫ ω, (Θ.bwd 0).M (Fin.last N) ω ^ 2 ∂P

/-- §6.1.3 at the printed data ("The data differ from Table 1: `a = 1, c_sin = 0.3, k = 2,
σ₀ = 0.4, h₀ = 0.3, ν(E) = 1, X₀ ∼ N(0.3, 0.5²)`. In particular `c_sin k ≠ 0` and `σ₀ ≠ 0`, so the
one-step noise is nondegenerate"; "`g′(x) = a + c_sin k cos(kx) ≥ a − c_sin k = 0.4 > 0`, the
terminal monotonicity condition holds with `α = 0.4`. We take `β₁ = 0` and `β₂ = 0.5`"; "its
Kunita–Watanabe remainder `M^π` is nonzero"). Let `a = 1`, `ε = 3/10`, `k = 2`, `β₂ = 1/2`,
`T = 1`, `σ₀` the `1 × 1` matrix `2/5`, `ν = δ_{e₀}` a single mark (`ν(E) = 1`) and `h₀` the
constant `3/10`. Then `εk ≠ 0`, `σ₀ ≠ 0` and `a − εk = 2/5 > 0`; on every filtered probability
space `g′(x) ≥ 2/5` for all `x` and the sine-terminal coefficients satisfy Assumption 2.5 with
`α = 2/5`, `β₁ = 0` and `β₂ = 1/2`; and over every Lévy driver with `d = 1` and mark measure `ν`
on the enlarged basis, on every grid of `N ≥ 1` steps, every exact discrete solution has
`E|M_N|² > 0`, for every initial datum, the printed `N(0.3, 0.5²)` among them. -/
def sec8_sine_printed_data : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] (e₀ : E),
    let σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1) :=
      EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5)
    let h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac e₀) :=
      Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) (3 / 10))
    ((3 / 10 : ℝ) * 2 ≠ 0 ∧ σ₀ (0, 0) ≠ 0 ∧ (1 : ℝ) - 3 / 10 * 2 = 2 / 5 ∧ (0 : ℝ) < 2 / 5)
    ∧ (∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ) (P : Measure Ω)
        [IsProbabilityMeasure P],
        (∀ x : ℝ, 2 / 5 ≤ 1 + 3 / 10 * 2 * Real.cos (2 * x)) ∧
        Assumption25 ℱ P 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (2 / 5) 0 (1 / 2)
          (sineCoeffs (Measure.dirac e₀) (1 / 2) 1 (3 / 10) 2 σ₀ h₀))
    ∧ ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P]
        (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 (Measure.dirac e₀)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
        (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N)
        (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
        Θ.IsScheme → Θ.Follows (sineCoeffs (Measure.dirac e₀) (1 / 2) 1 (3 / 10) 2 σ₀ h₀) 1 →
        0 < ∫ ω, (Θ.bwd 0).M (Fin.last N) ω ^ 2 ∂P

/-- §7.1.1, the energy of the orthogonal martingale of the sine-terminal benchmark ("the
sine-terminal benchmark, whose exact discrete solution has a nonzero orthogonal martingale,
`E|M^π_N|² = 1.7 × 10⁻⁴` at `N = 80`"), at the data printed in §6.1.3. Let `a = 1`, `ε = 3/10`,
`k = 2`, `β₂ = 1/2`, `T = 1`, `σ₀` the `1 × 1` matrix `2/5`, `ν = δ_{e₀}` a single mark
(`ν(E) = 1`) and `h₀` the constant `3/10`. Over every Lévy driver with `d = 1` and mark measure
`ν` on the enlarged basis, on the grid `N = 80` (`τ = 1/80`), every exact discrete solution of the
sine-terminal benchmark with `X₀ ∼ N(0.3, 0.5²)` (`gaussianReal` takes the variance) has
`|E|M_N|² − 1.7 · 10⁻⁴| < 5 · 10⁻⁶`, "`1.7 × 10⁻⁴`" read as agreement to its two printed
significant digits. -/
def sec8_sine_M_mass : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] (e₀ : E),
    let σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1) :=
      EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5)
    let h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac e₀) :=
      Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) (3 / 10))
    ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P]
      (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 (Measure.dirac e₀)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : 0 < (1 : ℝ) / (80 : ℕ))
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ 80) 1 1),
      Θ.IsScheme → Θ.Follows (sineCoeffs (Measure.dirac e₀) (1 / 2) 1 (3 / 10) 2 σ₀ h₀) 1 →
      HasLaw ((Θ.fwd 0).X 0) (gaussianReal (3 / 10) (1 / 4)) P →
      |∫ ω, (Θ.bwd 0).M (Fin.last 80) ω ^ 2 ∂P - 1.7e-4| < 5e-6

end APosteriori.PaperSpec
