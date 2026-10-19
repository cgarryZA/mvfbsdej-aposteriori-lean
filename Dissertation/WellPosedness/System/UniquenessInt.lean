/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.System.BridgeDiffInt
import Dissertation.WellPosedness.System.CrossEval
import Dissertation.WellPosedness.System.Uniqueness

/-!
# Uniqueness for the system (1.1) in the class `ℍ²_weak`

Theorem 3.3 of the well-posedness paper: under Assumptions 2.3–2.5, if `Θ¹, Θ² ∈ ℍ²` satisfy
(1.1) with the same initial condition, then `Θ¹ = Θ²`, and `Θ¹ − Θ² ∈ ℍ²`. Assumption 2.2 is not
used (Remark 3.4): along each solution the drift and the driver need only have almost surely
integrable paths, the initial datum need not be square integrable, and neither need the terminal
value. Along the pair, the coefficient differences are square integrable in `dt ⊗ dP` by the
diagonal Lipschitz bound, so the difference is a difference system `PairDiff`
(`SolvesForcedInt.pairDiff_of_assumptions`); with zero forcings and the same initial datum its
data size vanishes, and Lemma 4.3 at `λ̲ = 1` gives

`𝔼 sup_{t ≤ T} |X¹_t − X²_t|² + 𝔼 sup_{t ≤ T} |Y¹_t − Y²_t|²
  + 𝔼 ∫_0^T (|Z¹_t − Z²_t|²_F + ‖U¹_t − U²_t‖²_{L²(ν)}) dt = 0`.

The solutions are those of `SolvesInt`: tuples in `ℍ²_weak` with `X_T` square integrable, whose
coefficient processes are jointly and progressively measurable, (2.5), and whose diffusion and
jump coefficients along the solution have finite energy, as the `L²` stochastic integrals of
(1.1) require. The filtration is one on which Lemma 4.1 applies to the difference: its null sets
lie in its time-`0` field, its right-continuation is constant before `0`, and it admits a cross
witness.

## Main statements

* `SolvesInt.uniqueness` — Theorem 3.3 in `ℍ²_weak`.
-/

open MeasureTheory Filter Matrix Dissertation.Law
open scoped NNReal ENNReal

namespace Dissertation.WellPosedness.System

open LevyStochCalc.BSDEJ.Solves Dissertation.WellPosedness.BrownianPoisson
  Dissertation.WellPosedness.Stability

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P]

variable {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T lam : ℝ} {C : Coeffs ν n m d}
  {ξ₀ ξ₁ ξ₂ : Fin n → Ω → ℝ}
  {qb₁ qb₂ : Fin n → Ω → ℝ → ℝ} {qσ₁ qσ₂ : Fin n → ℝ → Ω → Fin d → ℝ}
  {qh₁ qh₂ : Fin n → ℝ → Ω → E → ℝ} {qf₁ qf₂ : Fin m → Ω → ℝ → ℝ} {qg₁ qg₂ : Fin m → Ω → ℝ}
  {X₁ X₂ : Fin n → ℝ → Ω → ℝ} {Y₁ Y₂ : Fin m → ℝ → Ω → ℝ}
  {Z₁ Z₂ : Fin m → ℝ → Ω → Fin d → ℝ} {U₁ U₂ : Fin m → ℝ → Ω → E → ℝ}
  {γ₁ γ₂ : Fin n → ℝ → Ω → E → ℝ} {L cG α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}

/-- **Theorem 3.3, uniqueness in `ℍ²_weak`.** Under Assumption 2.3 along the diagonal,
Assumption 2.4 with `c_G ≥ 0` and Assumption 2.5 along the diagonal with admissible constants,
two solutions of (1.1) in `ℍ²_weak` (`X`, `Y` of finite energy on `[0, T]`, `X_T` square
integrable, drift and driver integrable along almost every path), with the same coefficients and
the same initial datum, coincide: `X¹, X²` and
`Y¹, Y²` are indistinguishable on `[0, T]`, and `𝔼 ∫_0^T |Z¹ − Z²|²_F = 0`,
`𝔼 ∫_0^T ‖U¹ − U²‖²_{L²(ν)} = 0`, coordinatewise, over a filtration whose null sets lie in its
time-`0` field, whose right-continuation is constant before `0` and which admits a cross
witness. -/
theorem SolvesInt.uniqueness (h₁ : SolvesInt D ℱ hℱW hℱN T C ξ₀ X₁ Y₁ Z₁ U₁ γ₁)
    (h₂ : SolvesInt D ℱ hℱW hℱN T C ξ₀ X₂ Y₂ Z₂ U₂ γ₂)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hL : DiagonalLipschitz ℱ P T L C) (hLT : TerminalLipschitz ℱ P T L C.g) (hcG : 0 ≤ cG)
    (hGf : n ≤ m → GCoerciveForward (GX G) cG) (hGb : m ≤ n → GCoerciveBackward (GX G) cG)
    (hconst : Constants n m α β₁ β₂) (hM : DiagonalMonotone ℱ P T G β₁ β₂ C)
    (hMT : TerminalMonotone ℱ P T G α C.g) :
    (∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, X₁ i t ω = X₂ i t ω)
      ∧ (∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y₁ k t ω = Y₂ k t ω)
      ∧ (∀ k j, LevyStochCalc.Brownian.Ito.energy P T (fun ω s => Z₁ k s ω j - Z₂ k s ω j) = 0)
      ∧ (∀ k, LevyStochCalc.Poisson.Compensated.markedEnergy P ν T
          (fun ω s e => U₁ k s ω e - U₂ k s ω e) = 0) := by
  obtain ⟨hX, hY, hZ, hU⟩ :=
    (SolvesForcedInt.pairDiff_of_assumptions h₁ h₂ hT.le hL hLT hM hMT).eq_zero 𝒲 hℱ0 hnull hT
      one_pos le_rfl (by positivity) (by positivity) hcG hconst.α_nonneg hconst.β₁_nonneg
      hconst.β₂_nonneg (rankCase_of_coercive hconst hGf hGb) (dataSize_sub_self_zero T ξ₀)
  refine ⟨fun i => ?_, fun k => ?_, hZ, hU⟩
  · filter_upwards [hX i] with ω hω t ht
    exact sub_eq_zero.mp (hω t ht)
  · filter_upwards [hY k] with ω hω t ht
    exact sub_eq_zero.mp (hω t ht)

end Dissertation.WellPosedness.System
