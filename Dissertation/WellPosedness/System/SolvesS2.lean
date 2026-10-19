/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.BrownianPoisson.Estimate
import Dissertation.WellPosedness.Stability.Sub
import Dissertation.WellPosedness.Stability.SupUpgrade
import Dissertation.WellPosedness.System.Solves

/-!
# The `S²` bounds of a solution

The solution space `𝒮` of the well-posedness paper, written `ℍ²` here, is
`ℍ² = S²(0, T; ℝⁿ) × S²(0, T; ℝᵐ) × H²_W × H²_N`, with squared norm

`‖Θ‖²_{ℍ²} = 𝔼 sup_{t ≤ T} |X_t|² + 𝔼 sup_{t ≤ T} |Y_t|² + 𝔼 ∫_0^T (|Z_t|²_F + ‖U_t‖²_{L²(ν)}) dt`,

the quantity `supSize`. Along a solution of the `λ`-forced system (4.1) each coordinate of `X`
solves a linear forward equation, which is a linear backward equation with its own terminal
value, and each coordinate of `(Y, Z, U)` solves a linear backward equation with
square-integrable data, so Lemma 4.1 gives `𝔼 sup_{t ≤ T} |X_{i,t}|² < ∞` and
`𝔼 sup_{t ≤ T} |Y_{k,t}|² < ∞`. The path and measurability conditions of `ℍ²` are those of the
solution predicate: `X, Y` adapted with right-continuous paths, `Z, U` progressively measurable.

The filtration is one on which Lemma 4.1 applies: its null sets lie in its time-`0` field, its
right-continuation is constant before `0`, and it admits a cross witness.

## Main statements

* `lintegral_biSup_esq_lt_top_of_linearFSDEJ`, `lintegral_biSup_esq_lt_top_of_linearBSDEJ` —
  the `S²` bounds for finite families of solutions of linear forward and backward equations.
* `SolvesForced.lintegral_biSup_X_lt_top`, `SolvesForced.lintegral_biSup_Y_lt_top` —
  `𝔼 sup_{t ≤ T} |X_t|² < ∞` and `𝔼 sup_{t ≤ T} |Y_t|² < ∞`.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace Dissertation.WellPosedness.System

open Dissertation.WellPosedness.BrownianPoisson Dissertation.WellPosedness.Stability
  LevyStochCalc

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T lam lam₁ lam₂ : ℝ}
  {C C₁ C₂ : Coeffs ν n m d} {ξ₀ ξ₁ ξ₂ : Fin n → Ω → ℝ}
  {qb qb₁ qb₂ : Fin n → Ω → ℝ → ℝ} {qσ qσ₁ qσ₂ : Fin n → ℝ → Ω → Fin d → ℝ}
  {qh qh₁ qh₂ : Fin n → ℝ → Ω → E → ℝ} {qf qf₁ qf₂ : Fin m → Ω → ℝ → ℝ}
  {qg qg₁ qg₂ : Fin m → Ω → ℝ}
  {X X₁ X₂ : Fin n → ℝ → Ω → ℝ} {Y Y₁ Y₂ : Fin m → ℝ → Ω → ℝ}
  {Z Z₁ Z₂ : Fin m → ℝ → Ω → Fin d → ℝ} {U U₁ U₂ : Fin m → ℝ → Ω → E → ℝ}
  {γ γ₁ γ₂ : Fin n → ℝ → Ω → E → ℝ}

/-! ### Coordinatewise `S²` bounds -/

/-- The squared running supremum over `[0, T]` of a finite family of solutions of linear forward
equations has finite expectation. -/
theorem lintegral_biSup_esq_lt_top_of_linearFSDEJ {ι : Type*} [Fintype ι] {x₀ : ι → Ω → ℝ}
    {b : ι → Ω → ℝ → ℝ} {x : ι → ℝ → Ω → ℝ} {σ : ι → ℝ → Ω → Fin d → ℝ}
    {γ' : ι → ℝ → Ω → E → ℝ} (h : ∀ i, LinearFSDEJ D ℱ hℱW hℱN T (x₀ i) (b i) (x i) (σ i) (γ' i))
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq (fun i => x i t ω)) ∂P < ⊤ :=
  (lintegral_biSup_esq_le hT.le (fun i t => ((h i).X_adapted t).mono (ℱ.le t) le_rfl)
    fun i => (h i).X_rightCont).trans_lt (ENNReal.sum_lt_top.mpr fun i _ =>
      ((h i).linearBSDEJ hT.le).lintegral_biSup_sq_lt_top 𝒲 hℱ0 hnull hT)

/-- The squared running supremum over `[0, T]` of a finite family of solutions of linear backward
equations has finite expectation. -/
theorem lintegral_biSup_esq_lt_top_of_linearBSDEJ {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ}
    {φ : ι → Ω → ℝ → ℝ} {y : ι → ℝ → Ω → ℝ} {z : ι → ℝ → Ω → Fin d → ℝ}
    {u : ι → ℝ → Ω → E → ℝ} (h : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (ξ k) (φ k) (y k) (z k) (u k))
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq (fun k => y k t ω)) ∂P < ⊤ :=
  (lintegral_biSup_esq_le hT.le (fun k t => ((h k).Y_adapted t).mono (ℱ.le t) le_rfl)
    fun k => (h k).Y_rightCont).trans_lt (ENNReal.sum_lt_top.mpr fun k _ =>
      (h k).lintegral_biSup_sq_lt_top 𝒲 hℱ0 hnull hT)

/-! ### Solutions -/

variable [MeasurableSpace.CountablyGenerated E]

/-- **`X ∈ S²(0, T; ℝⁿ)`**: the forward component of a solution of the `λ`-forced system (4.1)
satisfies `𝔼 sup_{t ≤ T} |X_t|² < ∞`. -/
theorem SolvesForced.lintegral_biSup_X_lt_top
    (h : SolvesForced D ℱ hℱW hℱN T lam C ξ₀ qb qσ qh qf qg X Y Z U γ)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq (fun i => X i t ω)) ∂P < ⊤ :=
  lintegral_biSup_esq_lt_top_of_linearFSDEJ h.fwd 𝒲 hℱ0 hnull hT

/-- **`Y ∈ S²(0, T; ℝᵐ)`**: the backward component of a solution of the `λ`-forced system (4.1)
satisfies `𝔼 sup_{t ≤ T} |Y_t|² < ∞`. -/
theorem SolvesForced.lintegral_biSup_Y_lt_top
    (h : SolvesForced D ℱ hℱW hℱN T lam C ξ₀ qb qσ qh qf qg X Y Z U γ)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq (fun k => Y k t ω)) ∂P < ⊤ :=
  lintegral_biSup_esq_lt_top_of_linearBSDEJ h.bwd 𝒲 hℱ0 hnull hT

end Dissertation.WellPosedness.System
