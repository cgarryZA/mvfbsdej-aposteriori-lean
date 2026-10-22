/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Stability.ForwardEq
import MVFBSDEJ.WellPosedness.Stability.Sub

/-!
# Linear combinations of solutions of the linear equations with jumps: further results

Results on the objects of `MVFBSDEJ.WellPosedness.Stability.Sub` that this paper uses.

## Main statements

* `LinearBSDEJ.add` — a further result.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.Stability
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

/-! ### Linearity of the stochastic integrals -/

variable {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {ξ₁ ξ₂ : Ω → ℝ} {φ₁ φ₂ : Ω → ℝ → ℝ} {Y₁ Y₂ : ℝ → Ω → ℝ}
  {Z₁ Z₂ : ℝ → Ω → (Fin d → ℝ)} {U₁ U₂ : ℝ → Ω → E → ℝ}

theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.add
    (h₁ : LinearBSDEJ D ℱ hℱW hℱN T ξ₁ φ₁ Y₁ Z₁ U₁)
    (h₂ : LinearBSDEJ D ℱ hℱW hℱN T ξ₂ φ₂ Y₂ Z₂ U₂) :
    LinearBSDEJ D ℱ hℱW hℱN T (fun ω => ξ₁ ω + ξ₂ ω) (fun ω s => φ₁ ω s + φ₂ ω s)
      (fun t ω => Y₁ t ω + Y₂ t ω) (fun s ω j => Z₁ s ω j + Z₂ s ω j)
      (fun s ω e => U₁ s ω e + U₂ s ω e) := by
  simpa only [one_mul] using h₁.linComb h₂ 1 1

namespace LinearFSDEJ
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability
        MVFBSDEJ.WellPosedness.Stability.LinearFSDEJ APosteriori.WellPosedness.Stability.LinearFSDEJ

variable {ξ₀₁ ξ₀₂ : Ω → ℝ} {b₁ b₂ : Ω → ℝ → ℝ} {X₁ X₂ : ℝ → Ω → ℝ}
  {σ₁ σ₂ : ℝ → Ω → (Fin d → ℝ)} {γ₁ γ₂ : ℝ → Ω → E → ℝ}

end LinearFSDEJ

end APosteriori.WellPosedness.Stability
