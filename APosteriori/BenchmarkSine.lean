/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Examples.MeanField
import APosteriori.WellPosedness.System.Tuple
import APosteriori.WellPosedness.Stability.Sub
import APosteriori.Law.Triangle

/-!
# The sine-terminal benchmark

The sine-terminal benchmark of §8.1.3 of the a-posteriori paper is the scalar system
`n = m = d = 1` with a decoupled forward equation and a nonlinear terminal datum: for
`θ = (x, y, z, u)` and a law `ρ` on `ℝ`,

`b = 0`, `σ = σ₀`, `h = h₀`, `f = β₂ x`, `g(x, ρ) = a x + ε sin(k x)`,

with a diffusion floor `σ₀ ∈ ℝ^{1×1}`, a jump floor `h₀ ∈ L²(ν; ℝ)` and scalars `β₂, a, ε, k`.
No coefficient depends on its law argument.

## Main definitions

* `sineCoeffs` — the coefficients of the sine-terminal benchmark.

## Main statements

* `sineCoeffs_law_eq` — no coefficient of the benchmark depends on its law argument.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (β₂ a ε k : ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)

/-- **The sine-terminal benchmark** on `H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`: for `θ = (x, y, z, u)`
and a law `ρ` on `ℝ`, `b = 0`, `σ = σ₀`, `h = h₀`, `f = β₂ x`, `g(x, ρ) = a x + ε sin(k x)`. -/
noncomputable def sineCoeffs : Coeffs ν 1 1 1 where
  b _ _ _ := 0
  σ _ _ _ := σ₀
  h _ _ _ := h₀
  f _ θ _ := β₂ • θ.1
  g x _ := a • x + ε • WithLp.toLp 2 fun i => Real.sin (k * x i)

variable {ν β₂ a ε k σ₀ h₀}

/-- **No coefficient of the sine-terminal benchmark depends on its law argument.** -/
theorem sineCoeffs_law_eq :
    (∀ t θ (μ ϱ : P2 (TupleH ν 1 1 1)),
      (sineCoeffs ν β₂ a ε k σ₀ h₀).b t θ μ = (sineCoeffs ν β₂ a ε k σ₀ h₀).b t θ ϱ
        ∧ (sineCoeffs ν β₂ a ε k σ₀ h₀).σ t θ μ = (sineCoeffs ν β₂ a ε k σ₀ h₀).σ t θ ϱ
        ∧ (sineCoeffs ν β₂ a ε k σ₀ h₀).h t θ μ = (sineCoeffs ν β₂ a ε k σ₀ h₀).h t θ ϱ
        ∧ (sineCoeffs ν β₂ a ε k σ₀ h₀).f t θ μ = (sineCoeffs ν β₂ a ε k σ₀ h₀).f t θ ϱ)
      ∧ ∀ x (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))),
        (sineCoeffs ν β₂ a ε k σ₀ h₀).g x ρ = (sineCoeffs ν β₂ a ε k σ₀ h₀).g x ρ' :=
  ⟨fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩

end APosteriori
