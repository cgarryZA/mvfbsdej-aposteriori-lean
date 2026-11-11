/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.FullTuple
import APosteriori.PaperSpec.AppD
import APosteriori.PaperSpec.Sec4

/-!
# Appendix D of the a-posteriori paper: the pairing of the full-tuple-law benchmark

Statement numbers refer to the a-posteriori paper at `aef0a71f`. At the parameters of §6.1.2,
`κ_F = κ_B = ν(E) = c_G = 1` and `(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`, the full-tuple
benchmark is `correctedFullTupleCoeffs ν 1 1 0.15 0.10 0.08 0.06 σ₀ h₀` and its `4 × 4`
dissipation matrix is `fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06`.

## Main definitions

* `APosteriori.PaperSpec.rem_fulllaw_pairing` — Remark D.2, the pairing identity for two
  diagonal inputs and its bound by the smallest eigenvalue.
* `APosteriori.PaperSpec.rem_fulllaw_assumption25` — Remark D.2, (A4) with `α = 1`,
  `β₁ = β₂ = 0.84`.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.Law APosteriori.Law
open scoped Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec APosteriori APosteriori.Spec

universe u v

/-- Remark D.2, the pairing identity ("For any two diagonal inputs,
`E[δb δY + δσ δZ + δh δU − δf δX] = −E‖δΘ − v‖²_H − vᵀMv ≤ −λ_min(M) E‖δΘ‖²_H`"), at the
parameters of §6.1.2. For every probability space, every finite mark measure `ν` with
`ν(E) = 1`, all floors `σ₀, h₀`, every time `t` and two square-integrable random tuples
`Θ, Θ'` read at their own laws (two diagonal inputs), with `δΘ = Θ − Θ'` and the component
means `v = (E δX, E δY, E δZ, ū)`, where `ū = ν(E)⁻¹ ∫_E E δU dν` is the `ν`-average of `E δU`
and the `U`-component of `v` in `H` is the constant function `ū`: the expected pairing equals
`−E‖δΘ − v‖²_H − vᵀMv`, the norm of `H` being the Hilbert norm
`‖θ‖²_H = |x|² + |y|² + |z|² + ‖u‖²_{L²(ν)}`; and for the smallest element `λ` of the spectrum
of `M` it is at most `−λ E‖δΘ‖²_H`. -/
def rem_fulllaw_pairing : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (t : ℝ)
    (Θ Θ' : Ω → TupleH ν 1 1 1),
    ν.real Set.univ = 1 → MemLp Θ 2 P → MemLp Θ' 2 P →
    let C := correctedFullTupleCoeffs ν 1 1 0.15 0.10 0.08 0.06 σ₀ h₀
    let μ := lawP2 P Θ
    let μ' := lawP2 P Θ'
    let x := ∫ ω, (Θ ω - Θ' ω).1 ∂P
    let y := ∫ ω, (Θ ω - Θ' ω).2.1 ∂P
    let z := ∫ ω, (Θ ω - Θ' ω).2.2.1 ∂P
    let w := (ν.real Set.univ)⁻¹ • ∫ e, (∫ ω, (Θ ω - Θ' ω).2.2.2 ∂P) e ∂ν
    let v : Fin 4 → ℝ := ![x 0, y 0, z (0, 0), w 0]
    let pairing := ∫ ω, (inner ℝ (C.b t (Θ ω) μ - C.b t (Θ' ω) μ') (Θ ω - Θ' ω).2.1
        + inner ℝ (C.σ t (Θ ω) μ - C.σ t (Θ' ω) μ') (Θ ω - Θ' ω).2.2.1
        + inner ℝ (C.h t (Θ ω) μ - C.h t (Θ' ω) μ') (Θ ω - Θ' ω).2.2.2
        - inner ℝ (C.f t (Θ ω) μ - C.f t (Θ' ω) μ') (Θ ω - Θ' ω).1) ∂P
    pairing
        = -(∫ ω, (‖(Θ ω - Θ' ω).1 - x‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2
            + ‖(Θ ω - Θ' ω).2.2.1 - z‖ ^ 2 + ‖(Θ ω - Θ' ω).2.2.2 - Lp.const 2 ν w‖ ^ 2) ∂P)
          - v ⬝ᵥ (fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06 *ᵥ v)
      ∧ ∀ lam : ℝ, IsLeast (spectrum ℝ (fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06)) lam →
        pairing ≤ -lam * ∫ ω, (‖(Θ ω - Θ' ω).1‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1‖ ^ 2
            + ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2 + ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2) ∂P

/-- Remark D.2, the constants of (A4) ("Since `g(x, ρ) = x`, Assumption (A4) therefore holds
with the choice `α = 1`, `β₁ = β₂ = 0.84`"), at the parameters of §6.1.2: over every filtered
probability space, for every horizon `T`, every finite mark measure `ν` with `ν(E) = 1` and all
floors `σ₀, h₀`, the full-tuple benchmark satisfies (A4) with `G = 1`, `α = 1` and
`β₁ = β₂ = 0.84`. -/
def rem_fulllaw_assumption25 : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (T : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    ν.real Set.univ = 1 →
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0.84 0.84
      (correctedFullTupleCoeffs ν 1 1 0.15 0.10 0.08 0.06 σ₀ h₀)

end APosteriori.PaperSpec
