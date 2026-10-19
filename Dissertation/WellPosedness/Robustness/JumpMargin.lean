/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Existence.AffineExample
import Dissertation.WellPosedness.Existence.GlobalLipschitzH
import Dissertation.WellPosedness.Robustness.LawPerturb
import Dissertation.WellPosedness.Robustness.Regular

/-!
# The margin condition (2.13) at deterministic inputs

Statement and equation numbers refer to the well-posedness paper at `f598204`.

A constant random element has the Dirac mass at its value as its law, so at two deterministic
inputs `Θ = θ`, `Θ' = θ'` the condition (2.13) with margin `c` holds pointwise, with the laws
`δ_θ, δ_θ'`. Along two deterministic inputs that differ in the jump channel only,
`θ = (x, y, z, u)` and `θ' = (x, y, z, u')`, it reads

`⟨h(t, θ, δ_θ) − h(t, θ', δ_θ'), Gᵀ (u − u')⟩_{L²(ν)} ≤ −β₁ ‖Gᵀ (u − u')‖² − c ‖u − u'‖²`.

## Main statements

* `lawP2_const`, `DiagonalMonotoneMargin.dirac` — (2.13) at deterministic inputs.
* `DiagonalMonotoneMargin.jump_dissipative_dirac` — a margin needs jump feedback dissipative on
  the whole of `L²(ν; ℝᵐ)`.
-/

open MeasureTheory Filter Dissertation.Law
open scoped ENNReal

namespace Dissertation.WellPosedness.System

/-! ### Deterministic inputs -/

/-- **The law of a constant random element** is the Dirac mass at its value. -/
theorem lawP2_const {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSingletonClass F] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (a : F) : lawP2 P (fun _ : Ω => a) = P2.dirac a :=
  P2.ext_law (by rw [lawP2_law (memLp_const a), Measure.map_const, measure_univ, one_smul]; rfl)

section Dirac

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T β₁ β₂ c : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-- **(2.13) at deterministic inputs**: for almost every `t ∈ [0, T]` and all `θ, θ'`, with the
Dirac masses `δ_θ, δ_θ'` as laws, the interior pairing is at most the right-hand side of (2.7)
minus `c (|δX|² + |δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)})`. -/
theorem DiagonalMonotoneMargin.dirac (h : DiagonalMonotoneMargin ℱ P T G β₁ β₂ c C) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ θ θ' : TupleH ν n m d,
      interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' (P2.dirac θ) (P2.dirac θ'))
        ≤ dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
            (diagDiff C t θ θ' (P2.dirac θ) (P2.dirac θ')) - c * channelSq (θ - θ') := by
  filter_upwards [h] with t ht θ θ'
  have key := ht (fun _ => θ) (fun _ => θ') stronglyMeasurable_const stronglyMeasurable_const
    (memLp_const θ) (memLp_const θ')
  simpa only [lawP2_const, integral_const, probReal_univ, one_smul] using key

/-- **A margin needs jump feedback dissipative on the whole of `L²(ν)`**: for almost every
`t ∈ [0, T]`, all `x, y, z` and all `u, u' ∈ L²(ν; ℝᵐ)`, with `θ = (x, y, z, u)` and
`θ' = (x, y, z, u')`,
`⟨h(t, θ, δ_θ) − h(t, θ', δ_θ'), Gᵀ (u − u')⟩_{L²(ν)} ≤ −β₁ ‖Gᵀ (u − u')‖² − c ‖u − u'‖²`. -/
theorem DiagonalMonotoneMargin.jump_dissipative_dirac
    (h : DiagonalMonotoneMargin ℱ P T G β₁ β₂ c C) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ (x : EuclideanSpace ℝ (Fin n))
      (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin m × Fin d))
      (u u' : Lp (EuclideanSpace ℝ (Fin m)) 2 ν),
      inner ℝ (C.h t (x, y, z, u) (P2.dirac ((x, y, z, u) : TupleH ν n m d))
          - C.h t (x, y, z, u') (P2.dirac ((x, y, z, u') : TupleH ν n m d)))
          (ContinuousLinearMap.adjoint (GU G ν) (u - u'))
        ≤ -β₁ * ‖ContinuousLinearMap.adjoint (GU G ν) (u - u')‖ ^ 2 - c * ‖u - u'‖ ^ 2 := by
  filter_upwards [h.dirac] with t ht x y z u u'
  have key := ht ((x, y, z, u) : TupleH ν n m d) (x, y, z, u')
  have hchan : channelSq (((x, y, z, u) : TupleH ν n m d) - (x, y, z, u')) = ‖u - u'‖ ^ 2 := by
    simp [channelSq]
  rw [hchan] at key
  simpa [interiorPairing, dissipation, diagDiff] using key

end Dirac

end Dissertation.WellPosedness.System
