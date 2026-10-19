/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.A.Setting
import Dissertation.WellPosedness.Spec.Assumptions
import Dissertation.WellPosedness.Robustness.Regular
import Dissertation.WellPosedness.Spec.Bridge25
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Dissertation.WellPosedness.Existence.AffineExample
import Dissertation.WellPosedness.System.FullRank
import Dissertation.Law.Wasserstein

/-!
# Section 2 of the well-posedness paper: the `β₁` dichotomy of Remark 2.10

Statement and equation numbers refer to the well-posedness paper at `e939294`. The standing
setting is that of §2 (see `Dissertation.PaperSpec.A.thm_cwp`).

## Main definitions

* `Dissertation.PaperSpec.A.rem_beta1_dich` — Remark 2.10, the `β₁` dichotomy.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Matrix

namespace Dissertation.PaperSpec.A

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Existence
  Dissertation.WellPosedness.Enlarged Dissertation.WellPosedness.Spec Dissertation.Law

universe u v w

/-- Remark 2.10, the `β₁` dichotomy. In the standing setting with `n, m ≥ 1`, for `T > 0`,
`ν ≠ 0` and `G ∈ ℝ^{m×n}` of full rank, let the coefficients satisfy Assumption 2.5 with `G` and
the constants `α, β₁, β₂`. Then: for almost every `t ∈ [0, T]` and all
`(Θ, μ), (Θ', μ') ∈ 𝒟_t` with `δX = δY = δZ = 0`,
`𝔼 ∫_E ⟨δh(e), Gᵀ δU(e)⟩ ν(de) ≤ −β₁ 𝔼 ‖Gᵀ δU‖²_{L²(ν)}`; if `h(t, θ, μ)` depends on `t` and the
forward state `x` only, then `β₁ = 0`, `m ≥ n` and `α, β₂ > 0`; and if `m < n`, then `β₁ > 0`
and `h` does not depend on `t` and `x` only. -/
def rem_beta1_dich : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ),
    Indep 𝒢₀ (⨆ t, D.filtration t) P → 0 < n → 0 < m → ∀ T : ℝ, 0 < T → ν ≠ 0 →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ), G.rank = min m n →
    ∀ (α β₁ β₂ : ℝ) (C : Coeffs ν n m d),
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ p ∈ diagonalInputs ν n m d (enlJoint 𝒢₀ D h𝒢₀) P t,
      ∀ p' ∈ diagonalInputs ν n m d (enlJoint 𝒢₀ D h𝒢₀) P t,
      (∀ ω, (p.1 ω).1 = (p'.1 ω).1 ∧ (p.1 ω).2.1 = (p'.1 ω).2.1
        ∧ (p.1 ω).2.2.1 = (p'.1 ω).2.2.1) →
      ∫ ω, (∫ e, inner ℝ (C.h t (p.1 ω) p.2 e - C.h t (p'.1 ω) p'.2 e)
          (GX Gᵀ ((p.1 ω).2.2.2 e - (p'.1 ω).2.2.2 e)) ∂ν) ∂P
        ≤ -β₁ * ∫ ω, ‖GU Gᵀ ν ((p.1 ω).2.2.2 - (p'.1 ω).2.2.2)‖ ^ 2 ∂P)
    ∧ ((∀ (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)), θ.1 = θ'.1 →
        C.h t θ μ = C.h t θ' μ') → β₁ = 0 ∧ n ≤ m ∧ 0 < α ∧ 0 < β₂)
    ∧ (m < n → 0 < β₁ ∧ ¬ ∀ (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)),
        θ.1 = θ'.1 → C.h t θ μ = C.h t θ' μ')

end Dissertation.PaperSpec.A
