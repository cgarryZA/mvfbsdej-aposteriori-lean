/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OffDiagonalLaw

/-!
# Assumption C.1 of the a-posteriori paper, as printed

Assumption C.1 (off-diagonal law regularity) reads: there is `L_μ < ∞` such that, for every
`t ∈ [0, T]`, `θ ∈ H` and `μ, ϱ ∈ P₂(H)`,
`‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ)`, `ψ ∈ {b, σ, h, f}`, in the coefficient norms of
Assumption 2.3, together with the analogous bound for `g`. The interior bound is
`OffDiagonalLawLipschitz C T L_μ` and the bound for `g`, at every `x ∈ ℝⁿ` and all
`ρ, ρ' ∈ P₂(ℝⁿ)`, is `TerminalOffDiagonalLawLipschitz C.g L_μ`; both are already stated as
printed. The analogous bound for `g` is read with the same constant and the 2-Wasserstein
distance on `P₂(ℝⁿ)` of the Euclidean norm. `AssumptionC1 T L_μ C` bundles the two bounds with
the one constant `L_μ` of the printed assumption, as Assumption 2.3 bundles its interior and
terminal bounds with one `L`; the constant is a parameter, the printed `∃ L_μ < ∞` being its
existence.

## Main definitions

* `AssumptionC1` — Assumption C.1 with the constant `L_μ`.

## Main statements

* `OffDiagonalLawLipschitz.mono`, `TerminalOffDiagonalLawLipschitz.mono`, `AssumptionC1.mono` —
  the bounds are monotone in the constant.
* `assumptionC1_bench` — Assumption C.1 for the linear benchmark of §6.1.1, with
  `L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- **Assumption C.1** with the constant `L_μ`: for every `t ∈ [0, T]`, `θ ∈ H` and
`μ, ϱ ∈ P₂(H)`, `‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ)` for `ψ ∈ {b, σ, h, f}`, and for every
`x ∈ ℝⁿ` and `ρ, ρ' ∈ P₂(ℝⁿ)`, `|g(x, ρ) − g(x, ρ')| ≤ L_μ W₂(ρ, ρ')`. -/
structure AssumptionC1 (T Lμ : ℝ) (C : Coeffs ν n m d) : Prop where
  /-- The bound for the interior coefficients. -/
  interior : OffDiagonalLawLipschitz C T Lμ
  /-- The bound for the terminal function. -/
  terminal : TerminalOffDiagonalLawLipschitz C.g Lμ

variable {T Lμ Lμ' : ℝ} {C : Coeffs ν n m d}

/-- The interior bound of Assumption C.1 with `L_μ` holds with every `L_μ' ≥ L_μ`. -/
theorem _root_.APosteriori.OffDiagonalLawLipschitz.mono
    (h : OffDiagonalLawLipschitz C T Lμ) (hLL : Lμ ≤ Lμ') : OffDiagonalLawLipschitz C T Lμ' where
  b t ht θ μ ϱ := (h.b t ht θ μ ϱ).trans (mul_le_mul_of_nonneg_right hLL (w2H_nonneg _ _))
  σ t ht θ μ ϱ := (h.σ t ht θ μ ϱ).trans (mul_le_mul_of_nonneg_right hLL (w2H_nonneg _ _))
  h t ht θ μ ϱ := (h.h t ht θ μ ϱ).trans (mul_le_mul_of_nonneg_right hLL (w2H_nonneg _ _))
  f t ht θ μ ϱ := (h.f t ht θ μ ϱ).trans (mul_le_mul_of_nonneg_right hLL (w2H_nonneg _ _))

/-- The terminal bound of Assumption C.1 with `L_μ` holds with every `L_μ' ≥ L_μ`. -/
theorem _root_.APosteriori.TerminalOffDiagonalLawLipschitz.mono
    {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
    (h : TerminalOffDiagonalLawLipschitz g Lμ) (hLL : Lμ ≤ Lμ') :
    TerminalOffDiagonalLawLipschitz g Lμ' := fun x ρ ρ' =>
  (h x ρ ρ').trans (mul_le_mul_of_nonneg_right hLL (w2P_nonneg _ _))

/-- Assumption C.1 with `L_μ` holds with every `L_μ' ≥ L_μ`. -/
theorem AssumptionC1.mono (h : AssumptionC1 T Lμ C) (hLL : Lμ ≤ Lμ') : AssumptionC1 T Lμ' C :=
  ⟨h.interior.mono hLL, h.terminal.mono hLL⟩

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- **Assumption C.1 for the linear benchmark of §6.1.1**, with
`L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`, for every coupling matrix and every jump floor. -/
theorem assumptionC1_bench (T : ℝ) :
    AssumptionC1 T (max (benchLawLip G abar cbar) (benchLawLipT G Gbar))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  ⟨(offDiagonalLawLipschitz_bench T).mono (le_max_left _ _),
    terminalOffDiagonalLawLipschitz_bench.mono (le_max_right _ _)⟩

end APosteriori.Spec
