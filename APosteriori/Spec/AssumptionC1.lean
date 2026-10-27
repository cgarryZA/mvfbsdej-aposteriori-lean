/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OffDiagonalLaw

/-!
# Assumption C.1 of the a-posteriori paper, as printed

Assumption C.1 (off-diagonal law regularity) reads: there is `L_μ < ∞` such that, for every
`t ∈ [0, T]`, `θ ∈ H` and `μ, ϱ ∈ P₂(H)`, `|b(t, θ, μ) − b(t, θ, ϱ)| ≤ L_μ W₂(μ, ϱ)`,
`|σ(t, θ, μ) − σ(t, θ, ϱ)|_F ≤ L_μ W₂(μ, ϱ)`, `‖h(t, θ, μ) − h(t, θ, ϱ)‖_{L²(ν)} ≤ L_μ W₂(μ, ϱ)` and
`|f(t, θ, μ) − f(t, θ, ϱ)| ≤ L_μ W₂(μ, ϱ)`, and, for every `x ∈ ℝⁿ` and `ρ, ρ' ∈ P₂(ℝⁿ)`,
`|g(x, ρ) − g(x, ρ')| ≤ L_μ W₂(ρ, ρ')`. The four interior bounds are
`OffDiagonalLawLipschitz C T L_μ` and the bound for `g` is
`TerminalOffDiagonalLawLipschitz C.g L_μ`, with the 2-Wasserstein distance on `P₂(ℝⁿ)` of the
Euclidean norm. `AssumptionC1 T L_μ C` bundles the two bounds with the one constant `L_μ` of the
printed assumption; the constant is a parameter, the printed `∃ L_μ < ∞` being its existence.

## Main definitions

* `AssumptionC1` — Assumption C.1 with the constant `L_μ`.

## Main statements

* `AssumptionC1.mono` — Assumption C.1 is monotone in the constant.
* `assumptionC1_bench_max` — Assumption C.1 for the linear benchmark of §6.1.1, with
  `L_μ = max{|ā|, |c̄| ‖G‖, |Ḡ| ‖G‖}`.
* `assumptionC1_bench` — the same with `L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`.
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

/-- Assumption C.1 with `L_μ` holds with every `L_μ' ≥ L_μ`. -/
theorem AssumptionC1.mono (h : AssumptionC1 T Lμ C) (hLL : Lμ ≤ Lμ') : AssumptionC1 T Lμ' C :=
  ⟨h.interior.mono hLL, h.terminal.mono hLL⟩

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- **Assumption C.1 for the linear benchmark of §6.1.1**, with
`L_μ = max{|ā|, |c̄| ‖G‖, |Ḡ| ‖G‖}`, for every coupling matrix and every jump floor: only `b`, `f`
and `g` depend on the law, with constants `|ā|`, `|c̄| ‖G‖` and `|Ḡ| ‖G‖`. -/
theorem assumptionC1_bench_max (T : ℝ) :
    AssumptionC1 T (max |abar| (max (|cbar| * ‖GX G‖) (|Gbar| * ‖GX G‖)))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  ⟨(offDiagonalLawLipschitz_bench_max T).mono (max_le_max le_rfl (le_max_left _ _)),
    terminalOffDiagonalLawLipschitz_bench.mono (le_max_of_le_right (le_max_right _ _))⟩

/-- **Assumption C.1 for the linear benchmark of §6.1.1**, with
`L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`, for every coupling matrix and every jump floor. -/
theorem assumptionC1_bench (T : ℝ) :
    AssumptionC1 T (max (benchLawLip G abar cbar) (benchLawLipT G Gbar))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  ⟨(offDiagonalLawLipschitz_bench T).mono (le_max_left _ _),
    terminalOffDiagonalLawLipschitz_bench.mono (le_max_right _ _)⟩

end APosteriori.Spec
