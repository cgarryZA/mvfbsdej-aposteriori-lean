/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Benchmark
import APosteriori.Law.Triangle

/-!
# Off-diagonal law regularity of the coefficients

Assumption C.1 of the a-posteriori paper asks for a constant `L_μ < ∞` such that

`‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ)`, `ψ ∈ {b, σ, h, f}`,

in the norms `|·|`, `|·|_F`, `‖·‖_{L²(ν)}`, `|·|` of the value spaces of Assumption 2.3, with
`W₂` the 2-Wasserstein distance on `P₂(H)` for the Hilbert norm of the tuple space `H`, together
with its terminal analogue `|g(x, ρ) − g(x, ρ')| ≤ L_μ W₂(ρ, ρ')` on `P₂(ℝⁿ)`. The tuple `θ` is
held fixed while the law moves. `OffDiagonalLawLipschitz` imposes the interior bound at every
`t ∈ [0, T]`, every `θ ∈ H` and all `μ, ϱ ∈ P₂(H)`, and `TerminalOffDiagonalLawLipschitz` the
terminal one at every `x ∈ ℝⁿ` and all `ρ, ρ' ∈ P₂(ℝⁿ)`.

**The linear benchmark.** The law enters the benchmark only through the state mean `m_X(μ)` and
the terminal barycentre `𝔟(ρ)`, both `1`-Lipschitz for `W₂`; so Assumption C.1 holds with
`L_μ = max{|ā|, |c̄| ‖G‖}`, hence with `|ā| + |c̄| ‖G‖`, in the interior (`|δb| ≤ |ā| W₂`,
`δσ = 0`, `δh = 0`, `|δf| ≤ |c̄| ‖G‖ W₂`) and `L_μ = |Ḡ| ‖G‖` at the terminal time, for every
coupling matrix, every rank regime and every jump floor `h₀ ∈ L²(ν; ℝⁿ)`.

## Main definitions

* `OffDiagonalLawLipschitz` — Assumption C.1, interior.
* `TerminalOffDiagonalLawLipschitz` — Assumption C.1, terminal.
* `benchLawLip`, `benchLawLipT` — the benchmark constants `|ā| + |c̄| ‖G‖` and `|Ḡ| ‖G‖`.

## Main statements

* `OffDiagonalLawLipschitz.mono`, `TerminalOffDiagonalLawLipschitz.mono` — the bounds are
  monotone in the constant.
* `offDiagonalLawLipschitz_bench_max`, `offDiagonalLawLipschitz_bench`,
  `terminalOffDiagonalLawLipschitz_bench` — Assumption C.1 for the linear benchmark.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-! ### Assumption C.1 -/

section Definition

/-- **Assumption C.1, interior** (off-diagonal law regularity): for every `t ∈ [0, T]`, every
point `θ ∈ H` and all laws `μ, ϱ ∈ P₂(H)`, each interior coefficient satisfies
`‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ)`, `ψ ∈ {b, σ, h, f}`, in the norms `|·|`, `|·|_F`,
`‖·‖_{L²(ν)}`, `|·|` of the value spaces, with `W₂` the 2-Wasserstein distance on `P₂(H)` for the
Hilbert norm of `H`. -/
structure OffDiagonalLawLipschitz (C : Coeffs ν n m d) (T Lμ : ℝ) : Prop where
  /-- The drift: `|b(t, θ, μ) − b(t, θ, ϱ)| ≤ L_μ W₂(μ, ϱ)`. -/
  b : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (μ ϱ : P2 (TupleH ν n m d)),
    ‖C.b t θ μ - C.b t θ ϱ‖ ≤ Lμ * w2H μ ϱ
  /-- The diffusion: `|σ(t, θ, μ) − σ(t, θ, ϱ)|_F ≤ L_μ W₂(μ, ϱ)`. -/
  σ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (μ ϱ : P2 (TupleH ν n m d)),
    ‖C.σ t θ μ - C.σ t θ ϱ‖ ≤ Lμ * w2H μ ϱ
  /-- The jump coefficient: `‖h(t, θ, μ) − h(t, θ, ϱ)‖_{L²(ν)} ≤ L_μ W₂(μ, ϱ)`. -/
  h : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (μ ϱ : P2 (TupleH ν n m d)),
    ‖C.h t θ μ - C.h t θ ϱ‖ ≤ Lμ * w2H μ ϱ
  /-- The driver: `|f(t, θ, μ) − f(t, θ, ϱ)| ≤ L_μ W₂(μ, ϱ)`. -/
  f : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (μ ϱ : P2 (TupleH ν n m d)),
    ‖C.f t θ μ - C.f t θ ϱ‖ ≤ Lμ * w2H μ ϱ

/-- **Assumption C.1, terminal**: for every `x ∈ ℝⁿ` and all laws `ρ, ρ' ∈ P₂(ℝⁿ)`,
`|g(x, ρ) − g(x, ρ')| ≤ L_μ W₂(ρ, ρ')`, with `W₂` the 2-Wasserstein distance on `P₂(ℝⁿ)`. -/
def TerminalOffDiagonalLawLipschitz
    (g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (Lμ : ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))),
    ‖g x ρ - g x ρ'‖ ≤ Lμ * w2P ρ ρ'

variable {T Lμ Lμ' : ℝ} {C : Coeffs ν n m d}

/-- The interior bound of Assumption C.1 with `L_μ` holds with every `L_μ' ≥ L_μ`. -/
theorem OffDiagonalLawLipschitz.mono
    (h : OffDiagonalLawLipschitz C T Lμ) (hLL : Lμ ≤ Lμ') : OffDiagonalLawLipschitz C T Lμ' where
  b t ht θ μ ϱ := (h.b t ht θ μ ϱ).trans (mul_le_mul_of_nonneg_right hLL (w2H_nonneg _ _))
  σ t ht θ μ ϱ := (h.σ t ht θ μ ϱ).trans (mul_le_mul_of_nonneg_right hLL (w2H_nonneg _ _))
  h t ht θ μ ϱ := (h.h t ht θ μ ϱ).trans (mul_le_mul_of_nonneg_right hLL (w2H_nonneg _ _))
  f t ht θ μ ϱ := (h.f t ht θ μ ϱ).trans (mul_le_mul_of_nonneg_right hLL (w2H_nonneg _ _))

/-- The terminal bound of Assumption C.1 with `L_μ` holds with every `L_μ' ≥ L_μ`. -/
theorem TerminalOffDiagonalLawLipschitz.mono
    {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
    (h : TerminalOffDiagonalLawLipschitz g Lμ) (hLL : Lμ ≤ Lμ') :
    TerminalOffDiagonalLawLipschitz g Lμ' := fun x ρ ρ' =>
  (h x ρ ρ').trans (mul_le_mul_of_nonneg_right hLL (w2P_nonneg _ _))

end Definition

/-! ### The linear benchmark -/

section Benchmark

variable (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar : ℝ)

/-- The interior law constant of the benchmark, `|ā| + |c̄| ‖G‖`. -/
noncomputable def benchLawLip : ℝ :=
  |abar| + |cbar| * ‖GX G‖

/-- The terminal law constant of the benchmark, `|Ḡ| ‖G‖`. -/
noncomputable def benchLawLipT : ℝ :=
  |Gbar| * ‖GX G‖

variable {G abar cbar Gbar} {β₁ β₂ : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- The interior law constant of the benchmark is nonnegative. -/
theorem benchLawLip_nonneg : 0 ≤ benchLawLip G abar cbar := by
  unfold benchLawLip
  positivity

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Assumption C.1, interior, for the benchmark**, with `L_μ = max{|ā|, |c̄| ‖G‖}`: the
diffusion and jump coefficients do not depend on the law, and
`|b(θ, μ) − b(θ, ϱ)| ≤ |ā| W₂(μ, ϱ)`, `|f(θ, μ) − f(θ, ϱ)| ≤ |c̄| ‖G‖ W₂(μ, ϱ)`. -/
theorem offDiagonalLawLipschitz_bench_max (T : ℝ) :
    OffDiagonalLawLipschitz (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T
      (max |abar| (|cbar| * ‖GX G‖)) where
  b t _ θ μ ϱ := by
    have e : abar • kerPerpProj G (tupleMean μ).1 - β₁ • ContinuousLinearMap.adjoint (GX G) θ.2.1
        - (abar • kerPerpProj G (tupleMean ϱ).1
          - β₁ • ContinuousLinearMap.adjoint (GX G) θ.2.1)
        = abar • kerPerpProj G ((tupleMean μ).1 - (tupleMean ϱ).1) := by
      rw [map_sub]; module
    simp only [benchCoeffs]
    rw [e, norm_smul, Real.norm_eq_abs]
    calc |abar| * ‖kerPerpProj G ((tupleMean μ).1 - (tupleMean ϱ).1)‖
        ≤ |abar| * w2H μ ϱ := mul_le_mul_of_nonneg_left
          ((norm_kerPerpProj_le G _).trans (norm_tupleMean_fst_sub_le μ ϱ)) (abs_nonneg _)
      _ ≤ max |abar| (|cbar| * ‖GX G‖) * w2H μ ϱ := mul_le_mul_of_nonneg_right
          (le_max_left _ _) (w2H_nonneg _ _)
  σ t _ θ μ ϱ := by
    simp only [benchCoeffs, sub_self, norm_zero]
    exact mul_nonneg (le_max_of_le_left (abs_nonneg _)) (w2H_nonneg _ _)
  h t _ θ μ ϱ := by
    simp only [benchCoeffs, sub_self, norm_zero]
    exact mul_nonneg (le_max_of_le_left (abs_nonneg _)) (w2H_nonneg _ _)
  f t _ θ μ ϱ := by
    have e : β₂ • GX G θ.1 + cbar • GX G (tupleMean μ).1
        - (β₂ • GX G θ.1 + cbar • GX G (tupleMean ϱ).1)
        = cbar • GX G ((tupleMean μ).1 - (tupleMean ϱ).1) := by
      rw [map_sub]; module
    simp only [benchCoeffs]
    rw [e, norm_smul, Real.norm_eq_abs]
    calc |cbar| * ‖GX G ((tupleMean μ).1 - (tupleMean ϱ).1)‖
        ≤ |cbar| * (‖GX G‖ * w2H μ ϱ) := mul_le_mul_of_nonneg_left
          (((GX G).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_tupleMean_fst_sub_le μ ϱ) (norm_nonneg _)))
          (abs_nonneg _)
      _ ≤ max |abar| (|cbar| * ‖GX G‖) * w2H μ ϱ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (w2H_nonneg _ _)

/-- **Assumption C.1, interior, for the benchmark**, with `L_μ = |ā| + |c̄| ‖G‖`. -/
theorem offDiagonalLawLipschitz_bench (T : ℝ) :
    OffDiagonalLawLipschitz (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T
      (benchLawLip G abar cbar) :=
  (offDiagonalLawLipschitz_bench_max T).mono (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (abs_nonneg _)))

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Assumption C.1, terminal, for the benchmark**:
`|g(x, ρ) − g(x, ρ')| ≤ |Ḡ| ‖G‖ W₂(ρ, ρ')`. -/
theorem terminalOffDiagonalLawLipschitz_bench :
    TerminalOffDiagonalLawLipschitz (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g
      (benchLawLipT G Gbar) := by
  intro x ρ ρ'
  have e : GX G x + Gbar • GX G (barycentre ρ) - (GX G x + Gbar • GX G (barycentre ρ'))
      = Gbar • GX G (barycentre ρ - barycentre ρ') := by
    rw [map_sub]; module
  simp only [benchCoeffs]
  rw [e, norm_smul, Real.norm_eq_abs, benchLawLipT, mul_assoc]
  exact mul_le_mul_of_nonneg_left (((GX G).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_barycentre_sub_le ρ ρ') (norm_nonneg _))) (abs_nonneg _)

end Benchmark

end APosteriori
