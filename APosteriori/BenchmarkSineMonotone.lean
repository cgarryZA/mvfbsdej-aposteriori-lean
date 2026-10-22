/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSineLip

/-!
# Assumption 2.5 for the sine-terminal benchmark

For the sine-terminal benchmark of §6.1.3 at `G = 1`, the drift vanishes and the diffusion and
jump coefficients are constant, so `δb = δσ = δh = 0`, while `δf = β₂ δX`. The interior pairing
is therefore, pointwise,

`⟨δb, δY⟩ + ⟨δσ, δZ⟩_F + ⟨−δf, δX⟩ + ⟨δh, δU⟩_{L²(ν)} = −β₂ |δX|²`,

which is the dissipation at `β₁ = 0`: the interior inequality of Assumption 2.5 holds with equality,
with `β₁ = 0` and the given `β₂`.

For the terminal function `g(x) = a x + ε sin(k x)`, the bound `|sin u − sin v| ≤ |u − v|`
gives, pointwise,

`⟨g(x) − g(x'), x − x'⟩ ≥ (a − |ε| |k|) |x − x'|²`,

hence the terminal inequality of Assumption 2.5 with `G = 1` and `α = a − |ε| |k|`; for
`ε, k ≥ 0` this is the constant `α = a − ε k` of the paper. In the square case `n = m = 1` the
pattern `(α, 0, β₂)` is admissible as soon as `α > 0` and `β₂ > 0`, which places the benchmark in
the `β₁ = 0` branch of Assumption 2.5.

## Main statements

* `interiorPairing_sine`, `dissipation_sine` — the interior pairing and the dissipation at
  `β₁ = 0`, both `−β₂ |δX|²`.
* `diagonalMonotone_sine` — the interior inequality of Assumption 2.5 with `G = 1`, `β₁ = 0` and
  `β₂`.
* `inner_sine_g_sub_ge`, `integral_inner_sine_g_ge` — the terminal pairing is at least
  `(a − |ε| |k|) |δX|²`, pointwise and in expectation.
* `terminalMonotone_sine` — the terminal half with `α = a − |ε| |k|`.
* `constants_sine` — the constants `(a − |ε| |k|, 0, β₂)` are admissible.
* `assumption25_sine`, `assumption25_sine_of_nonneg` — Assumption 2.5 holds for the sine-terminal
  benchmark.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}

/-! ### The interior pairing -/

section Interior

/-- **The interior pairing of the sine-terminal benchmark at `G = 1`**, pointwise:
`⟨δb, δY⟩ + ⟨δσ, δZ⟩_F + ⟨−δf, δX⟩ + ⟨δh, δU⟩_{L²(ν)} = −β₂ |δX|²`. -/
theorem interiorPairing_sine (t : ℝ) (θ θ' : TupleH ν 1 1 1) (μ μ' : P2 (TupleH ν 1 1 1)) :
    interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (sineCoeffs ν β₂ a ε k σ₀ h₀) t θ θ' μ μ')
      = -β₂ * ‖θ.1 - θ'.1‖ ^ 2 := by
  simp only [interiorPairing, diagDiff, sineCoeffs, GX_one, ContinuousLinearMap.id_apply,
    sub_self, inner_zero_left, zero_add, add_zero, ← smul_sub, inner_neg_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- **The dissipation of the sine-terminal benchmark at `G = 1` and `β₁ = 0`** is
`−β₂ |δX|²`. -/
theorem dissipation_sine (t : ℝ) (θ θ' : TupleH ν 1 1 1) (μ μ' : P2 (TupleH ν 1 1 1)) :
    dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) 0 β₂
        (diagDiff (sineCoeffs ν β₂ a ε k σ₀ h₀) t θ θ' μ μ')
      = -β₂ * ‖θ.1 - θ'.1‖ ^ 2 := by
  simp only [dissipation, diagDiff, GX_one, ContinuousLinearMap.id_apply, neg_zero, zero_mul,
    zero_sub]
  ring

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The interior inequality of Assumption 2.5 for the sine-terminal benchmark**, with `G = 1`,
`β₁ = 0` and `β₂`, with equality:
`𝔼[⟨δb, δY⟩ + ⟨δσ, δZ⟩_F + ⟨−δf, δX⟩ + ⟨δh, δU⟩_{L²(ν)}] = −β₂ 𝔼|δX|²`. -/
theorem diagonalMonotone_sine {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} :
    DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 β₂
      (sineCoeffs ν β₂ a ε k σ₀ h₀) :=
  Eventually.of_forall fun t Θ Θ' _ _ _ _ => le_of_eq (integral_congr_ae
    (Eventually.of_forall fun ω => by simp only [interiorPairing_sine, dissipation_sine]))

end Interior

/-! ### The terminal half -/

section Terminal

/-- **The terminal pairing of the sine-terminal benchmark, pointwise**: for all points and laws,
`⟨g(x, ρ) − g(x', ρ'), x − x'⟩ ≥ (a − |ε| |k|) |x − x'|²`. -/
theorem inner_sine_g_sub_ge (x x' : EuclideanSpace ℝ (Fin 1))
    (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))) :
    (a - |ε| * |k|) * ‖x - x'‖ ^ 2
      ≤ inner ℝ ((sineCoeffs ν β₂ a ε k σ₀ h₀).g x ρ - (sineCoeffs ν β₂ a ε k σ₀ h₀).g x' ρ')
        (x - x') := by
  simp only [sineCoeffs]
  set S : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i => Real.sin (k * x i)
  set S' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i => Real.sin (k * x' i)
  have e : a • x + ε • S - (a • x' + ε • S') = a • (x - x') + ε • (S - S') := by
    module
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hS : ‖S - S'‖ ≤ |k| * ‖x - x'‖ := norm_toLp_sin_sub_le k x x'
  have hi : |inner ℝ (S - S') (x - x')| ≤ ‖S - S'‖ * ‖x - x'‖ := abs_real_inner_le_norm _ _
  have h1 : |ε * inner ℝ (S - S') (x - x')| ≤ |ε| * |k| * ‖x - x'‖ ^ 2 := by
    rw [abs_mul]
    calc |ε| * |inner ℝ (S - S') (x - x')| ≤ |ε| * (‖S - S'‖ * ‖x - x'‖) :=
          mul_le_mul_of_nonneg_left hi (abs_nonneg ε)
      _ ≤ |ε| * (|k| * ‖x - x'‖ * ‖x - x'‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
            (abs_nonneg ε)
      _ = |ε| * |k| * ‖x - x'‖ ^ 2 := by ring
  have h2 := neg_abs_le (ε * inner ℝ (S - S') (x - x'))
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- **The terminal pairing of the sine-terminal benchmark is integrable**: for square-integrable
`ξ, ξ'` and any laws `ρ, ρ'`, `ω ↦ ⟨g(ξ, ρ) − g(ξ', ρ'), ξ − ξ'⟩` is integrable, being bounded
by `(|a| + |ε| |k|) |ξ − ξ'|²`. -/
theorem integrable_inner_sine_g_sub {ξ ξ' : Ω → EuclideanSpace ℝ (Fin 1)} (hξ : MemLp ξ 2 P)
    (hξ' : MemLp ξ' 2 P) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))) :
    Integrable (fun ω => inner ℝ ((sineCoeffs ν β₂ a ε k σ₀ h₀).g (ξ ω) ρ
      - (sineCoeffs ν β₂ a ε k σ₀ h₀).g (ξ' ω) ρ') (ξ ω - ξ' ω)) P := by
  have hd : MemLp (fun ω => ξ ω - ξ' ω) 2 P := hξ.sub hξ'
  have hc : ∀ ρ : P2 (EuclideanSpace ℝ (Fin 1)),
      Continuous fun x => (sineCoeffs ν β₂ a ε k σ₀ h₀).g x ρ := fun ρ => by
    simp only [sineCoeffs]
    fun_prop
  have hm : AEStronglyMeasurable (fun ω => inner ℝ ((sineCoeffs ν β₂ a ε k σ₀ h₀).g (ξ ω) ρ
      - (sineCoeffs ν β₂ a ε k σ₀ h₀).g (ξ' ω) ρ') (ξ ω - ξ' ω)) P :=
    (((hc ρ).comp_aestronglyMeasurable hξ.aestronglyMeasurable).sub
      ((hc ρ').comp_aestronglyMeasurable hξ'.aestronglyMeasurable)).inner hd.aestronglyMeasurable
  refine ((hd.integrable_norm_pow two_ne_zero).const_mul (sineLipT a ε k)).mono' hm
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖(sineCoeffs ν β₂ a ε k σ₀ h₀).g (ξ ω) ρ - (sineCoeffs ν β₂ a ε k σ₀ h₀).g (ξ' ω) ρ'‖
        * ‖ξ ω - ξ' ω‖
      ≤ sineLipT a ε k * ‖ξ ω - ξ' ω‖ * ‖ξ ω - ξ' ω‖ :=
        mul_le_mul_of_nonneg_right (norm_sine_g_sub_le _ _ _ _) (norm_nonneg _)
    _ = sineLipT a ε k * ‖ξ ω - ξ' ω‖ ^ 2 := by ring

omit [IsProbabilityMeasure P] in
/-- **The expected terminal pairing of the sine-terminal benchmark**: for square-integrable
`ξ, ξ'` and any laws `ρ, ρ'`,
`𝔼⟨g(ξ, ρ) − g(ξ', ρ'), ξ − ξ'⟩ ≥ (a − |ε| |k|) 𝔼|ξ − ξ'|²`. -/
theorem integral_inner_sine_g_ge {ξ ξ' : Ω → EuclideanSpace ℝ (Fin 1)} (hξ : MemLp ξ 2 P)
    (hξ' : MemLp ξ' 2 P) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))) :
    (a - |ε| * |k|) * ∫ ω, ‖ξ ω - ξ' ω‖ ^ 2 ∂P
      ≤ ∫ ω, inner ℝ ((sineCoeffs ν β₂ a ε k σ₀ h₀).g (ξ ω) ρ
        - (sineCoeffs ν β₂ a ε k σ₀ h₀).g (ξ' ω) ρ') (ξ ω - ξ' ω) ∂P := by
  rw [← integral_const_mul]
  exact integral_mono (((hξ.sub hξ').integrable_norm_pow two_ne_zero).const_mul _)
    (integrable_inner_sine_g_sub hξ hξ' ρ ρ') fun ω => inner_sine_g_sub_ge _ _ _ _

/-- **Assumption 2.5, terminal, for the sine-terminal benchmark**, with `G = 1` and
`α = a − |ε| |k|`: `(a − |ε| |k|) 𝔼|δX_T|² ≤ 𝔼⟨δg_T, δX_T⟩`. -/
theorem terminalMonotone_sine {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} :
    TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - |ε| * |k|)
      (sineCoeffs ν β₂ a ε k σ₀ h₀).g := by
  intro ξ ξ' _ _ hξ hξ'
  simp only [GX_one, ContinuousLinearMap.id_apply]
  exact integral_inner_sine_g_ge hξ hξ' _ _

end Terminal

/-! ### Assumption 2.5 -/

section Assumption25

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The sine-terminal benchmark's constants are admissible**: at `n = m = 1`, with
`a − |ε| |k| > 0` and `β₂ > 0`, the pattern `(a − |ε| |k|, 0, β₂)` meets the conditions of
Assumption 2.5. -/
theorem constants_sine (hα : 0 < a - |ε| * |k|) (hβ₂ : 0 < β₂) :
    Constants 1 1 (a - |ε| * |k|) 0 β₂ :=
  Constants.square hα.le le_rfl hβ₂.le (by rwa [add_zero]) (by rwa [zero_add])

/-- **Assumption 2.5 holds for the sine-terminal benchmark.** For `a − |ε| |k| > 0` and
`β₂ > 0`, with `G = 1`, the constants `(α, β₁, β₂) = (a − |ε| |k|, 0, β₂)` are admissible, and
the interior and terminal inequalities of Assumption 2.5 hold with them along the diagonal. -/
theorem assumption25_sine {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
    (hα : 0 < a - |ε| * |k|) (hβ₂ : 0 < β₂) :
    Constants 1 1 (a - |ε| * |k|) 0 β₂
      ∧ DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 β₂
          (sineCoeffs ν β₂ a ε k σ₀ h₀)
      ∧ TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - |ε| * |k|)
          (sineCoeffs ν β₂ a ε k σ₀ h₀).g :=
  ⟨constants_sine hα hβ₂, diagonalMonotone_sine, terminalMonotone_sine⟩

/-- **Assumption 2.5 for the sine-terminal benchmark in the form of the paper.** For `ε, k ≥ 0`,
`α = a − ε k > 0` and `β₂ > 0`, with `G = 1`, the constants `(α, 0, β₂)` are admissible, and the
interior and terminal inequalities of Assumption 2.5 hold with them along the diagonal. -/
theorem assumption25_sine_of_nonneg {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
    (hε : 0 ≤ ε) (hk : 0 ≤ k) (hα : 0 < a - ε * k) (hβ₂ : 0 < β₂) :
    Constants 1 1 (a - ε * k) 0 β₂
      ∧ DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 β₂
          (sineCoeffs ν β₂ a ε k σ₀ h₀)
      ∧ TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - ε * k)
          (sineCoeffs ν β₂ a ε k σ₀ h₀).g := by
  have h := assumption25_sine (ℱ := ℱ) (P := P) (T := T) (ν := ν) (β₂ := β₂) (a := a)
    (ε := ε) (k := k) (σ₀ := σ₀) (h₀ := h₀)
    (by rwa [abs_of_nonneg hε, abs_of_nonneg hk]) hβ₂
  rwa [abs_of_nonneg hε, abs_of_nonneg hk] at h

end Assumption25

end APosteriori
