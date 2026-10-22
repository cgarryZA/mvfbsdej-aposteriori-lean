/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSine
import APosteriori.TimeModulusExamples

/-!
# Assumptions 2.2, 2.3 and 6.4 for the sine-terminal benchmark

The sine-terminal benchmark of §8.1.3 of the a-posteriori paper has, on
`H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`, the coefficients

`b = 0`, `σ = σ₀`, `h = h₀`, `f = β₂ x`, `g(x, ρ) = a x + ε sin(k x)`.

They are time-independent and do not depend on the law. The only interior coefficient that
depends on the tuple is the driver, with `δf = β₂ δX`, so Assumption 2.3 holds at every pair of
points and laws with the interior constant `|β₂|`. Since `|sin u − sin v| ≤ |u − v|`,

`|g(x, ρ) − g(x', ρ')| ≤ (|a| + |ε| |k|) |x − x'|`,

which gives the terminal half of Assumption 2.3 with the terminal constant
`L_T = |a| + |ε| |k|`. The origin values are `0, σ₀, h₀, 0`, which gives Assumption 2.2, the
coefficients are continuous, which gives the joint Borel measurability of §2.3, and being
time-independent they satisfy Assumption 6.4 with `ω ≡ 0`.

## Main definitions

* `sineLipT` — the terminal Lipschitz constant `|a| + |ε| |k|`.

## Main statements

* `norm_toLp_sin_sub_le` — the coordinatewise map `x ↦ sin(k x)` is `|k|`-Lipschitz.
* `continuous_sine_g`, `norm_sine_g_sub_le` — continuity and the Lipschitz bound of `g`.
* `lipschitzCoefficients_sine`, `diagonalLipschitzH_sine` — Assumption 2.3, interior.
* `lipschitzTerminalP2_sine`, `terminalLipschitz_sine` — Assumption 2.3, terminal.
* `coeffOrigin_sine` — Assumption 2.2.
* `coeffBorelW2_sine` — the joint Borel measurability of §2.3.
* `timeIndependent_sine`, `coeffTimeRegular_sine` — Assumption 6.4, with `ω ≡ 0`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence

namespace APosteriori
open MVFBSDEJ APosteriori

/-! ### The coordinatewise sine -/

section Sin

variable {ι : Type*} [Fintype ι]

/-- **The coordinatewise map `x ↦ sin(k x)` on `ℝ^ι` is `|k|`-Lipschitz**:
`|sin(k x) − sin(k x')| ≤ |k| |x − x'|`, with the Euclidean norm on `ℝ^ι`. -/
theorem norm_toLp_sin_sub_le (k : ℝ) (x x' : EuclideanSpace ℝ ι) :
    ‖(WithLp.toLp 2 fun i => Real.sin (k * x i) : EuclideanSpace ℝ ι)
        - WithLp.toLp 2 fun i => Real.sin (k * x' i)‖
      ≤ |k| * ‖x - x'‖ := by
  have hsq : ‖(WithLp.toLp 2 fun i => Real.sin (k * x i) : EuclideanSpace ℝ ι)
        - WithLp.toLp 2 fun i => Real.sin (k * x' i)‖ ^ 2 ≤ (|k| * ‖x - x'‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      sq_abs]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [PiLp.sub_apply]
    have h := Real.abs_sin_sub_sin_le (k * x i) (k * x' i)
    rw [← mul_sub, abs_mul] at h
    calc (Real.sin (k * x i) - Real.sin (k * x' i)) ^ 2
        = |Real.sin (k * x i) - Real.sin (k * x' i)| ^ 2 := (sq_abs _).symm
      _ ≤ (|k| * |x i - x' i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = k ^ 2 * (x i - x' i) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Sin

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (β₂ a ε k : ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)

/-- The terminal Lipschitz constant of the sine-terminal benchmark, `|a| + |ε| |k|`. -/
noncomputable def sineLipT : ℝ :=
  |a| + |ε| * |k|

variable {ν β₂ a ε k σ₀ h₀}

/-- The terminal Lipschitz constant of the sine-terminal benchmark is nonnegative. -/
theorem sineLipT_nonneg : 0 ≤ sineLipT a ε k := by
  unfold sineLipT
  positivity

/-- **The terminal function of the sine-terminal benchmark is continuous** on `ℝ × P₂(ℝ)`:
`(x, ρ) ↦ a x + ε sin(k x)`. -/
theorem continuous_sine_g :
    Continuous fun p : EuclideanSpace ℝ (Fin 1) × P2W (EuclideanSpace ℝ (Fin 1)) =>
      (sineCoeffs ν β₂ a ε k σ₀ h₀).g p.1 p.2.toP2 := by
  simp only [sineCoeffs]
  fun_prop

/-- **The Lipschitz bound of the sine terminal function**:
`|g(x, ρ) − g(x', ρ')| ≤ (|a| + |ε| |k|) |x − x'|`, for all laws `ρ, ρ'`. -/
theorem norm_sine_g_sub_le (x x' : EuclideanSpace ℝ (Fin 1))
    (ρ ρ' : P2 (EuclideanSpace ℝ (Fin 1))) :
    ‖(sineCoeffs ν β₂ a ε k σ₀ h₀).g x ρ - (sineCoeffs ν β₂ a ε k σ₀ h₀).g x' ρ'‖
      ≤ sineLipT a ε k * ‖x - x'‖ := by
  simp only [sineCoeffs]
  set S : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i => Real.sin (k * x i)
  set S' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i => Real.sin (k * x' i)
  have e : a • x + ε • S - (a • x' + ε • S') = a • (x - x') + ε • (S - S') := by
    module
  rw [e]
  have hS : ‖S - S'‖ ≤ |k| * ‖x - x'‖ := norm_toLp_sin_sub_le k x x'
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, sineLipT]
  have := mul_le_mul_of_nonneg_left hS (abs_nonneg ε)
  nlinarith

/-- **Assumption 2.3, terminal, pointwise, for the sine-terminal benchmark**:
`|g(x, ρ) − g(x', ρ')| ≤ (|a| + |ε| |k|) (|x − x'| + W₂(ρ, ρ'))`. -/
theorem lipschitzTerminalP2_sine :
    LipschitzTerminalP2 (sineLipT a ε k) (sineCoeffs ν β₂ a ε k σ₀ h₀).g := by
  intro x x' ρ ρ'
  refine (norm_sine_g_sub_le x x' ρ ρ').trans ?_
  have := mul_nonneg (sineLipT_nonneg (a := a) (ε := ε) (k := k)) (w2P_nonneg ρ ρ')
  rw [mul_add]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- Assumption 2.3, terminal, along the diagonal, for the sine-terminal benchmark, with any
constant `L ≥ |a| + |ε| |k|`. -/
theorem terminalLipschitz_sine {L : ℝ} (hL : sineLipT a ε k ≤ L) :
    TerminalLipschitz ℱ P T L (sineCoeffs ν β₂ a ε k σ₀ h₀).g :=
  terminalLipschitz_of_lipschitzTerminalP2 fun x x' ρ ρ' =>
    (lipschitzTerminalP2_sine x x' ρ ρ').trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (norm_nonneg _) (w2P_nonneg _ _)))

/-- **The sine-terminal benchmark is time-independent.** -/
theorem timeIndependent_sine (T : ℝ) : TimeIndependent T (sineCoeffs ν β₂ a ε k σ₀ h₀) :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- **Assumption 2.3, interior, pointwise, for the sine-terminal benchmark**, with the
Hilbert-norm `W₂`: at every time, pair of points and pair of laws,
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ |β₂| (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(μ, μ'))`,
the only nonzero difference being `δf = β₂ δX`. -/
theorem lipschitzCoefficients_sine :
    LipschitzCoefficients |β₂|
      (w2H (HX := EuclideanSpace ℝ (Fin 1)) (HY := EuclideanSpace ℝ (Fin 1))
        (HZY := EuclideanSpace ℝ (Fin 1 × Fin 1)) (HUY := Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      (sineCoeffs ν β₂ a ε k σ₀ h₀).b (sineCoeffs ν β₂ a ε k σ₀ h₀).σ
      (sineCoeffs ν β₂ a ε k σ₀ h₀).h (sineCoeffs ν β₂ a ε k σ₀ h₀).f := by
  intro t θ θ' μ μ'
  simp only [sineCoeffs, sub_self, norm_zero, zero_add, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have h1 : ‖θ.1 - θ'.1‖ ≤ tupleNorm (θ - θ') + w2H μ μ' := by
    unfold tupleNorm
    simp only [Prod.fst_sub, Prod.snd_sub]
    have := norm_nonneg (θ.2.1 - θ'.2.1)
    have := norm_nonneg (θ.2.2.1 - θ'.2.2.1)
    have := norm_nonneg (θ.2.2.2 - θ'.2.2.2)
    have := w2H_nonneg μ μ'
    linarith
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **Assumption 2.2 for the sine-terminal benchmark**: the origin values are independent of the
time, hence square integrable over `[0, T]`. -/
theorem coeffOrigin_sine (T : ℝ) : CoeffOrigin T (sineCoeffs ν β₂ a ε k σ₀ h₀) :=
  originIntegrable_const T _ _ _ _

/-- **Assumption 6.4 for the sine-terminal benchmark**, with `ω ≡ 0`. -/
theorem coeffTimeRegular_sine (T : ℝ) : CoeffTimeRegular T (sineCoeffs ν β₂ a ε k σ₀ h₀) :=
  coeffTimeRegular_of_timeIndependent (timeIndependent_sine T)

/-- **Assumption 2.3, interior, along the diagonal, for the sine-terminal benchmark**, with the
Hilbert-norm `W₂` and any constant `L ≥ |β₂|`. -/
theorem diagonalLipschitzH_sine {L : ℝ} (hL : |β₂| ≤ L) :
    DiagonalLipschitzH ℱ P T L (sineCoeffs ν β₂ a ε k σ₀ h₀) :=
  Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
    (lipschitzCoefficients_sine t (Θ ω) (Θ' ω) _ _).trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (by unfold tupleNorm; positivity)
        (w2H_nonneg _ _)))

/-- **The joint Borel measurability of §2.3 for the sine-terminal benchmark**: the interior
coefficients are continuous on `[0, T] × H × P₂(H)`, with the Hilbert-norm `W₂` on `P₂(H)`, hence
Borel measurable there. -/
theorem coeffBorelW2_sine (T : ℝ) : CoeffBorelW2 T (sineCoeffs ν β₂ a ε k σ₀ h₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 1 1 1 × TupleP2WH ν 1 1 1
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  exact
    { b_meas := continuous_const.borel_measurable
      σ_meas := continuous_const.borel_measurable
      h_meas := continuous_const.borel_measurable
      f_meas := (hθ.fst.const_smul β₂).borel_measurable }

end APosteriori
