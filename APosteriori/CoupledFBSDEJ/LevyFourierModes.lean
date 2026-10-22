/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.L2Space
import APosteriori.CoupledFBSDEJ.LevyGridDrivers
import LevyStochCalc.Brownian.AugmentedFiltration
import LevyStochCalc.Probability.IndepJoin
import LevyStochCalc.Driver.CellProfileStep
import LevyStochCalc.Poisson.CompensatedProfileMoments
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import LevyStochCalc.Driver.Existence

/-!
# The jump Fourier mode of a mark function

For a real mark function `h` and a frequency `k`, the jump Fourier mode `γ_k(e) = e^{ikh(e)} - 1`
has real part `cos (k h) - 1` and imaginary part `sin (k h)`, and `|γ_k| ≤ |k| |h|`, so
`γ_k ∈ L²(ν)` whenever `h ∈ L²(ν)`. It enters the one-step moments of the sine-terminal
benchmark.

## Main definitions

* `APosteriori.CoupledFBSDEJ.jumpFourierMode` — the jump Fourier mode `γ_k = e^{ikh} - 1`.

## Main statements

* `APosteriori.CoupledFBSDEJ.jumpFourierMode_re`,
  `APosteriori.CoupledFBSDEJ.jumpFourierMode_im` — the real and imaginary parts.
* `APosteriori.CoupledFBSDEJ.norm_jumpFourierMode_le_abs_mul` — `|γ_k| ≤ |k| |h|`.
* `APosteriori.CoupledFBSDEJ.memLp_jumpFourierMode_of_memLp` — `γ_k ∈ L²(ν)` when `h ∈ L²(ν)`.
-/

universe u v w

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver APosteriori.OneStep
open scoped Real

section FourierMode

variable {E : Type v}

/-- The jump Fourier mode `γ_k(e) = e^{ikh(e)} - 1` of a real mark function `h` at frequency
`k`. -/
noncomputable def jumpFourierMode (h : E → ℝ) (k : ℝ) (e : E) : ℂ :=
  Complex.exp (Complex.I * ↑(k * h e)) - 1

/-- The real part of the jump Fourier mode is `cos (k h) - 1`. -/
theorem jumpFourierMode_re (h : E → ℝ) (k : ℝ) (e : E) :
    (jumpFourierMode h k e).re = Real.cos (k * h e) - 1 := by
  rw [jumpFourierMode, Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the jump Fourier mode is `sin (k h)`. -/
theorem jumpFourierMode_im (h : E → ℝ) (k : ℝ) (e : E) :
    (jumpFourierMode h k e).im = Real.sin (k * h e) := by
  rw [jumpFourierMode, Complex.sub_im, Complex.one_im, mul_comm, Complex.exp_ofReal_mul_I_im,
    sub_zero]

/-- **The jump Fourier mode is bounded by `|k| |h|`.** -/
theorem norm_jumpFourierMode_le_abs_mul (h : E → ℝ) (k : ℝ) (e : E) :
    ‖jumpFourierMode h k e‖ ≤ |k| * |h e| := by
  rw [← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **The jump Fourier mode of a square-integrable mark function is square-integrable.** -/
theorem memLp_jumpFourierMode_of_memLp [MeasurableSpace E] {ν : Measure E} {h : E → ℝ}
    (hh : MemLp h 2 ν) (k : ℝ) :
    MemLp (jumpFourierMode h k) 2 ν := by
  have hc : Continuous fun x : ℝ => Complex.exp (Complex.I * ↑(k * x)) - 1 := by fun_prop
  refine (hh.const_mul k).of_le (hc.comp_aestronglyMeasurable hh.1)
    (Filter.Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact norm_jumpFourierMode_le_abs_mul h k e

end FourierMode

end APosteriori.CoupledFBSDEJ
