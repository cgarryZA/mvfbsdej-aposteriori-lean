/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.ProfileCharacter
import Dissertation.CoupledFBSDEJ.LevyFourierModes
import Dissertation.Aposteriori.ExpRemainder
/-!
# The Lévy exponent and the second moments of the sine-terminal benchmark

The sine-terminal benchmark is driven by a Brownian motion of volatility `σ₀` and the compensated
Poisson integral of a jump-size function `h` against a σ-finite intensity `ν` on a mark space
`E`, with frequency `k`. Its closed-form quantities are the Lévy exponent and the jump Fourier
mode

  `ψ(u) = -u² σ₀² / 2 + ∫ (e^{iuh} - 1 - iuh) dν`,   `γ_k = e^{ikh} - 1`,

and the two second moments `R = k² σ₀² + ∫ |γ_k|² dν` and `S = -k² σ₀² + ∫ γ_k² dν`. Since
`|∫ γ_k²| ≤ ∫ |γ_k|²`, the complex moment is dominated by the real one, `|S| ≤ R`.

## Main definitions

* `Dissertation.CoupledFBSDEJ.sineLevyExponent` — the Lévy exponent `ψ(u)`.
* `Dissertation.CoupledFBSDEJ.sineTailR`, `Dissertation.CoupledFBSDEJ.sineTailS` — the second
  moments `R` and `S`.

## Main statements

* `Dissertation.CoupledFBSDEJ.norm_sineTailS_le_sineTailR` — `|S| ≤ R`.

## Implementation notes

The definitions make sense for every jump-size function `h` and every intensity `ν`: an
integrand that is not integrable has integral `0`, which keeps `|S| ≤ R`. When `h ∈ L²(ν)` the
three integrands are integrable (`LevyStochCalc.Poisson.integrable_levyCharIntegrand`,
`Dissertation.CoupledFBSDEJ.memLp_jumpFourierMode_of_memLp`), and the integrals are the
benchmark's.
-/

namespace Dissertation.CoupledFBSDEJ

open MeasureTheory Filter Asymptotics Finset
open Dissertation.Aposteriori (expRemainder expRemainderC)
open LevyStochCalc.Poisson (levyCharIntegrand)

/-! ### The closed-form quantities of the benchmark -/

section Constants

variable {E : Type*} [MeasurableSpace E]

/-- The Lévy–Khintchine exponent `ψ(u) = -u² σ₀² / 2 + ∫ (e^{iuh} - 1 - iuh) dν` with volatility
`σ₀` and jump size `h` under the intensity `ν`. -/
noncomputable def sineLevyExponent (ν : Measure E) (h : E → ℝ) (σ₀ u : ℝ) : ℂ :=
  ((-(u ^ 2 * σ₀ ^ 2 / 2) : ℝ) : ℂ) + ∫ e, levyCharIntegrand u (h e) ∂ν

/-- The real second moment `R = k² σ₀² + ∫ |γ_k|² dν` at frequency `k`. -/
noncomputable def sineTailR (ν : Measure E) (h : E → ℝ) (σ₀ k : ℝ) : ℝ :=
  k ^ 2 * σ₀ ^ 2 + ∫ e, ‖jumpFourierMode h k e‖ ^ 2 ∂ν

/-- The complex second moment `S = -k² σ₀² + ∫ γ_k² dν` at frequency `k`. -/
noncomputable def sineTailS (ν : Measure E) (h : E → ℝ) (σ₀ k : ℝ) : ℂ :=
  ((-(k ^ 2 * σ₀ ^ 2) : ℝ) : ℂ) + ∫ e, jumpFourierMode h k e ^ 2 ∂ν

/-! ### Positivity -/

/-- **The complex second moment is dominated by the real one**, `|S| ≤ R`. -/
theorem norm_sineTailS_le_sineTailR (ν : Measure E) (h : E → ℝ) (σ₀ k : ℝ) :
    ‖sineTailS ν h σ₀ k‖ ≤ sineTailR ν h σ₀ k := by
  rw [sineTailS, sineTailR]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp_rw [norm_pow]

end Constants

end Dissertation.CoupledFBSDEJ
