/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkSineRemainder
import Dissertation.CoupledFBSDEJ.SineTailConstants

/-!
# The second moments of the one-step remainder of the sine-terminal benchmark

For the sine-terminal benchmark of §8.1.3 write `γ = e^{ikh₀} − 1`, whose real and imaginary
parts `ℜγ = cos(k h₀) − 1` and `ℑγ = sin(k h₀)` lie in `L²(ν)`, and

`R = k² σ₀² + ∫ |γ|² dν = k² σ₀² + ‖ℜγ‖² + ‖ℑγ‖²`,
`S = −k² σ₀² + ∫ γ² dν = −k² σ₀² + ‖ℜγ‖² − ‖ℑγ‖² + 2i ⟪ℜγ, ℑγ⟫`.

Since `e^{2ikx} − 1 − 2ikx = 2 (e^{ikx} − 1 − ikx) + (e^{ikx} − 1)²`, the Lévy exponent satisfies
`ψ(2k) = 2ψ(k) + S`, and `ℜψ(k) = −R / 2`; so the one-step characteristic factor
`φ(u) = exp (τ ψ(u))` has `φ(2k) = φ(k)² e^{τS}` and `|φ(k)|² = e^{−τR}`.

The one-step remainder `Rᵢ = e^{ikξᵢ} − φ − φ (i k σ₀ ΔWᵢ + J(ℜγ) + i J(ℑγ))` is centred and
uncorrelated with the first chaos of the cell, so its pairing with itself or with its conjugate
reduces to its pairing with `e^{ikξᵢ}` or `e^{−ikξᵢ}`. With `E[e^{ikξᵢ} j h] = τ (i k σ₀ z +
∫ γ u dν) φ` for `h = (z, u)` this gives, with `E₂(z) = e^z − 1 − z`,

`E[Rᵢ²] = φ(k)² E₂(τS)`,   `E|Rᵢ|² = |φ(k)|² E₂(τR)`.

The second moments coincide, `S = R`, exactly when `k σ₀ = 0` and `sin(k h₀) = 0` `ν`-almost
everywhere.

## Main statements

* `sineTailR_eq_inner`, `sineTailS_eq_inner` — `R` and `S` through `ℜγ` and `ℑγ`.
* `sineStepChar_two_mul` — `φ(2k) = φ(k)² e^{τS}`.
* `norm_sineStepChar_sq` — `|φ(k)|² = e^{−τR}`.
* `integral_sineCellRem_sq` — `E[Rᵢ²] = φ(k)² E₂(τS)`.
* `integral_norm_sineCellRem_sq` — `E|Rᵢ|² = |φ(k)|² E₂(τR)`.
* `sineTailS_eq_sineTailR_iff` — `S = R` if and only if `k σ₀ = 0` and `sin(k h₀) = 0`
  `ν`-almost everywhere.
* `sineTailS_ne_sineTailR` — `S ≠ R` for `k ≠ 0` and either `σ₀ ≠ 0` or `sin(k h₀)` not
  `ν`-almost everywhere zero.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver
  Dissertation.OneStep Dissertation.WellPosedness.Enlarged
open scoped ComplexConjugate
open Dissertation.Aposteriori (expRemainder expRemainderC)

/-- The norm of `e^{ix}` is one. -/
private theorem norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `e^{ix} = cos x + i sin x` for real `x`. -/
private theorem exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- The integral of a combination `F − G − b (c J₁ + J₂ + d J₃)` of integrable functions. -/
private theorem integral_combo {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F G J₁ J₂ J₃ : Ω → ℂ} (hF : Integrable F P) (hG : Integrable G P) (h₁ : Integrable J₁ P)
    (h₂ : Integrable J₂ P) (h₃ : Integrable J₃ P) (b c d : ℂ) :
    ∫ ω, (F ω - G ω - b * (c * J₁ ω + J₂ ω + d * J₃ ω)) ∂P
      = (∫ ω, F ω ∂P) - (∫ ω, G ω ∂P)
        - b * (c * (∫ ω, J₁ ω ∂P) + (∫ ω, J₂ ω ∂P) + d * ∫ ω, J₃ ω ∂P) := by
  have i1 : Integrable (fun ω => F ω - G ω) P := hF.sub hG
  have i2 : Integrable (fun ω => c * J₁ ω) P := h₁.const_mul c
  have i3 : Integrable (fun ω => d * J₃ ω) P := h₃.const_mul d
  have i4 : Integrable (fun ω => c * J₁ ω + J₂ ω) P := i2.add h₂
  have i5 : Integrable (fun ω => c * J₁ ω + J₂ ω + d * J₃ ω) P := i4.add i3
  rw [integral_sub i1 (i5.const_mul b), integral_sub hF hG, integral_const_mul,
    integral_add i4 i3, integral_add i2 h₂, integral_const_mul, integral_const_mul]

/-- A square-integrable `R`, centred and uncorrelated with square-integrable `J₁, J₂, J₃`, pairs
with `G − b − b' (c₁ J₁ + J₂ + c₃ J₃)` as with `G`. -/
private theorem integral_mul_sub_combo {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {R G J₁ J₂ J₃ : Ω → ℂ} (hR : MemLp R 2 P) (hG : MemLp G 2 P)
    (h₁ : MemLp J₁ 2 P) (h₂ : MemLp J₂ 2 P) (h₃ : MemLp J₃ 2 P) (hR0 : ∫ ω, R ω ∂P = 0)
    (hR₁ : ∫ ω, J₁ ω * R ω ∂P = 0) (hR₂ : ∫ ω, J₂ ω * R ω ∂P = 0)
    (hR₃ : ∫ ω, J₃ ω * R ω ∂P = 0) (b b' c₁ c₃ : ℂ) :
    ∫ ω, R ω * (G ω - b - b' * (c₁ * J₁ ω + J₂ ω + c₃ * J₃ ω)) ∂P = ∫ ω, R ω * G ω ∂P := by
  have hpt : ∀ ω, R ω * (G ω - b - b' * (c₁ * J₁ ω + J₂ ω + c₃ * J₃ ω))
      = R ω * G ω - b * R ω - b' * (c₁ * (J₁ ω * R ω) + J₂ ω * R ω + c₃ * (J₃ ω * R ω)) :=
    fun ω => by ring
  have iRG : Integrable (fun ω => R ω * G ω) P := hR.integrable_mul hG
  have i₁ : Integrable (fun ω => J₁ ω * R ω) P := h₁.integrable_mul hR
  have i₂ : Integrable (fun ω => J₂ ω * R ω) P := h₂.integrable_mul hR
  have i₃ : Integrable (fun ω => J₃ ω * R ω) P := h₃.integrable_mul hR
  simp_rw [hpt]
  rw [integral_combo iRG ((hR.integrable one_le_two).const_mul b) i₁ i₂ i₃, integral_const_mul,
    hR0, hR₁, hR₂, hR₃]
  ring

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ

/-! ### The second moments `R` and `S` -/

section Constants

variable {E : Type*} [MeasurableSpace E] (ν : Measure E)
  (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (σ k : ℝ)

/-- The pairing in `L²(ν)` of two elements through functions they equal `ν`-almost
everywhere. -/
private theorem inner_eq_integral_of_ae_eq {f g : Lp ℝ 2 ν} {f' g' : E → ℝ}
    (hf : (f : E → ℝ) =ᵐ[ν] f') (hg : (g : E → ℝ) =ᵐ[ν] g') :
    inner ℝ f g = ∫ e, f' e * g' e ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with e h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- **The real second moment through the jump profile**:
`R = k² σ² + ‖cos(k h₀) − 1‖² + ‖sin(k h₀)‖²`. -/
theorem sineTailR_eq_inner :
    sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) σ k
      = k ^ 2 * σ ^ 2 + inner ℝ (sineGammaRe ν h₀ k) (sineGammaRe ν h₀ k)
        + inner ℝ (sineGammaIm ν h₀ k) (sineGammaIm ν h₀ k) := by
  have hre := memLp_sineGammaRe ν h₀ k
  have him := memLp_sineGammaIm ν h₀ k
  have i1 : Integrable (fun e => (Real.cos (k * (lpCoord ν 0 h₀ : E → ℝ) e) - 1)
      * (Real.cos (k * (lpCoord ν 0 h₀ : E → ℝ) e) - 1)) ν := hre.integrable_mul hre
  have i2 : Integrable (fun e => Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e)
      * Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e)) ν := him.integrable_mul him
  rw [inner_eq_integral_of_ae_eq ν (coeFn_sineGammaRe ν h₀ k) (coeFn_sineGammaRe ν h₀ k),
    inner_eq_integral_of_ae_eq ν (coeFn_sineGammaIm ν h₀ k) (coeFn_sineGammaIm ν h₀ k),
    add_assoc, ← integral_add i1 i2, sineTailR]
  congr 2
  funext e
  rw [Complex.sq_norm, Complex.normSq_apply, jumpFourierMode_re, jumpFourierMode_im]

/-- **The complex second moment through the jump profile**:
`S = −k² σ² + ‖cos(k h₀) − 1‖² − ‖sin(k h₀)‖² + 2i ⟪cos(k h₀) − 1, sin(k h₀)⟫`. -/
theorem sineTailS_eq_inner :
    sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) σ k
      = ((-(k ^ 2 * σ ^ 2) + inner ℝ (sineGammaRe ν h₀ k) (sineGammaRe ν h₀ k)
          - inner ℝ (sineGammaIm ν h₀ k) (sineGammaIm ν h₀ k) : ℝ) : ℂ)
        + Complex.I * ((2 * inner ℝ (sineGammaRe ν h₀ k) (sineGammaIm ν h₀ k) : ℝ) : ℂ) := by
  set c : E → ℝ := fun e => Real.cos (k * (lpCoord ν 0 h₀ : E → ℝ) e) - 1 with hc_def
  set s : E → ℝ := fun e => Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e) with hs_def
  have hc : MemLp c 2 ν := memLp_sineGammaRe ν h₀ k
  have hs : MemLp s 2 ν := memLp_sineGammaIm ν h₀ k
  have icc : Integrable (fun e => c e * c e) ν := hc.integrable_mul hc
  have iss : Integrable (fun e => s e * s e) ν := hs.integrable_mul hs
  have ics : Integrable (fun e => c e * s e) ν := hc.integrable_mul hs
  have i1 : Integrable (fun e => c e * c e - s e * s e) ν := icc.sub iss
  have i2 : Integrable (fun e => 2 * (c e * s e)) ν := ics.const_mul 2
  have hpt : ∀ e, jumpFourierMode (lpCoord ν 0 h₀ : E → ℝ) k e ^ 2
      = ((c e * c e - s e * s e : ℝ) : ℂ) + Complex.I * ((2 * (c e * s e) : ℝ) : ℂ) := fun e => by
    rw [jumpFourierMode, exp_I_mul_ofReal]
    simp only [hc_def, hs_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    linear_combination (Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e) : ℂ) ^ 2 * Complex.I_sq
  rw [sineTailS]
  simp_rw [hpt]
  rw [integral_add i1.ofReal (i2.ofReal.const_mul _), integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal, integral_sub icc iss, integral_const_mul,
    inner_eq_integral_of_ae_eq ν (coeFn_sineGammaRe ν h₀ k) (coeFn_sineGammaRe ν h₀ k),
    inner_eq_integral_of_ae_eq ν (coeFn_sineGammaIm ν h₀ k) (coeFn_sineGammaIm ν h₀ k),
    inner_eq_integral_of_ae_eq ν (coeFn_sineGammaRe ν h₀ k) (coeFn_sineGammaIm ν h₀ k)]
  push_cast
  ring

/-- The real part of the Lévy–Khintchine integrand is `cos (u x) − 1`. -/
private theorem re_levyCharIntegrand_eq (u x : ℝ) :
    (Poisson.levyCharIntegrand u x).re = Real.cos (u * x) - 1 := by
  rw [Poisson.levyCharIntegrand, Complex.sub_re, Complex.sub_re, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re]
  simp

/-- The real part of the Lévy exponent is `−R / 2`. -/
private theorem re_sineLevyExponent_eq {h : E → ℝ} (hh : MemLp h 2 ν) :
    (sineLevyExponent ν h σ k).re = -(sineTailR ν h σ k / 2) := by
  have hi := Poisson.integrable_levyCharIntegrand (ν := ν) k hh
  have hpt : ∀ e, ‖jumpFourierMode h k e‖ ^ 2
      = -2 * (Poisson.levyCharIntegrand k (h e)).re := by
    intro e
    rw [re_levyCharIntegrand_eq, Complex.sq_norm, Complex.normSq_apply, jumpFourierMode_re,
      jumpFourierMode_im]
    nlinarith [Real.sin_sq_add_cos_sq (k * h e)]
  rw [sineLevyExponent, sineTailR, Complex.add_re, Complex.ofReal_re, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ hi]
  simp_rw [hpt]
  rw [integral_const_mul]
  simp only [Complex.reCLM_apply]
  ring

/-- The Lévy exponent at the doubled frequency is `ψ(2k) = 2ψ(k) + S`. -/
private theorem sineLevyExponent_double {h : E → ℝ} (hh : MemLp h 2 ν) :
    sineLevyExponent ν h σ (2 * k) = 2 * sineLevyExponent ν h σ k + sineTailS ν h σ k := by
  have hi := Poisson.integrable_levyCharIntegrand (ν := ν) k hh
  have hγ := memLp_jumpFourierMode_of_memLp hh k
  have hγ2 : Integrable (fun e => jumpFourierMode h k e ^ 2) ν := by
    simpa only [sq, Pi.mul_def] using hγ.integrable_mul hγ
  have hpt : ∀ e, Poisson.levyCharIntegrand (2 * k) (h e)
      = 2 * Poisson.levyCharIntegrand k (h e) + jumpFourierMode h k e ^ 2 := by
    intro e
    have hexp : Complex.exp (Complex.I * ((2 * k * h e : ℝ) : ℂ))
        = Complex.exp (Complex.I * ((k * h e : ℝ) : ℂ)) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [Poisson.levyCharIntegrand, jumpFourierMode]
    rw [hexp]
    push_cast
    ring
  rw [sineLevyExponent, sineLevyExponent, sineTailS]
  simp_rw [hpt]
  rw [integral_add (hi.const_mul 2) hγ2, integral_const_mul]
  push_cast
  ring

variable {ν} (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))

/-- **The characteristic factor at the doubled frequency**: `φ(2k) = φ(k)² e^{τS}`. -/
theorem sineStepChar_two_mul (τ : ℝ) :
    sineStepChar ν σ₀ h₀ τ (2 * k)
      = sineStepChar ν σ₀ h₀ τ k ^ 2
        * Complex.exp ((τ : ℂ) * sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k) := by
  rw [sineStepChar, sineStepChar, sineLevyExponent_double ν _ _ (Lp.memLp _),
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The modulus of the characteristic factor**: `|φ(k)|² = e^{−τR}`. -/
theorem norm_sineStepChar_sq (τ : ℝ) :
    ‖sineStepChar ν σ₀ h₀ τ k‖ ^ 2
      = Real.exp (-(τ * sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k)) := by
  rw [sineStepChar, Complex.norm_exp, Complex.re_ofReal_mul,
    re_sineLevyExponent_eq ν _ _ (Lp.memLp _), ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

variable {σ₀}

/-- **The degenerate set of the sine-terminal benchmark.** The second moments coincide, `S = R`,
exactly when `k σ = 0` and `sin(k h₀) = 0` `ν`-almost everywhere. -/
theorem sineTailS_eq_sineTailR_iff :
    sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) σ k = (sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) σ k : ℂ)
      ↔ k * σ = 0 ∧ ∀ᵐ e ∂ν, Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e) = 0 := by
  have hii := real_inner_self_nonneg (x := sineGammaIm ν h₀ k)
  have hIm0 : sineGammaIm ν h₀ k = 0
      ↔ ∀ᵐ e ∂ν, Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    constructor
    · intro h0
      filter_upwards [h0, coeFn_sineGammaIm ν h₀ k] with e h1 h2
      rw [← h2, h1, Pi.zero_apply]
    · intro h0
      filter_upwards [h0, coeFn_sineGammaIm ν h₀ k] with e h1 h2
      rw [h2, h1, Pi.zero_apply]
  rw [sineTailS_eq_inner, sineTailR_eq_inner, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, one_mul, sub_zero,
    add_zero, zero_add, mul_zero]
  constructor
  · rintro ⟨h1, -⟩
    have hk : (k * σ) ^ 2 = 0 := by nlinarith [sq_nonneg (k * σ)]
    have hi0 : inner ℝ (sineGammaIm ν h₀ k) (sineGammaIm ν h₀ k) = 0 := by
      nlinarith [sq_nonneg (k * σ)]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hk, hIm0.mp (inner_self_eq_zero.mp hi0)⟩
  · rintro ⟨hk, hs⟩
    have h0 : sineGammaIm ν h₀ k = 0 := hIm0.mpr hs
    have hk2 : k ^ 2 * σ ^ 2 = 0 := by rw [← mul_pow, hk, zero_pow two_ne_zero]
    rw [h0, inner_zero_left, inner_zero_right, hk2]
    constructor <;> ring

/-- **Nondegeneracy of the sine-terminal benchmark.** For `k ≠ 0` and either `σ ≠ 0` or
`sin(k h₀)` not `ν`-almost everywhere zero, the second moments differ, `S ≠ R`. -/
theorem sineTailS_ne_sineTailR (hk : k ≠ 0)
    (hnd : σ ≠ 0 ∨ ¬ ∀ᵐ e ∂ν, Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e) = 0) :
    sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) σ k
      ≠ (sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) σ k : ℂ) := by
  rw [Ne, sineTailS_eq_sineTailR_iff]
  rintro ⟨hkσ, hs⟩
  rcases hnd with hσ | hs'
  · exact hσ ((mul_eq_zero.mp hkσ).resolve_left hk)
  · exact hs' hs

end Constants

/-! ### The second moments of the remainder -/

section Moments

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] (D : LevyDriver.{u, v, w} P 1 ν)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (k : ℝ)
  {τ : ℝ} (hτ : 0 < τ) (i : ℕ)
include hτ

/-- The character `e^{ikξᵢ}` of the forward cell map against the first chaos of the cell:
`E[e^{ikξᵢ} j h] = τ (i k σ₀ z + ⟪u, ℜγ⟫ + i ⟪u, ℑγ⟫) φ` for `h = (z, u)`. -/
private theorem integral_exp_mul_j (h : LevyL2Integrand 1 ν) :
    ∫ ω, Complex.exp (Complex.I * ((k * levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
        (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))
        * (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℂ) ∂P
      = (τ : ℂ) * (Complex.I * k * σ₀ (0, 0) * h.fst 0
          + ((inner ℝ h.snd (sineGammaRe ν h₀ k) : ℝ) : ℂ)
          + Complex.I * (inner ℝ h.snd (sineGammaIm ν h₀ k) : ℂ))
        * sineStepChar ν σ₀ h₀ τ k := by
  rw [integral_exp_sineCell_mul_levyCellMap D σ₀ h₀ k (gridNode_nonneg hτ.le i)
    (gridNode_lt_succ hτ i) h, gridNode_succ_sub, integral_sineGamma_mul]
  ring

/-- **The square of the remainder**: `E[Rᵢ²] = φ(k)² E₂(τS)`, with `E₂(z) = e^z − 1 − z`. -/
theorem integral_sineCellRem_sq :
    ∫ ω, sineCellRem D σ₀ h₀ k τ i ω ^ 2 ∂P
      = sineStepChar ν σ₀ h₀ τ k ^ 2
        * expRemainderC 2 ((τ : ℂ) * sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k) := by
  have hs := gridNode_nonneg hτ.le i
  have hst := gridNode_lt_succ hτ i
  set φ := sineStepChar ν σ₀ h₀ τ k with hφ
  set R := sineCellRem D σ₀ h₀ k τ i with hR
  set e : Ω → ℂ := fun ω => Complex.exp (Complex.I * ((k * levyCellMap D (gridNode τ i)
    (gridNode τ (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ)) with he
  set J : LevyL2Integrand 1 ν → Ω → ℂ := fun h ω =>
    (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℂ) with hJ
  set g₂ := jumpIntegrand 1 ν (sineGammaRe ν h₀ k) with hg₂
  set g₃ := jumpIntegrand 1 ν (sineGammaIm ν h₀ k) with hg₃
  have hRe : R = fun ω => e ω - φ - φ * (Complex.I * k * σ₀ (0, 0) * J (brownianUnit ν 0) ω
      + J g₂ ω + Complex.I * J g₃ ω) := rfl
  have hRL : MemLp R 2 P := memLp_sineCellRem D σ₀ h₀ k hτ i
  have hJL : ∀ h, MemLp (J h) 2 P := fun h => (memLp_levyCellMap D hs hst h).ofReal
  have hRJ : ∀ h, ∫ ω, J h ω * R ω ∂P = 0 := fun h =>
    integral_levyCellMap_mul_sineCellRem D σ₀ h₀ k hτ i h
  have hem : AEStronglyMeasurable e P :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)))
      |>.comp_aestronglyMeasurable (memLp_levyCellMap D hs hst _).aestronglyMeasurable
  have heL : MemLp e 2 P :=
    MemLp.of_bound hem 1 (ae_of_all _ fun ω => (norm_exp_I_mul_ofReal _).le)
  have iee : Integrable (fun ω => e ω * e ω) P := heL.integrable_mul heL
  have ieJ : ∀ h, Integrable (fun ω => e ω * J h ω) P := fun h => heL.integrable_mul (hJL h)
  have hP : ∀ h, ∫ ω, e ω * J h ω ∂P
      = (τ : ℂ) * (Complex.I * k * σ₀ (0, 0) * h.fst 0
          + ((inner ℝ h.snd (sineGammaRe ν h₀ k) : ℝ) : ℂ)
          + Complex.I * (inner ℝ h.snd (sineGammaIm ν h₀ k) : ℂ)) * φ := fun h =>
    integral_exp_mul_j D σ₀ h₀ k hτ i h
  have hee : ∫ ω, e ω * e ω ∂P = sineStepChar ν σ₀ h₀ τ (2 * k) := by
    rw [← integral_exp_sineCell D σ₀ h₀ hτ i (2 * k)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [he, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : ∫ ω, R ω ^ 2 ∂P = ∫ ω, R ω * e ω ∂P := by
    rw [← integral_mul_sub_combo hRL heL (hJL (brownianUnit ν 0)) (hJL g₂) (hJL g₃)
      (integral_sineCellRem D σ₀ h₀ k hτ i) (hRJ _) (hRJ _) (hRJ _) φ φ
      (Complex.I * k * σ₀ (0, 0)) Complex.I]
    exact integral_congr_ae (ae_of_all _ fun ω => sq (R ω))
  have h2 : ∫ ω, R ω * e ω ∂P = ∫ ω, (e ω * e ω - φ * e ω - φ * (Complex.I * k * σ₀ (0, 0)
      * (e ω * J (brownianUnit ν 0) ω) + e ω * J g₂ ω + Complex.I * (e ω * J g₃ ω))) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hRe]
    ring
  rw [h1, h2, integral_combo iee ((heL.integrable one_le_two).const_mul φ) (ieJ _) (ieJ _)
    (ieJ _), integral_const_mul, hee, hP, hP, hP, sineStepChar_two_mul,
    integral_exp_sineCell D σ₀ h₀ hτ i k, sineTailS_eq_inner ν h₀ (σ₀ (0, 0)) k]
  have hc := real_inner_comm (sineGammaRe ν h₀ k) (sineGammaIm ν h₀ k)
  simp only [hg₂, hg₃, brownianUnit, jumpIntegrand_apply, expRemainderC, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp only [Fin.isValue, inner_self_eq_norm_sq_to_K, Real.ringHom_apply, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, WithLp.toLp_fst, PiLp.single_eq_same, Complex.ofReal_one, mul_one,
    WithLp.toLp_snd, inner_zero_left, Complex.ofReal_zero, add_zero, mul_zero, PiLp.zero_apply,
    zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
    div_self, pow_one, Nat.factorial_one, div_one]
  linear_combination (-(φ ^ 2 * τ * ((k : ℂ) ^ 2 * (σ₀ (0, 0) : ℂ) ^ 2
    + (‖sineGammaIm ν h₀ k‖ : ℂ) ^ 2))) * Complex.I_sq
    - φ ^ 2 * τ * Complex.I * congrArg (fun x : ℝ => (x : ℂ)) hc

/-- **The energy of the remainder**: `E|Rᵢ|² = |φ(k)|² E₂(τR)`, with `E₂(x) = e^x − 1 − x`. -/
theorem integral_norm_sineCellRem_sq :
    ∫ ω, ‖sineCellRem D σ₀ h₀ k τ i ω‖ ^ 2 ∂P
      = ‖sineStepChar ν σ₀ h₀ τ k‖ ^ 2
        * expRemainder 2 (τ * sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k) := by
  have hs := gridNode_nonneg hτ.le i
  have hst := gridNode_lt_succ hτ i
  set φ := sineStepChar ν σ₀ h₀ τ k with hφ
  set R := sineCellRem D σ₀ h₀ k τ i with hR
  set e : Ω → ℂ := fun ω => Complex.exp (Complex.I * ((k * levyCellMap D (gridNode τ i)
    (gridNode τ (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ)) with he
  set J : LevyL2Integrand 1 ν → Ω → ℂ := fun h ω =>
    (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℂ) with hJ
  set g₂ := jumpIntegrand 1 ν (sineGammaRe ν h₀ k) with hg₂
  set g₃ := jumpIntegrand 1 ν (sineGammaIm ν h₀ k) with hg₃
  have hRe : R = fun ω => e ω - φ - φ * (Complex.I * k * σ₀ (0, 0) * J (brownianUnit ν 0) ω
      + J g₂ ω + Complex.I * J g₃ ω) := rfl
  have hRL : MemLp R 2 P := memLp_sineCellRem D σ₀ h₀ k hτ i
  have hJL : ∀ h, MemLp (J h) 2 P := fun h => (memLp_levyCellMap D hs hst h).ofReal
  have hRJ : ∀ h, ∫ ω, J h ω * R ω ∂P = 0 := fun h =>
    integral_levyCellMap_mul_sineCellRem D σ₀ h₀ k hτ i h
  have hem : AEStronglyMeasurable e P :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)))
      |>.comp_aestronglyMeasurable (memLp_levyCellMap D hs hst _).aestronglyMeasurable
  have heb : ∀ ω, ‖e ω‖ = 1 := fun ω => norm_exp_I_mul_ofReal _
  have heL : MemLp e 2 P := MemLp.of_bound hem 1 (ae_of_all _ fun ω => (heb ω).le)
  have hcL : MemLp (fun ω => conj (e ω)) 2 P := heL.star
  have ice : Integrable (fun ω => e ω * conj (e ω)) P := heL.integrable_mul hcL
  have icJ : ∀ h, Integrable (fun ω => conj (e ω) * J h ω) P := fun h =>
    hcL.integrable_mul (hJL h)
  have hP : ∀ h, ∫ ω, e ω * J h ω ∂P
      = (τ : ℂ) * (Complex.I * k * σ₀ (0, 0) * h.fst 0
          + ((inner ℝ h.snd (sineGammaRe ν h₀ k) : ℝ) : ℂ)
          + Complex.I * (inner ℝ h.snd (sineGammaIm ν h₀ k) : ℂ)) * φ := fun h =>
    integral_exp_mul_j D σ₀ h₀ k hτ i h
  have hQ : ∀ h, ∫ ω, conj (e ω) * J h ω ∂P = conj (∫ ω, e ω * J h ω ∂P) := fun h => by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hJ, map_mul, Complex.conj_ofReal]
  have hee : ∫ ω, e ω * conj (e ω) ∂P = 1 := by
    have hpt : (fun ω => e ω * conj (e ω)) = fun _ => (1 : ℂ) := by
      funext ω
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, heb ω]
      simp
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hconj : ∀ ω, conj (R ω) = conj (e ω) - conj φ - conj φ
      * (-(Complex.I * k * σ₀ (0, 0)) * J (brownianUnit ν 0) ω + J g₂ ω
        + -Complex.I * J g₃ ω) := fun ω => by
    simp only [hRe, hJ, map_sub, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hnorm : ∫ ω, ‖R ω‖ ^ 2 ∂P = (∫ ω, R ω * conj (R ω) ∂P).re := by
    have hRR : Integrable (fun ω => R ω * conj (R ω)) P := hRL.integrable_mul hRL.star
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hRR]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ‖R ω‖ ^ 2 = Complex.reCLM (R ω * conj (R ω))
    rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h1 : ∫ ω, R ω * conj (R ω) ∂P = ∫ ω, R ω * conj (e ω) ∂P := by
    simp_rw [hconj]
    exact integral_mul_sub_combo hRL hcL (hJL (brownianUnit ν 0)) (hJL g₂) (hJL g₃)
      (integral_sineCellRem D σ₀ h₀ k hτ i) (hRJ _) (hRJ _) (hRJ _) _ _ _ _
  have h2 : ∫ ω, R ω * conj (e ω) ∂P = ∫ ω, (e ω * conj (e ω) - φ * conj (e ω)
      - φ * (Complex.I * k * σ₀ (0, 0) * (conj (e ω) * J (brownianUnit ν 0) ω)
        + conj (e ω) * J g₂ ω + Complex.I * (conj (e ω) * J g₃ ω))) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hRe]
    ring
  have hce : ∫ ω, conj (e ω) ∂P = conj φ := by
    rw [integral_conj, integral_exp_sineCell D σ₀ h₀ hτ i k]
  have hφφ : φ * conj φ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hone : ‖φ‖ ^ 2 * Real.exp (τ * sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k)
      = 1 := by
    rw [hφ, norm_sineStepChar_sq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hc := real_inner_comm (sineGammaRe ν h₀ k) (sineGammaIm ν h₀ k)
  have key : ∫ ω, R ω * conj (e ω) ∂P
      = ((‖φ‖ ^ 2 * expRemainder 2 (τ * sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k)
        : ℝ) : ℂ) := by
    rw [h2, integral_combo ice ((hcL.integrable one_le_two).const_mul φ) (icJ _) (icJ _)
      (icJ _), integral_const_mul, hee, hce, hQ, hQ, hQ, hP, hP, hP]
    rw [sineTailR_eq_inner ν h₀ (σ₀ (0, 0)) k, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hone
    have hone' := congrArg (fun x : ℝ => (x : ℂ)) hone
    have hc' := congrArg (fun x : ℝ => (x : ℂ)) hc
    simp only [hg₂, hg₃, brownianUnit, jumpIntegrand_apply, expRemainder, Finset.sum_range_succ,
      Finset.sum_range_zero, sineTailR_eq_inner ν h₀ (σ₀ (0, 0)) k] at hone' hc' ⊢
    simp only [Fin.isValue, WithLp.toLp_fst, PiLp.single_eq_same, Complex.ofReal_one, mul_one,
      WithLp.toLp_snd, inner_zero_left, Complex.ofReal_zero, add_zero, mul_zero, map_mul,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, PiLp.zero_apply,
      inner_self_eq_norm_sq_to_K, Real.ringHom_apply, Complex.ofReal_pow, zero_add, map_add,
      map_pow, pow_zero, Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
      div_self, pow_one, Nat.factorial_one, div_one, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_exp, Complex.ofReal_add]
    push_cast at hone' hφφ ⊢
    linear_combination (-1 : ℂ) * hone' - (1 + (τ : ℂ) * (-(Complex.I * k * σ₀ (0, 0)) ^ 2
      + (‖sineGammaRe ν h₀ k‖ : ℂ) ^ 2
      - Complex.I * (inner ℝ (sineGammaRe ν h₀ k) (sineGammaIm ν h₀ k) : ℂ)
      + Complex.I * (inner ℝ (sineGammaIm ν h₀ k) (sineGammaRe ν h₀ k) : ℂ)
      - Complex.I ^ 2 * (‖sineGammaIm ν h₀ k‖ : ℂ) ^ 2)) * hφφ
      + (‖φ‖ : ℂ) ^ 2 * τ * ((k : ℂ) ^ 2 * (σ₀ (0, 0) : ℂ) ^ 2
        + (‖sineGammaIm ν h₀ k‖ : ℂ) ^ 2) * Complex.I_sq
      - (‖φ‖ : ℂ) ^ 2 * τ * Complex.I * hc'
  rw [hnorm, h1, key, Complex.ofReal_re]

end Moments

end Dissertation.Aposteriori
