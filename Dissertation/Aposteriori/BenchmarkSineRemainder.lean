/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkSineValue
import Dissertation.Aposteriori.Def33

/-!
# The one-step remainder of the sine-terminal benchmark

Let `D` be a Lévy driver with one Brownian coordinate and intensity `ν`, and let
`j h = z ΔW + ∫ u dÑ` be the cell map over `(s, t]` of a deterministic integrand
`h = (z, u) ∈ ℝ ⊕₂ L²(ν)`. For the forward integrand `s₀ = (σ₀, h₀)` of the sine-terminal
benchmark of §8.1.3 write `ξ = j s₀`, `ΔW = j (1, 0)`, `J(u) = j (0, u)` and
`φ = E[e^{ikξ}] = exp ((t − s) ψ(k))`.
Since `|e^{ix} − 1| ≤ |x|`, the jump profile `γ = e^{ikh₀} − 1 = (cos(k h₀) − 1) + i sin(k h₀)` has
square-integrable real and imaginary parts, and `J(γ) = J(ℜγ) + i J(ℑγ)`.

The character of `ξ` pairs with the first chaos of the cell as

`E[e^{ikξ} j h] = (t − s) (i k σ₀ z + ∫ γ u dν) φ`,

and the Itô isometry `E[j h · j h'] = (t − s) ⟪h, h'⟫` gives the same pairing for the first-chaos
part `φ (i k σ₀ ΔW + J(γ))` of `e^{ikξ} − φ`. So the one-step remainder

`R = e^{ikξ} − φ − φ (i k σ₀ ΔW + J(γ))`

is measurable for the cell σ-algebra, centred and uncorrelated with every `j h`, and its real and
imaginary parts are cell templates of the grid drivers over the enlarged filtration.

## Main definitions

* `sineGammaRe`, `sineGammaIm` — `cos(k h₀) − 1` and `sin(k h₀)` in `L²(ν)`.
* `sineCellRem` — the remainder `Rᵢ` over the cell `(tᵢ, tᵢ₊₁]`.
* `sineRemReTemplate`, `sineRemImTemplate` — `ℜRᵢ` and `ℑRᵢ` as cell templates.

## Main statements

* `integral_levyCellMap_mul_levyCellMap` — `E[j h · j h'] = (t − s) ⟪h, h'⟫`.
* `integral_exp_sineCell_mul_levyCellMap` — `E[e^{ikξ} j h] = (t − s) (i k σ₀ z + ∫ γ u dν) φ`.
* `integral_sineGamma_mul` — `∫ γ u dν = ⟪u, ℜγ⟫ + i ⟪u, ℑγ⟫`.
* `integral_sineCellRem`, `integral_levyCellMap_mul_sineCellRem` — `E[Rᵢ] = 0` and
  `E[j h · Rᵢ] = 0`.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver
  Dissertation.OneStep Dissertation.WellPosedness.Enlarged

/-- The norm of `e^{ix}` is one. -/
private theorem norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `e^{ix} = cos x + i sin x` for real `x`. -/
private theorem exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- `|cos x − 1| ≤ |x|`. -/
private theorem abs_cos_sub_one_le (x : ℝ) : |Real.cos x - 1| ≤ |x| := by
  have e : (Complex.exp (Complex.I * (x : ℂ)) - 1).re = Real.cos x - 1 := by
    rw [exp_I_mul_ofReal]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.one_re]
    ring
  calc |Real.cos x - 1| = |(Complex.exp (Complex.I * (x : ℂ)) - 1).re| := by rw [e]
    _ ≤ ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |x| := Real.norm_eq_abs x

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

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ

/-! ### The jump profile -/

section Gamma

variable {E : Type*} [MeasurableSpace E] (ν : Measure E)
  (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (k : ℝ)

/-- The real part `cos(k h₀) − 1` of the jump profile `e^{ikh₀} − 1` is square-integrable. -/
theorem memLp_sineGammaRe :
    MemLp (fun e => Real.cos (k * (lpCoord ν 0 h₀ : E → ℝ) e) - 1) 2 ν := by
  have hh := (Lp.memLp (lpCoord ν 0 h₀)).const_mul k
  refine hh.of_le ?_ (ae_of_all _ fun e => ?_)
  · exact ((Real.continuous_cos.comp (continuous_const_mul k)).sub
      continuous_const).comp_aestronglyMeasurable (Lp.memLp (lpCoord ν 0 h₀)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_cos_sub_one_le _

/-- The imaginary part `sin(k h₀)` of the jump profile `e^{ikh₀} − 1` is square-integrable. -/
theorem memLp_sineGammaIm : MemLp (fun e => Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e)) 2 ν := by
  have hh := (Lp.memLp (lpCoord ν 0 h₀)).const_mul k
  refine hh.of_le ?_ (ae_of_all _ fun e => ?_)
  · exact (Real.continuous_sin.comp (continuous_const_mul k)).comp_aestronglyMeasurable
      (Lp.memLp (lpCoord ν 0 h₀)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact Real.abs_sin_le_abs

/-- The real part `cos(k h₀) − 1` of the jump profile, in `L²(ν)`. -/
noncomputable def sineGammaRe : Lp ℝ 2 ν :=
  (memLp_sineGammaRe ν h₀ k).toLp _

/-- The imaginary part `sin(k h₀)` of the jump profile, in `L²(ν)`. -/
noncomputable def sineGammaIm : Lp ℝ 2 ν :=
  (memLp_sineGammaIm ν h₀ k).toLp _

/-- The real part of the jump profile is `cos(k h₀) − 1`, `ν`-almost everywhere. -/
theorem coeFn_sineGammaRe :
    (sineGammaRe ν h₀ k : E → ℝ) =ᵐ[ν] fun e => Real.cos (k * (lpCoord ν 0 h₀ : E → ℝ) e) - 1 :=
  (memLp_sineGammaRe ν h₀ k).coeFn_toLp

/-- The imaginary part of the jump profile is `sin(k h₀)`, `ν`-almost everywhere. -/
theorem coeFn_sineGammaIm :
    (sineGammaIm ν h₀ k : E → ℝ) =ᵐ[ν] fun e => Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e) :=
  (memLp_sineGammaIm ν h₀ k).coeFn_toLp

/-- **The jump profile against a mark profile**: for `u ∈ L²(ν)`,
`∫ (e^{ikh₀} − 1) u dν = ⟪u, cos(k h₀) − 1⟫ + i ⟪u, sin(k h₀)⟫`. -/
theorem integral_sineGamma_mul (u : Lp ℝ 2 ν) :
    ∫ e, (Complex.exp (Complex.I * ((k * (lpCoord ν 0 h₀ : E → ℝ) e : ℝ) : ℂ)) - 1)
        * ((u : E → ℝ) e : ℂ) ∂ν
      = (inner ℝ u (sineGammaRe ν h₀ k) : ℂ)
        + Complex.I * (inner ℝ u (sineGammaIm ν h₀ k) : ℂ) := by
  have hre : Integrable (fun e => (Real.cos (k * (lpCoord ν 0 h₀ : E → ℝ) e) - 1)
      * (u : E → ℝ) e) ν := (memLp_sineGammaRe ν h₀ k).integrable_mul (Lp.memLp u)
  have him : Integrable (fun e => Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e)
      * (u : E → ℝ) e) ν := (memLp_sineGammaIm ν h₀ k).integrable_mul (Lp.memLp u)
  have hpt : ∀ e, (Complex.exp (Complex.I * ((k * (lpCoord ν 0 h₀ : E → ℝ) e : ℝ) : ℂ)) - 1)
      * ((u : E → ℝ) e : ℂ)
      = (((Real.cos (k * (lpCoord ν 0 h₀ : E → ℝ) e) - 1) * (u : E → ℝ) e : ℝ) : ℂ)
        + Complex.I * ((Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e) * (u : E → ℝ) e : ℝ) : ℂ) :=
    fun e => by
    rw [exp_I_mul_ofReal]
    push_cast
    ring
  have hin : ∀ (g : Lp ℝ 2 ν) (f : E → ℝ), (g : E → ℝ) =ᵐ[ν] f →
      inner ℝ u g = ∫ e, f e * (u : E → ℝ) e ∂ν := fun g f hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg] with e he
    rw [he, RCLike.inner_apply, conj_trivial, mul_comm]
  have hre' : Integrable (fun e => (((Real.cos (k * (lpCoord ν 0 h₀ : E → ℝ) e) - 1)
      * (u : E → ℝ) e : ℝ) : ℂ)) ν := hre.ofReal
  have him' : Integrable (fun e => ((Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e)
      * (u : E → ℝ) e : ℝ) : ℂ)) ν := him.ofReal
  simp_rw [hpt]
  rw [integral_add hre' (him'.const_mul Complex.I), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal,
    hin (sineGammaRe ν h₀ k) _ (memLp_sineGammaRe ν h₀ k).coeFn_toLp,
    hin (sineGammaIm ν h₀ k) _ (memLp_sineGammaIm ν h₀ k).coeFn_toLp]

end Gamma

/-! ### Pairings over a cell -/

section Cell

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] (D : LevyDriver.{u, v, w} P 1 ν)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (k : ℝ)

/-- **The Itô isometry of the cell map**: `E[j h · j h'] = (t − s) ⟪h, h'⟫`. -/
theorem integral_levyCellMap_mul_levyCellMap {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (h h' : LevyL2Integrand 1 ν) :
    ∫ ω, levyCellMap D s t h ω * levyCellMap D s t h' ω ∂P = (t - s) * inner ℝ h h' := by
  have key := (levyCellIsonormal D hs hst).integral_indicator_mul
    ((Brownian.augFiltration D.filtration P).le s) MeasurableSet.univ h h'
  simp only [Set.indicator_univ, probReal_univ, one_mul, levyCellIsonormal_j] at key
  exact key

/-- **The character of the forward cell map against the first chaos.** For
`ξ = j (σ₀, h₀)` and a deterministic integrand `h = (z, u)` over `(s, t]`,
`E[e^{ikξ} j h] = (t − s) (i k σ₀ z + ∫ (e^{ikh₀} − 1) u dν) φ` with `φ = E[e^{ikξ}]`. -/
theorem integral_exp_sineCell_mul_levyCellMap {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (h : LevyL2Integrand 1 ν) :
    ∫ ω, Complex.exp (Complex.I * ((k * levyCellMap D s t (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))
        * (levyCellMap D s t h ω : ℂ) ∂P
      = ((t - s : ℝ) : ℂ) * (Complex.I * k * σ₀ (0, 0) * h.fst 0
          + ∫ e, (Complex.exp (Complex.I * ((k * (lpCoord ν 0 h₀ : E → ℝ) e : ℝ) : ℂ)) - 1)
            * ((h.snd : E → ℝ) e : ℂ) ∂ν)
        * sineStepChar ν σ₀ h₀ (t - s) k := by
  set η : Fin 2 → E → ℝ := ![(lpCoord ν 0 h₀ : E → ℝ), (h.snd : E → ℝ)] with hη
  have hη0 : MemLp (η 0) 2 ν := Lp.memLp _
  have hη1 : MemLp (η 1) 2 ν := Lp.memLp _
  have hW := integral_exp_I_mul_levyCellProfileStep_mul_castAdd (P := P) D 0 0 (η := η) 0 hη0
    hs hst.le (σ₀ (0, 0)) k
  have hJ := integral_exp_I_mul_levyCellProfileStep_mul_natAdd (P := P) D 0 (η := η) 0 1 hη0
    hη1 hs hst.le (σ₀ (0, 0)) k
  rw [if_pos rfl] at hW
  have hξ : ∀ ω, levyCellMap D s t (sineFwdIntegrand ν σ₀ h₀) ω
      = σ₀ (0, 0) * levyCellProfileStep D s t η ω (Fin.castAdd 2 0)
        + levyCellProfileStep D s t η ω (Fin.natAdd 1 0) := fun ω => by
    simp only [levyCellMap, levyCellProfileStep_castAdd, levyCellProfileStep_natAdd,
      Fin.sum_univ_one, hη, Matrix.cons_val_zero, sineFwdIntegrand_fst, sineFwdIntegrand_snd]
  have hh : ∀ ω, levyCellMap D s t h ω
      = h.fst 0 * levyCellProfileStep D s t η ω (Fin.castAdd 2 0)
        + levyCellProfileStep D s t η ω (Fin.natAdd 1 1) := fun ω => by
    simp only [levyCellMap, levyCellProfileStep_castAdd, levyCellProfileStep_natAdd,
      Fin.sum_univ_one, hη, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hC : ∫ ω, Complex.exp (Complex.I * ((k * (σ₀ (0, 0)
      * levyCellProfileStep D s t η ω (Fin.castAdd 2 0)
      + levyCellProfileStep D s t η ω (Fin.natAdd 1 0)) : ℝ) : ℂ)) ∂P
      = sineStepChar ν σ₀ h₀ (t - s) k := by
    simp_rw [← hξ]
    exact integral_exp_levyCellMap D _ hs hst.le k
  set F : Ω → ℂ := fun ω => Complex.exp (Complex.I * ((k * (σ₀ (0, 0)
      * levyCellProfileStep D s t η ω (Fin.castAdd 2 0)
      + levyCellProfileStep D s t η ω (Fin.natAdd 1 0)) : ℝ) : ℂ)) with hF
  have hFm : AEStronglyMeasurable F P := by
    have hm : Measurable fun ω => levyCellMap D s t (sineFwdIntegrand ν σ₀ h₀) ω :=
      (measurable_levyCellMap D hs hst.le _).mono (D.filtration.le t) le_rfl
    have e : F = fun ω => Complex.exp (Complex.I
        * ((k * levyCellMap D s t (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ)) := by
      funext ω
      rw [hF, hξ]
    rw [e]
    exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)))
      |>.comp_aestronglyMeasurable hm.aestronglyMeasurable
  have hFb : ∀ᵐ ω ∂P, ‖F ω‖ ≤ 1 := ae_of_all _ fun ω => (norm_exp_I_mul_ofReal _).le
  have hB : Integrable (fun ω => F ω
      * ((levyCellProfileStep D s t η ω (Fin.castAdd 2 0) : ℝ) : ℂ)) P := by
    have h1 := (memLp_brownianCellIncrement (D := D) 0 hs hst).integrable one_le_two
    simp_rw [levyCellProfileStep_castAdd]
    exact h1.ofReal.bdd_mul hFm hFb
  have hJi : Integrable (fun ω => F ω
      * ((levyCellProfileStep D s t η ω (Fin.natAdd 1 1) : ℝ) : ℂ)) P := by
    have h1 := (Poisson.memLp_compensatedProfileRepr (D.filtration t) D.N (η 1) s t).integrable
      one_le_two
    simp_rw [levyCellProfileStep_natAdd]
    exact h1.ofReal.bdd_mul hFm hFb
  have hpt : ∀ ω, Complex.exp (Complex.I
      * ((k * levyCellMap D s t (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))
      * (levyCellMap D s t h ω : ℂ)
      = (h.fst 0 : ℂ) * (F ω * ((levyCellProfileStep D s t η ω (Fin.castAdd 2 0) : ℝ) : ℂ))
        + F ω * ((levyCellProfileStep D s t η ω (Fin.natAdd 1 1) : ℝ) : ℂ) := fun ω => by
    rw [hξ, hh, hF]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_add (hB.const_mul _) hJi, integral_const_mul, hW, hJ, hC]
  simp only [hη, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- The pairing of the cell map with the Brownian unit integrand: `⟪h, (1, 0)⟫ = z`. -/
theorem inner_brownianUnit (h : LevyL2Integrand 1 ν) : inner ℝ h (brownianUnit ν 0) = h.fst 0 := by
  simp [brownianUnit, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right]

/-- The pairing with a jump integrand: `⟪h, (0, u)⟫ = ⟪h.snd, u⟫`. -/
theorem inner_jumpIntegrand (h : LevyL2Integrand 1 ν) (u : Lp ℝ 2 ν) :
    inner ℝ h (jumpIntegrand 1 ν u) = inner ℝ h.snd u := by
  simp [jumpIntegrand_apply, WithLp.prod_inner_apply]

end Cell

/-! ### The remainder -/

section Remainder

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] (D : LevyDriver.{u, v, w} P 1 ν)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (k : ℝ)

/-- **The one-step remainder of the sine-terminal benchmark** over the cell `(tᵢ, tᵢ₊₁]`,
`tᵢ = iτ`: `Rᵢ = e^{ikξᵢ} − φ − φ (i k σ₀ ΔWᵢ + J(γ))`, with `ξᵢ = j (σ₀, h₀)`,
`ΔWᵢ = j (1, 0)`, `J(γ) = j (0, cos(k h₀) − 1) + i j (0, sin(k h₀))` and `φ = exp (τ ψ(k))`. -/
noncomputable def sineCellRem (τ : ℝ) (i : ℕ) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * ((k * levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
      (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))
    - sineStepChar ν σ₀ h₀ τ k
    - sineStepChar ν σ₀ h₀ τ k
      * (Complex.I * k * σ₀ (0, 0)
          * (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) (brownianUnit ν 0) ω : ℂ)
        + (levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
            (jumpIntegrand 1 ν (sineGammaRe ν h₀ k)) ω : ℂ)
        + Complex.I * (levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
            (jumpIntegrand 1 ν (sineGammaIm ν h₀ k)) ω : ℂ))

/-- The remainder is measurable for the cell σ-algebra. -/
theorem stronglyMeasurable_sineCellRem (τ : ℝ) (i : ℕ) :
    StronglyMeasurable[levyCellProfileSigma D (gridNode τ i) (gridNode τ (i + 1))]
      (sineCellRem D σ₀ h₀ k τ i) := by
  have hj : ∀ h, StronglyMeasurable[levyCellProfileSigma D (gridNode τ i) (gridNode τ (i + 1))]
      (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h) := fun h =>
    (measurable_levyCellMap_levyCellProfileSigma D _ _ h).stronglyMeasurable
  have hc : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      Complex.exp (Complex.I * ((k * p.1 : ℝ) : ℂ)) - sineStepChar ν σ₀ h₀ τ k
        - sineStepChar ν σ₀ h₀ τ k * (Complex.I * k * σ₀ (0, 0) * (p.2.1 : ℂ) + (p.2.2.1 : ℂ)
          + Complex.I * (p.2.2.2 : ℂ)) := by
    fun_prop
  exact hc.comp_stronglyMeasurable ((hj _).prodMk ((hj _).prodMk ((hj _).prodMk (hj _))))

variable {τ : ℝ} (hτ : 0 < τ) (i : ℕ)
include hτ

/-- The remainder is square-integrable. -/
theorem memLp_sineCellRem : MemLp (sineCellRem D σ₀ h₀ k τ i) 2 P := by
  have hs := gridNode_nonneg hτ.le i
  have hst := gridNode_lt_succ hτ i
  have hjL : ∀ h, MemLp (fun ω =>
      (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℂ)) 2 P := fun h =>
    (memLp_levyCellMap D hs hst h).ofReal
  have he : MemLp (fun ω => Complex.exp (Complex.I * ((k * levyCellMap D (gridNode τ i)
      (gridNode τ (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))) 2 P :=
    MemLp.of_bound ((by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))).comp_aestronglyMeasurable
        (memLp_levyCellMap D hs hst _).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => (norm_exp_I_mul_ofReal _).le)
  have h1 := (hjL (brownianUnit ν 0)).const_mul (Complex.I * k * σ₀ (0, 0))
  have h3 := (hjL (jumpIntegrand 1 ν (sineGammaIm ν h₀ k))).const_mul Complex.I
  have h123 := (h1.add (hjL (jumpIntegrand 1 ν (sineGammaRe ν h₀ k)))).add h3
  exact (he.sub (memLp_const (sineStepChar ν σ₀ h₀ τ k))).sub
    (h123.const_mul (sineStepChar ν σ₀ h₀ τ k))

/-- **The remainder is centred**: `E[Rᵢ] = 0`. -/
theorem integral_sineCellRem : ∫ ω, sineCellRem D σ₀ h₀ k τ i ω ∂P = 0 := by
  have hs := gridNode_nonneg hτ.le i
  have hst := gridNode_lt_succ hτ i
  have hjI : ∀ h, Integrable (fun ω =>
      ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ)) P := fun h =>
    ((memLp_levyCellMap D hs hst h).integrable one_le_two).ofReal
  have hj0 : ∀ h, ∫ ω, ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ) ∂P
      = 0 := fun h => by
    rw [integral_complex_ofReal, integral_levyCellMap D hs hst h, Complex.ofReal_zero]
  have heI : Integrable (fun ω => Complex.exp (Complex.I * ((k * levyCellMap D (gridNode τ i)
      (gridNode τ (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))) P :=
    Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))).comp_aestronglyMeasurable
        (memLp_levyCellMap D hs hst _).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => (norm_exp_I_mul_ofReal _).le)
  have h := integral_combo heI (integrable_const (sineStepChar ν σ₀ h₀ τ k))
    (hjI (brownianUnit ν 0)) (hjI (jumpIntegrand 1 ν (sineGammaRe ν h₀ k)))
    (hjI (jumpIntegrand 1 ν (sineGammaIm ν h₀ k))) (sineStepChar ν σ₀ h₀ τ k)
    (Complex.I * k * σ₀ (0, 0)) Complex.I
  rw [integral_exp_sineCell D σ₀ h₀ hτ i k, integral_const, hj0, hj0, hj0] at h
  simp only [probReal_univ, one_smul, mul_zero, add_zero, sub_self, zero_sub, neg_zero] at h
  exact h

/-- **The remainder is uncorrelated with the first chaos of the cell**: `E[j h · Rᵢ] = 0` for
every deterministic integrand `h`. -/
theorem integral_levyCellMap_mul_sineCellRem (h : LevyL2Integrand 1 ν) :
    ∫ ω, ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ)
      * sineCellRem D σ₀ h₀ k τ i ω ∂P = 0 := by
  have hs := gridNode_nonneg hτ.le i
  have hst := gridNode_lt_succ hτ i
  set φ := sineStepChar ν σ₀ h₀ τ k with hφ
  have hL : ∀ h, MemLp (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h) 2 P := fun h =>
    memLp_levyCellMap D hs hst h
  have hjj : ∀ h', Integrable (fun ω =>
      ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω
        * levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h' ω : ℝ) : ℂ)) P := fun h' =>
    ((hL h).integrable_mul (hL h')).ofReal
  have hjj' : ∀ h', ∫ ω, ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω
      * levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h' ω : ℝ) : ℂ) ∂P
      = ((τ * inner ℝ h h' : ℝ) : ℂ) := fun h' => by
    rw [integral_complex_ofReal, integral_levyCellMap_mul_levyCellMap D hs hst h h',
      gridNode_succ_sub]
  have hjI : Integrable (fun ω =>
      ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ)) P :=
    ((hL h).integrable one_le_two).ofReal
  have hG : Integrable (fun ω =>
      φ * ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ)) P :=
    hjI.const_mul φ
  have hem : AEStronglyMeasurable (fun ω => Complex.exp (Complex.I * ((k * levyCellMap D
      (gridNode τ i) (gridNode τ (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))) P :=
    (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))).comp_aestronglyMeasurable
        (hL _).aestronglyMeasurable
  have hF : Integrable (fun ω => Complex.exp (Complex.I * ((k * levyCellMap D (gridNode τ i)
      (gridNode τ (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))
      * ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ)) P :=
    hjI.bdd_mul hem (ae_of_all _ fun ω => (norm_exp_I_mul_ofReal _).le)
  have hpt : ∀ ω, ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ)
      * sineCellRem D σ₀ h₀ k τ i ω
      = Complex.exp (Complex.I * ((k * levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
          (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ))
          * ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ)
        - φ * ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ) : ℂ)
        - φ * (Complex.I * k * σ₀ (0, 0)
            * ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω
              * levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) (brownianUnit ν 0) ω : ℝ) : ℂ)
          + ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω
              * levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
                (jumpIntegrand 1 ν (sineGammaRe ν h₀ k)) ω : ℝ) : ℂ)
          + Complex.I * ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω
              * levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
                (jumpIntegrand 1 ν (sineGammaIm ν h₀ k)) ω : ℝ) : ℂ)) := fun ω => by
    rw [sineCellRem]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_combo hF hG (hjj (brownianUnit ν 0)) (hjj (jumpIntegrand 1 ν (sineGammaRe ν h₀ k)))
    (hjj (jumpIntegrand 1 ν (sineGammaIm ν h₀ k))), hjj', hjj', hjj', integral_const_mul,
    integral_complex_ofReal, integral_levyCellMap D hs hst h,
    integral_exp_sineCell_mul_levyCellMap D σ₀ h₀ k hs hst h, gridNode_succ_sub,
    integral_sineGamma_mul, inner_brownianUnit, inner_jumpIntegrand, inner_jumpIntegrand]
  push_cast
  ring

end Remainder

/-! ### The remainder as a cell template -/

section Template

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  (D : LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (k : ℝ)
  {τ : ℝ} (hτ : 0 < τ) (N : ℕ)

/-- **The real part of the remainder is a cell template**: `ℜRᵢ` is measurable for the cell
σ-algebra over `(tᵢ, tᵢ₊₁]`, square-integrable, centred and uncorrelated with every `j h`. -/
noncomputable def sineRemReTemplate (i : Fin N) :
    HCellTemplate (levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N) i where
  val ω := (sineCellRem D σ₀ h₀ k τ i ω).re
  measurable := (Complex.continuous_re.comp_stronglyMeasurable
    (stronglyMeasurable_sineCellRem D σ₀ h₀ k τ i)).measurable
  memLp := (memLp_sineCellRem D σ₀ h₀ k hτ i).re
  mean := by
    have h := integral_re ((memLp_sineCellRem D σ₀ h₀ k hτ i).integrable one_le_two)
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_sineCellRem D σ₀ h₀ k hτ i, Complex.zero_re]
  orth h := by
    have hi : Integrable (fun ω => ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ)
        : ℂ) * sineCellRem D σ₀ h₀ k τ i ω) P :=
      (((memLp_levyCellMap D (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i) h).ofReal
        (K := ℂ)).integrable_mul (memLp_sineCellRem D σ₀ h₀ k hτ i))
    have e := integral_re hi
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at e
    rw [levyL2CellSigmaEnl_j, e, integral_levyCellMap_mul_sineCellRem D σ₀ h₀ k hτ i h,
      Complex.zero_re]

/-- **The imaginary part of the remainder is a cell template**: `ℑRᵢ` is measurable for the cell
σ-algebra over `(tᵢ, tᵢ₊₁]`, square-integrable, centred and uncorrelated with every `j h`. -/
noncomputable def sineRemImTemplate (i : Fin N) :
    HCellTemplate (levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N) i where
  val ω := (sineCellRem D σ₀ h₀ k τ i ω).im
  measurable := (Complex.continuous_im.comp_stronglyMeasurable
    (stronglyMeasurable_sineCellRem D σ₀ h₀ k τ i)).measurable
  memLp := (memLp_sineCellRem D σ₀ h₀ k hτ i).im
  mean := by
    have h := integral_im ((memLp_sineCellRem D σ₀ h₀ k hτ i).integrable one_le_two)
    simp only [RCLike.im_to_complex] at h
    rw [h, integral_sineCellRem D σ₀ h₀ k hτ i, Complex.zero_im]
  orth h := by
    have hi : Integrable (fun ω => ((levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω : ℝ)
        : ℂ) * sineCellRem D σ₀ h₀ k τ i ω) P :=
      (((memLp_levyCellMap D (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i) h).ofReal
        (K := ℂ)).integrable_mul (memLp_sineCellRem D σ₀ h₀ k hτ i))
    have e := integral_im hi
    simp only [RCLike.im_to_complex, Complex.im_ofReal_mul] at e
    rw [levyL2CellSigmaEnl_j, e, integral_levyCellMap_mul_sineCellRem D σ₀ h₀ k hτ i h,
      Complex.zero_im]

/-- The value of the template `ℜRᵢ`. -/
@[simp]
theorem sineRemReTemplate_val (i : Fin N) :
    (sineRemReTemplate D h𝒢₀ hind₀ σ₀ h₀ k hτ N i).val
      = fun ω => (sineCellRem D σ₀ h₀ k τ i ω).re :=
  rfl

/-- The value of the template `ℑRᵢ`. -/
@[simp]
theorem sineRemImTemplate_val (i : Fin N) :
    (sineRemImTemplate D h𝒢₀ hind₀ σ₀ h₀ k hτ N i).val
      = fun ω => (sineCellRem D σ₀ h₀ k τ i ω).im :=
  rfl

end Template

end Dissertation.Aposteriori
