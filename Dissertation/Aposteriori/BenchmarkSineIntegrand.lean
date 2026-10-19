/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkSineRemainder
import Dissertation.Aposteriori.CellTemplatePairing

/-!
# The integrand and the martingale of the sine-terminal benchmark

For the sine-terminal benchmark of §8.1.3 on the grid drivers over the enlarged filtration, with
nodes `tᵢ = iτ`, `τ = T / N`, every exact solution has `Yᵢ = Ȳᵢ = Aᵢ Xᵢ + ε ℑ(Ψᵢ e^{ikXᵢ})` and
`Xᵢ₊₁ = Xᵢ + ξᵢ`. With `c = Ψᵢ e^{ikXᵢ}`, `Ψᵢ = Ψᵢ₊₁ φ` and `Aᵢ = Aᵢ₊₁ + τ β₂`, the centred
backward increment is

`Yᵢ₊₁ − (Yᵢ − τ fᵢ) = Aᵢ₊₁ ξᵢ + ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} (e^{ikξᵢ} − φ))`.

Splitting `e^{ikξᵢ} − φ = φ (i k σ₀ ΔWᵢ + J(γ)) + Rᵢ` with the one-step remainder `Rᵢ`, and
`ℑ(c (i k σ₀ ΔW + J(ℜγ) + i J(ℑγ))) = k σ₀ ℜc ΔW + ℑc J(ℜγ) + ℜc J(ℑγ)`, the increment is
`Iᵢ Z̄ᵢ + ΔM̄ᵢ` with the `ℱᵢ`-measurable integrand

`Z̄ᵢ = Aᵢ₊₁ (σ₀, h₀) + ε k σ₀ ℜc (1, 0) + ε ℑc (0, cos(k h₀) − 1) + ε ℜc (0, sin(k h₀))`

and `ΔM̄ᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ) = ε (ℜ(Ψᵢ₊₁ e^{ikXᵢ}) ℑRᵢ + ℑ(Ψᵢ₊₁ e^{ikXᵢ}) ℜRᵢ)`. Since `ℜRᵢ`
and `ℑRᵢ` are cell templates and the coefficients are bounded and `ℱᵢ`-measurable, `ΔM̄ᵢ` is
orthogonal to every increment `Iᵢ U`. The backward relation of the scheme gives the same increment
as `Iᵢ Zᵢ + ΔMᵢ` with `ΔMᵢ` orthogonal to every increment, so `Iᵢ (Zᵢ − Z̄ᵢ) = ΔM̄ᵢ − ΔMᵢ` is
orthogonal to itself, and the isometry `‖Iᵢ U‖² = τ ‖U‖²` gives `Zᵢ = Z̄ᵢ` and `ΔMᵢ = ΔM̄ᵢ`.

## Main definitions

* `sineRot` — the rotated character `Ψᵢ e^{ikXᵢ}` along a forward path.
* `sineZbar` — the closed form `Z̄ᵢ` of the integrand.
* `sineDMbar` — the closed form `ΔM̄ᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)` of the martingale increment.

## Main statements

* `sineYbar_succ_sub` — `Ȳᵢ₊₁ − (Ȳᵢ − τ β₂ Xᵢ) = Iᵢ Z̄ᵢ + ΔM̄ᵢ` along a forward path.
* `HForwardData.exists_lpMeas_sineZbar`, `HForwardData.memLp_sineDMbar`,
  `HForwardData.inner_I_sineDMbar` — `Z̄ᵢ` is an integrand of the step, and `ΔM̄ᵢ` is
  square-integrable and orthogonal to every increment.
* `HVecTuple.Z_ae_eq_sineZbar_of_sineCoeffs` — `Zᵢ = Z̄ᵢ` for every exact solution.
* `HVecTuple.dM_ae_eq_sineDMbar_of_sineCoeffs` — `Mᵢ₊₁ − Mᵢ = ΔM̄ᵢ` for every exact solution.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver
  Dissertation.OneStep Dissertation.WellPosedness.Enlarged

/-- The norm of `e^{ix}` is one. -/
private theorem norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The one-step identity behind the closed forms: for real `x, ξ, a₁, b₁, c₁` and complex
`Ψ', φ, e₁, e₂`, with `w = Ψ' φ e₁` and `R = e₂ − φ − φ (i k σ a₁ + b₁ + i c₁)`,
`A' (x + ξ) + ε ℑ(Ψ' e₁ e₂) − ((A' + b) x + ε ℑw) + b x
= A' ξ + ε k σ ℜw a₁ + ε ℑw b₁ + ε ℜw c₁ + ε ℑ(Ψ' e₁ R)`. -/
private theorem sine_step_identity (A' b ε k σ x ξ a₁ b₁ c₁ : ℝ) (Ψ' φ e₁ e₂ : ℂ) :
    A' * (x + ξ) + ε * (Ψ' * (e₁ * e₂)).im - ((A' + b) * x + ε * (Ψ' * φ * e₁).im) + b * x
      = A' * ξ + ε * k * σ * (Ψ' * φ * e₁).re * a₁ + ε * (Ψ' * φ * e₁).im * b₁
        + ε * (Ψ' * φ * e₁).re * c₁
        + ε * (Ψ' * e₁ * (e₂ - φ - φ * (Complex.I * (k : ℂ) * (σ : ℂ) * (a₁ : ℂ) + (b₁ : ℂ)
          + Complex.I * (c₁ : ℂ)))).im := by
  set w := Ψ' * φ * e₁ with hw
  have hC : Ψ' * (e₁ * e₂) - w = Ψ' * e₁ * (e₂ - φ - φ * (Complex.I * (k : ℂ) * (σ : ℂ)
      * (a₁ : ℂ) + (b₁ : ℂ) + Complex.I * (c₁ : ℂ)))
      + w * (Complex.I * (k : ℂ) * (σ : ℂ) * (a₁ : ℂ) + (b₁ : ℂ) + Complex.I * (c₁ : ℂ)) := by
    rw [hw]
    ring
  have hI : (w * (Complex.I * (k : ℂ) * (σ : ℂ) * (a₁ : ℂ) + (b₁ : ℂ)
      + Complex.I * (c₁ : ℂ))).im = k * σ * a₁ * w.re + b₁ * w.im + c₁ * w.re := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h := congrArg Complex.im hC
  rw [Complex.sub_im, Complex.add_im, hI] at h
  linear_combination ε * h

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ

/-! ### The closed forms -/

section Closed

variable {Ω : Type*} {E : Type*} [MeasurableSpace E] (ν : Measure E) (β₂ a ε k : ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (T : ℝ)

/-- The rotated character `Ψᵢ e^{ikXᵢ}`, `Ψᵢ = φ(k)^{N − i}`, along a forward path `X` on the
grid `tᵢ = iτ`, `τ = T / N`. -/
noncomputable def sineRot {N : ℕ} (X : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) (ω : Ω) : ℂ :=
  sineStepChar ν σ₀ h₀ (T / N) k ^ (N - (i : ℕ)) * Complex.exp (Complex.I * ((k * X i ω : ℝ) : ℂ))

/-- **The closed form of the integrand of the sine-terminal benchmark** at the node `i` along a
forward path `X`: with `Aᵢ₊₁ = a + β₂ (T − tᵢ₊₁)` and `c = Ψᵢ e^{ikXᵢ}`,
`Z̄ᵢ = Aᵢ₊₁ (σ₀, h₀) + ε k σ₀ ℜc (1, 0) + ε ℑc (0, cos(k h₀) − 1) + ε ℜc (0, sin(k h₀))`. -/
noncomputable def sineZbar {N : ℕ} (X : Fin (N + 1) → Ω → ℝ) (i : Fin N) (ω : Ω) :
    LevyL2Integrand 1 ν :=
  (a + β₂ * (T - ((i : ℕ) + 1) * (T / N))) • sineFwdIntegrand ν σ₀ h₀
    + (ε * k * σ₀ (0, 0) * (sineRot ν k σ₀ h₀ T X i.castSucc ω).re) • brownianUnit ν 0
    + (ε * (sineRot ν k σ₀ h₀ T X i.castSucc ω).im) • jumpIntegrand 1 ν (sineGammaRe ν h₀ k)
    + (ε * (sineRot ν k σ₀ h₀ T X i.castSucc ω).re) • jumpIntegrand 1 ν (sineGammaIm ν h₀ k)

end Closed

section Martingale

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] (D : LevyDriver.{u, v, w} P 1 ν)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
  (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (ε k T : ℝ)

/-- **The closed form of the martingale increment of the sine-terminal benchmark** at the node
`i` along a forward path `X`: `ΔM̄ᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)`, with `Ψᵢ₊₁ = φ(k)^{N − i − 1}` and
the one-step remainder `Rᵢ`. -/
noncomputable def sineDMbar {N : ℕ} (X : Fin (N + 1) → Ω → ℝ) (i : Fin N) (ω : Ω) : ℝ :=
  ε * (sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))
    * Complex.exp (Complex.I * ((k * X i.castSucc ω : ℝ) : ℂ))
    * sineCellRem D σ₀ h₀ k (T / N) i ω).im

variable {σ₀ h₀ ε k T} {β₂ a : ℝ}

/-- **The one-step identity of the closed forms.** Along a forward path with
`Xᵢ₊₁ = Xᵢ + ξᵢ`, `ξᵢ` the cell map of `(σ₀, h₀)` over `(tᵢ, tᵢ₊₁]`, and with `c = Ψᵢ e^{ikXᵢ}`,
`Ȳᵢ₊₁ − (Ȳᵢ − τ β₂ Xᵢ)
= Aᵢ₊₁ ξᵢ + ε k σ₀ ℜc ΔWᵢ + ε ℑc J(cos(k h₀) − 1) + ε ℜc J(sin(k h₀)) + ΔM̄ᵢ`. -/
theorem sineYbar_succ_sub {N : ℕ} (X : Fin (N + 1) → Ω → ℝ) (i : Fin N) (ω : Ω)
    (hX : X i.succ ω = X i.castSucc ω + levyCellMap D (gridNode (T / N) i)
      (gridNode (T / N) (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω) :
    sineYbar ν β₂ a ε k σ₀ h₀ T X i.succ ω
        - (sineYbar ν β₂ a ε k σ₀ h₀ T X i.castSucc ω - T / N * (β₂ * X i.castSucc ω))
      = (a + β₂ * (T - ((i : ℕ) + 1) * (T / N))) * levyCellMap D (gridNode (T / N) i)
          (gridNode (T / N) (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω
        + ε * k * σ₀ (0, 0) * (sineRot ν k σ₀ h₀ T X i.castSucc ω).re
          * levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1)) (brownianUnit ν 0) ω
        + ε * (sineRot ν k σ₀ h₀ T X i.castSucc ω).im
          * levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
            (jumpIntegrand 1 ν (sineGammaRe ν h₀ k)) ω
        + ε * (sineRot ν k σ₀ h₀ T X i.castSucc ω).re
          * levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
            (jumpIntegrand 1 ν (sineGammaIm ν h₀ k)) ω
        + sineDMbar D σ₀ h₀ ε k T X i ω := by
  simp only [sineYbar, sineRot, sineDMbar, sineCellRem, Fin.val_succ, Fin.val_castSucc, hX,
    Nat.cast_add, Nat.cast_one]
  set φ := sineStepChar ν σ₀ h₀ (T / N) k with hφ
  have hpow : φ ^ (N - (i : ℕ)) = φ ^ (N - ((i : ℕ) + 1)) * φ := by
    rw [← pow_succ]
    congr 1
    omega
  have hexp : Complex.exp (Complex.I * ((k * (X i.castSucc ω + levyCellMap D (gridNode (T / N) i)
      (gridNode (T / N) (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω) : ℝ) : ℂ))
      = Complex.exp (Complex.I * ((k * X i.castSucc ω : ℝ) : ℂ))
        * Complex.exp (Complex.I * ((k * levyCellMap D (gridNode (T / N) i)
          (gridNode (T / N) (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, hpow]
  have key := sine_step_identity (a + β₂ * (T - ((i : ℕ) + 1) * (T / N))) (T / N * β₂) ε k
    (σ₀ (0, 0)) (X i.castSucc ω) (levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
      (sineFwdIntegrand ν σ₀ h₀) ω)
    (levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1)) (brownianUnit ν 0) ω)
    (levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
      (jumpIntegrand 1 ν (sineGammaRe ν h₀ k)) ω)
    (levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
      (jumpIntegrand 1 ν (sineGammaIm ν h₀ k)) ω) (φ ^ (N - ((i : ℕ) + 1))) φ
    (Complex.exp (Complex.I * ((k * X i.castSucc ω : ℝ) : ℂ)))
    (Complex.exp (Complex.I * ((k * levyCellMap D (gridNode (T / N) i)
      (gridNode (T / N) (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ)))
  linear_combination key

end Martingale

/-! ### The step on a coefficient times a deterministic integrand -/

section Step

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {n : ℕ}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ n

/-- The increment of the integrand `A • h`, for a square-integrable `ℱᵢ`-measurable real `A`
and a deterministic integrand `h`, is `A · j h` over the cell `(tᵢ, tᵢ₊₁]`. -/
theorem levyL2GridDriversEnl_step_I_lpMeasSmulConst (i : Fin n) (h : LevyL2Integrand d ν)
    (A : lpMeas ℝ ℝ ((𝔇).ℱ i.castSucc) 2 P) :
    (((𝔇).step i).I (lpMeasSmulConst P ((𝔇).ℱ i.castSucc) h A) : Ω → ℝ)
      =ᵐ[P] fun ω => ((A : Lp ℝ 2 P) : Ω → ℝ) ω
        * levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) h ω :=
  coeFn_levyL2StepOver_I_lpMeasSmulConst D (enlJoint 𝒢₀ D h𝒢₀) (filtration_le_enlJoint D h𝒢₀)
    (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
    (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i) h A

end Step

end Dissertation.Aposteriori

/-! ### The closed forms along a forward half -/

namespace Dissertation.CoupledFBSDEJ.HForwardData

open Dissertation.Aposteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {T : ℝ} {N : ℕ} {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {D : LevyDriver.{u, v, w} P 1 ν} {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {hτ : 0 < T / N} {F : HForwardData (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N

local notation "𝕃" => Lp (LevyL2Integrand 1 ν) 2 P

/-- A continuous real function of a rotated character of the forward state is measurable at
the node. -/
private theorem stronglyMeasurable_rot_coeff (g : ℂ → ℝ) (hg : Continuous g) (Ψ : ℂ)
    (j : Fin (N + 1)) :
    StronglyMeasurable[(𝔇).ℱ j]
      fun ω => g (Ψ * Complex.exp (Complex.I * ((k * F.X j ω : ℝ) : ℂ))) := by
  have hc : Continuous fun x : ℝ => g (Ψ * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) :=
    hg.comp (by fun_prop)
  exact hc.comp_stronglyMeasurable (F.adapted_X j)

/-- A real function of a rotated character bounded by the modulus is bounded by `|Ψ|`. -/
private theorem abs_rot_coeff_le (g : ℂ → ℝ) (hgb : ∀ z, |g z| ≤ ‖z‖) (Ψ : ℂ) (x : ℝ) :
    |g (Ψ * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)))| ≤ ‖Ψ‖ :=
  (hgb _).trans (by rw [norm_mul, norm_exp_I_mul_ofReal, mul_one])

/-- **The closed-form integrand is an integrand of the step.** Along a forward half, at the node
`i`, there is a square-integrable `ℱᵢ`-measurable integrand equal to `Z̄ᵢ`, and its increment
is `Iᵢ Z̄ᵢ = Aᵢ₊₁ ξᵢ + ε k σ₀ ℜc ΔWᵢ + ε ℑc J(cos(k h₀) − 1) + ε ℜc J(sin(k h₀))`, with
`c = Ψᵢ e^{ikXᵢ}`. -/
theorem exists_lpMeas_sineZbar (i : Fin N) :
    ∃ V : lpMeas (LevyL2Integrand 1 ν) ℝ ((𝔇).ℱ i.castSucc) 2 P,
      ((V : Lp (LevyL2Integrand 1 ν) 2 P) : Ω → LevyL2Integrand 1 ν)
          =ᵐ[P] sineZbar ν β₂ a ε k σ₀ h₀ T F.X i
        ∧ (((𝔇).step i).I V : Ω → ℝ) =ᵐ[P] fun ω =>
          (a + β₂ * (T - ((i : ℕ) + 1) * (T / N))) * levyCellMap D (gridNode (T / N) i)
              (gridNode (T / N) (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω
            + ε * k * σ₀ (0, 0) * (sineRot ν k σ₀ h₀ T F.X i.castSucc ω).re
              * levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1)) (brownianUnit ν 0) ω
            + ε * (sineRot ν k σ₀ h₀ T F.X i.castSucc ω).im
              * levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
                (jumpIntegrand 1 ν (sineGammaRe ν h₀ k)) ω
            + ε * (sineRot ν k σ₀ h₀ T F.X i.castSucc ω).re
              * levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
                (jumpIntegrand 1 ν (sineGammaIm ν h₀ k)) ω := by
  have hle := (𝔇).le_ambient i.castSucc
  set Ψ : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i.castSucc : Fin (N + 1)) : ℕ)) with hΨ
  have hre := stronglyMeasurable_rot_coeff (F := F) (k := k) Complex.re Complex.continuous_re Ψ
    i.castSucc
  have him := stronglyMeasurable_rot_coeff (F := F) (k := k) Complex.im Complex.continuous_im Ψ
    i.castSucc
  have hL : ∀ {f : Ω → ℝ}, StronglyMeasurable[(𝔇).ℱ i.castSucc] f → (∀ ω, |f ω| ≤ ‖Ψ‖) →
      MemLp f 2 P := fun hfm hfb =>
    MemLp.of_bound (hfm.mono hle).aestronglyMeasurable _
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfb ω)
  have hreL := hL hre fun ω => abs_rot_coeff_le (k := k) Complex.re Complex.abs_re_le_norm Ψ _
  have himL := hL him fun ω => abs_rot_coeff_le (k := k) Complex.im Complex.abs_im_le_norm Ψ _
  set A' : ℝ := a + β₂ * (T - ((i : ℕ) + 1) * (T / N)) with hA'
  set r : ℝ := ε * k * σ₀ (0, 0) with hr
  set C₀ := toLpMeas ((𝔇).ℱ i.castSucc) (memLp_const (μ := P) A') stronglyMeasurable_const
    with hC₀
  set C₁ := toLpMeas ((𝔇).ℱ i.castSucc) (hreL.const_mul r) (hre.const_mul r) with hC₁
  set C₂ := toLpMeas ((𝔇).ℱ i.castSucc) (himL.const_mul ε) (him.const_mul ε) with hC₂
  set C₃ := toLpMeas ((𝔇).ℱ i.castSucc) (hreL.const_mul ε) (hre.const_mul ε) with hC₃
  have hc₀ : ((C₀ : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun _ => A' := (memLp_const A').coeFn_toLp
  have hc₁ : ((C₁ : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => r * (Ψ * Complex.exp (Complex.I
      * ((k * F.X i.castSucc ω : ℝ) : ℂ))).re := (hreL.const_mul r).coeFn_toLp
  have hc₂ : ((C₂ : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => ε * (Ψ * Complex.exp (Complex.I
      * ((k * F.X i.castSucc ω : ℝ) : ℂ))).im := (himL.const_mul ε).coeFn_toLp
  have hc₃ : ((C₃ : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => ε * (Ψ * Complex.exp (Complex.I
      * ((k * F.X i.castSucc ω : ℝ) : ℂ))).re := (hreL.const_mul ε).coeFn_toLp
  set e₀ : LevyL2Integrand 1 ν := brownianUnit ν 0 with he₀
  set g₂ : LevyL2Integrand 1 ν := jumpIntegrand 1 ν (sineGammaRe ν h₀ k) with hg₂
  set g₃ : LevyL2Integrand 1 ν := jumpIntegrand 1 ν (sineGammaIm ν h₀ k) with hg₃
  set V₀ := lpMeasSmulConst P ((𝔇).ℱ i.castSucc) (sineFwdIntegrand ν σ₀ h₀) C₀ with hV₀
  set V₁ := lpMeasSmulConst P ((𝔇).ℱ i.castSucc) e₀ C₁ with hV₁
  set V₂ := lpMeasSmulConst P ((𝔇).ℱ i.castSucc) g₂ C₂ with hV₂
  set V₃ := lpMeasSmulConst P ((𝔇).ℱ i.castSucc) g₃ C₃ with hV₃
  refine ⟨V₀ + V₁ + V₂ + V₃, ?_, ?_⟩
  · have e : ((V₀ + V₁ + V₂ + V₃ : lpMeas (LevyL2Integrand 1 ν) ℝ ((𝔇).ℱ i.castSucc) 2 P)
        : Lp (LevyL2Integrand 1 ν) 2 P) = (V₀ : 𝕃) + (V₁ : 𝕃) + (V₂ : 𝕃)
          + (V₃ : 𝕃) :=
      rfl
    rw [e]
    filter_upwards [Lp.coeFn_add ((V₀ : 𝕃) + (V₁ : 𝕃) + (V₂ : 𝕃))
        (V₃ : 𝕃), Lp.coeFn_add ((V₀ : 𝕃) + (V₁ : 𝕃)) (V₂ : 𝕃),
      Lp.coeFn_add (V₀ : 𝕃) (V₁ : 𝕃),
      coeFn_lpMeasSmulConst (sineFwdIntegrand ν σ₀ h₀) C₀, coeFn_lpMeasSmulConst e₀ C₁,
      coeFn_lpMeasSmulConst g₂ C₂, coeFn_lpMeasSmulConst g₃ C₃, hc₀, hc₁, hc₂, hc₃]
      with ω e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.add_apply, e4, e5, e6, e7, e8, e9, e10, e11]
    rfl
  · rw [map_add, map_add, map_add]
    filter_upwards [Lp.coeFn_add (((𝔇).step i).I V₀ + ((𝔇).step i).I V₁ + ((𝔇).step i).I V₂)
        (((𝔇).step i).I V₃),
      Lp.coeFn_add (((𝔇).step i).I V₀ + ((𝔇).step i).I V₁) (((𝔇).step i).I V₂),
      Lp.coeFn_add (((𝔇).step i).I V₀) (((𝔇).step i).I V₁),
      levyL2GridDriversEnl_step_I_lpMeasSmulConst D h𝒢₀ hind₀ hτ i (sineFwdIntegrand ν σ₀ h₀) C₀,
      levyL2GridDriversEnl_step_I_lpMeasSmulConst D h𝒢₀ hind₀ hτ i e₀ C₁,
      levyL2GridDriversEnl_step_I_lpMeasSmulConst D h𝒢₀ hind₀ hτ i g₂ C₂,
      levyL2GridDriversEnl_step_I_lpMeasSmulConst D h𝒢₀ hind₀ hτ i g₃ C₃, hc₀, hc₁, hc₂, hc₃]
      with ω e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.add_apply, e4, e5, e6, e7, e8, e9, e10, e11]
    rfl

/-- **The closed-form martingale increment is square-integrable.** -/
theorem memLp_sineDMbar (i : Fin N) :
    MemLp (sineDMbar D σ₀ h₀ ε k T F.X i) 2 P := by
  set Ψ' : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1)) with hΨ'
  have hre := stronglyMeasurable_rot_coeff (F := F) (k := k) Complex.re Complex.continuous_re Ψ'
    i.castSucc
  have him := stronglyMeasurable_rot_coeff (F := F) (k := k) Complex.im Complex.continuous_im Ψ'
    i.castSucc
  have h1 := (sineRemImTemplate D h𝒢₀ hind₀ σ₀ h₀ k hτ N i).memLp_coeff_mul_of_abs_le hre
    fun ω => abs_rot_coeff_le (k := k) Complex.re Complex.abs_re_le_norm Ψ' _
  have h2 := (sineRemReTemplate D h𝒢₀ hind₀ σ₀ h₀ k hτ N i).memLp_coeff_mul_of_abs_le him
    fun ω => abs_rot_coeff_le (k := k) Complex.im Complex.abs_im_le_norm Ψ' _
  refine ((h1.add h2).const_mul ε).ae_eq (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, sineRemImTemplate_val, sineRemReTemplate_val, sineDMbar,
    Complex.mul_im]
  ring

/-- **The closed-form martingale increment is orthogonal to every increment** `Iᵢ U` of a
square-integrable `ℱᵢ`-measurable integrand. -/
theorem inner_I_sineDMbar (i : Fin N) (hΔ : MemLp (sineDMbar D σ₀ h₀ ε k T F.X i) 2 P)
    (U : lpMeas (LevyL2Integrand 1 ν) ℝ ((𝔇).ℱ i.castSucc) 2 P) :
    inner ℝ (((𝔇).step i).I U) (hΔ.toLp _) = 0 := by
  set Ψ' : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1)) with hΨ'
  have hre := stronglyMeasurable_rot_coeff (F := F) (k := k) Complex.re Complex.continuous_re Ψ'
    i.castSucc
  have him := stronglyMeasurable_rot_coeff (F := F) (k := k) Complex.im Complex.continuous_im Ψ'
    i.castSucc
  have hreb := fun ω => abs_rot_coeff_le (k := k) Complex.re Complex.abs_re_le_norm Ψ'
    (F.X i.castSucc ω)
  have himb := fun ω => abs_rot_coeff_le (k := k) Complex.im Complex.abs_im_le_norm Ψ'
    (F.X i.castSucc ω)
  set Ψi := sineRemImTemplate D h𝒢₀ hind₀ σ₀ h₀ k hτ N i with hΨi
  set Ψr := sineRemReTemplate D h𝒢₀ hind₀ σ₀ h₀ k hτ N i with hΨr
  have h1 := Ψi.integral_incrFun_mul_coeff_mul_val hre hreb U
  have h2 := Ψr.integral_incrFun_mul_coeff_mul_val him himb U
  have hI := ((𝔇).step i).memLp_incrFun U
  have i1 : Integrable (fun ω => ((𝔇).step i).incrFun U ω * ((Ψ' * Complex.exp (Complex.I
      * ((k * F.X i.castSucc ω : ℝ) : ℂ))).re * Ψi.val ω)) P :=
    hI.integrable_mul (Ψi.memLp_coeff_mul_of_abs_le hre hreb)
  have i2 : Integrable (fun ω => ((𝔇).step i).incrFun U ω * ((Ψ' * Complex.exp (Complex.I
      * ((k * F.X i.castSucc ω : ℝ) : ℂ))).im * Ψr.val ω)) P :=
    hI.integrable_mul (Ψr.memLp_coeff_mul_of_abs_le him himb)
  rw [L2.inner_def]
  have e : ∀ᵐ ω ∂P, inner ℝ ((((𝔇).step i).I U : Lp ℝ 2 P) ω) ((hΔ.toLp _ : Lp ℝ 2 P) ω)
      = ε * (((𝔇).step i).incrFun U ω * ((Ψ' * Complex.exp (Complex.I
          * ((k * F.X i.castSucc ω : ℝ) : ℂ))).re * Ψi.val ω))
        + ε * (((𝔇).step i).incrFun U ω * ((Ψ' * Complex.exp (Complex.I
          * ((k * F.X i.castSucc ω : ℝ) : ℂ))).im * Ψr.val ω)) := by
    filter_upwards [((𝔇).step i).coeFn_I_ae_eq_incrFun U, hΔ.coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, hΨi, hΨr, sineRemImTemplate_val,
      sineRemReTemplate_val, sineDMbar, Complex.mul_im]
    ring
  rw [integral_congr_ae e, integral_add (i1.const_mul ε) (i2.const_mul ε), integral_const_mul,
    integral_const_mul, h1, h2, mul_zero, add_zero]

end Dissertation.CoupledFBSDEJ.HForwardData

/-! ### The integrand and the martingale of an exact solution -/

namespace Dissertation.CoupledFBSDEJ.HVecTuple

open Dissertation.Aposteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {T : ℝ} {N : ℕ} {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {D : LevyDriver.{u, v, w} P 1 ν} {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {hτ : 0 < T / N} {Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N

/-- **The integrand and the martingale increment of the sine-terminal benchmark.** On the grid
drivers over the enlarged filtration, every exact solution following the benchmark, whatever its
initial value, has at every node `Zᵢ = Z̄ᵢ` and `Mᵢ₊₁ − Mᵢ = ΔM̄ᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)` almost
surely. -/
theorem Z_ae_eq_sineZbar_and_dM_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    (Θ.bwd 0).Z i =ᵐ[P] sineZbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X i
      ∧ (fun ω => (Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω)
        =ᵐ[P] sineDMbar D σ₀ h₀ ε k T (Θ.fwd 0).X i := by
  obtain ⟨V, hVf, hVI⟩ := HForwardData.exists_lpMeas_sineZbar (F := Θ.fwd 0) (β₂ := β₂)
    (a := a) (ε := ε) (k := k) (σ₀ := σ₀) (h₀ := h₀) i
  have hΔ := HForwardData.memLp_sineDMbar (F := Θ.fwd 0) (ε := ε) (k := k) (σ₀ := σ₀)
    (h₀ := h₀) i
  have hkey : ((Θ.bwd 0).memLp_M i.succ).toLp _ - ((Θ.bwd 0).memLp_M i.castSucc).toLp _
      = hΔ.toLp _ + ((𝔇).step i).I (V - (Θ.bwd 0).Zv i) := by
    refine Lp.ext ?_
    have hB := (hS.bwd 0).backward i
    have hτeq : (𝔇).τ = T / N := rfl
    filter_upwards [Lp.coeFn_sub (((Θ.bwd 0).memLp_M i.succ).toLp _)
        (((Θ.bwd 0).memLp_M i.castSucc).toLp _), ((Θ.bwd 0).memLp_M i.succ).coeFn_toLp,
      ((Θ.bwd 0).memLp_M i.castSucc).coeFn_toLp,
      Lp.coeFn_add (hΔ.toLp _) (((𝔇).step i).I (V - (Θ.bwd 0).Zv i)), hΔ.coeFn_toLp,
      Lp.coeFn_sub (((𝔇).step i).I V) (((𝔇).step i).I ((Θ.bwd 0).Zv i)),
      ((𝔇).step i).coeFn_I_ae_eq_incrFun ((Θ.bwd 0).Zv i), hVI, hB,
      Y_ae_eq_sineYbar_of_sineCoeffs hS hF i.succ, Y_ae_eq_sineYbar_of_sineCoeffs hS hF i.castSucc,
      X_succ_ae_eq_of_sineCoeffs hS hF i] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, h5, map_sub, h6, Pi.sub_apply, h7, h8]
    have hstep := sineYbar_succ_sub D (β₂ := β₂) (a := a) (ε := ε) (k := k) (Θ.fwd 0).X i ω h12
    have hf : (Θ.bwd 0).f i ω = β₂ * (Θ.fwd 0).X i.castSucc ω := by
      rw [f_eq_of_sineCoeffs hF i]
    linear_combination -h9 + h10 - h11 + (𝔇).τ * hf + hstep
      + β₂ * (Θ.fwd 0).X i.castSucc ω * hτeq
  have hself : inner ℝ (((𝔇).step i).I (V - (Θ.bwd 0).Zv i))
      (((𝔇).step i).I (V - (Θ.bwd 0).Zv i)) = 0 := by
    have e : ((𝔇).step i).I (V - (Θ.bwd 0).Zv i)
        = (((Θ.bwd 0).memLp_M i.succ).toLp _ - ((Θ.bwd 0).memLp_M i.castSucc).toLp _)
          - hΔ.toLp _ := by
      rw [hkey]
      abel
    nth_rewrite 2 [e]
    rw [inner_sub_right, (Θ.bwd 0).M_orth i, HForwardData.inner_I_sineDMbar i hΔ, sub_zero]
  rw [((𝔇).step i).inner_I_I, mul_eq_zero, inner_self_eq_zero, sub_eq_zero] at hself
  have hVZ : V = (Θ.bwd 0).Zv i := hself.resolve_left hτ.ne'
  rw [hVZ, sub_self, map_zero, add_zero] at hkey
  refine ⟨?_, ?_⟩
  · filter_upwards [((Θ.bwd 0).memLp_Z i).coeFn_toLp, hVf] with ω h1 h2
    rw [← h1, ← h2, hVZ]
    rfl
  · filter_upwards [Lp.coeFn_sub (((Θ.bwd 0).memLp_M i.succ).toLp _)
        (((Θ.bwd 0).memLp_M i.castSucc).toLp _), ((Θ.bwd 0).memLp_M i.succ).coeFn_toLp,
      ((Θ.bwd 0).memLp_M i.castSucc).coeFn_toLp, hΔ.coeFn_toLp] with ω h1 h2 h3 h4
    rw [← h4, ← hkey, h1, Pi.sub_apply, h2, h3]

/-- **The integrand of the sine-terminal benchmark.** Every exact solution following the
benchmark has `Zᵢ = Z̄ᵢ` almost surely at every node. -/
theorem Z_ae_eq_sineZbar_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    (Θ.bwd 0).Z i =ᵐ[P] sineZbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X i :=
  (Z_ae_eq_sineZbar_and_dM_of_sineCoeffs hS hF i).1

/-- **The martingale increment of the sine-terminal benchmark.** Every exact solution following
the benchmark has `Mᵢ₊₁ − Mᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)` almost surely at every node, with
`Rᵢ = e^{ikξᵢ} − φ − φ (i k σ₀ ΔWᵢ + J(γ))`. -/
theorem dM_ae_eq_sineDMbar_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    (fun ω => (Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω)
      =ᵐ[P] sineDMbar D σ₀ h₀ ε k T (Θ.fwd 0).X i :=
  (Z_ae_eq_sineZbar_and_dM_of_sineCoeffs hS hF i).2

end Dissertation.CoupledFBSDEJ.HVecTuple
