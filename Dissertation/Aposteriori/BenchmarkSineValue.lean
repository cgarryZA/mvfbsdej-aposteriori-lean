/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkSineCell

/-!
# The exact value process of the sine-terminal benchmark

For the sine-terminal benchmark of §8.1.3, `b = 0`, `σ = σ₀`, `h = h₀`, `f = β₂ x`,
`g(x) = a x + ε sin(k x)`, on the grid drivers over the enlarged filtration with nodes
`tᵢ = iτ`, `τ = T / N`, every exact solution has the forward state `Xᵢ₊₁ = Xᵢ + ξᵢ`, with `ξᵢ`
the cell map of `s₀ = (σ₀, h₀)` over `(tᵢ, tᵢ₊₁]`. The cell map is independent of the node
σ-algebra `ℱᵢ` and centred, and its character is the one-step characteristic factor

`φ(u) = E[e^{iuξᵢ}] = exp (τ ψ(u))`,   `ψ(u) = −u² σ₀² / 2 + ∫ (e^{iuh₀} − 1 − iuh₀) dν`,

so, conditionally on `ℱᵢ`,

`E[e^{iuXᵢ₊₁} | ℱᵢ] = e^{iuXᵢ} φ(u)`,   `E[Xᵢ₊₁ | ℱᵢ] = Xᵢ`.

With `Ψᵢ = φ(k)^{N − i}` and `Aᵢ = a + β₂ (T − tᵢ)`, so that `Ψ_N = 1`, `Ψᵢ₊₁ φ(k) = Ψᵢ` and
`Aᵢ₊₁ = Aᵢ − τ β₂`, the closed form

`Ȳᵢ = Aᵢ Xᵢ + ε ℑ(Ψᵢ e^{ikXᵢ})`

meets the terminal condition `Ȳ_N = g(X_N)` and satisfies `E[Ȳᵢ₊₁ | ℱᵢ] = Ȳᵢ − τ β₂ Xᵢ`. The
backward relation of the scheme gives `E[Yᵢ₊₁ | ℱᵢ] = Yᵢ − τ fᵢ = Yᵢ − τ β₂ Xᵢ`, since the increment
`Iᵢ Zᵢ` and the martingale increment are conditionally centred. Backward induction from
`Y_N = g(X_N)` therefore identifies the value process of every exact solution with the closed
form: `Yᵢ = Ȳᵢ` almost surely at every node, whatever the initial value.

## Main definitions

* `sineStepChar` — the one-step characteristic factor `φ(u) = exp (τ ψ(u))`.
* `sineYbar` — the closed form `Ȳᵢ = Aᵢ Xᵢ + ε ℑ(Ψᵢ e^{ikXᵢ})` along a forward path.

## Main statements

* `HBackwardData.IsScheme.condExp_Y_succ` — `E[Yᵢ₊₁ | ℱᵢ] = Yᵢ − τ fᵢ` for a backward half solving
  the scheme.
* `integral_exp_sineCell` — `E[e^{iuξᵢ}] = φ(u)`.
* `sineYbar_last` — `Ȳ_N = a X_N + ε sin(k X_N)`.
* `HVecTuple.condExp_exp_X_succ_of_sineCoeffs` — `E[e^{iuXᵢ₊₁} | ℱᵢ] = e^{iuXᵢ} φ(u)`.
* `HVecTuple.condExp_X_succ_of_sineCoeffs` — `E[Xᵢ₊₁ | ℱᵢ] = Xᵢ`.
* `HVecTuple.condExp_sineYbar_succ_of_sineCoeffs` — `E[Ȳᵢ₊₁ | ℱᵢ] = Ȳᵢ − τ β₂ Xᵢ`.
* `HVecTuple.Y_ae_eq_sineYbar_of_sineCoeffs` — `Yᵢ = Ȳᵢ` for every exact solution.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver
  Dissertation.OneStep Dissertation.WellPosedness.Enlarged

/-- The norm of `e^{ix}` is one. -/
private theorem norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The imaginary part of `e^{ix}` is `sin x`. -/
private theorem im_exp_I_mul_ofReal (x : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm]
  exact Complex.exp_ofReal_mul_I_im x

/-! ### The backward relation in conditional form -/

namespace Dissertation.CoupledFBSDEJ

section Backward

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} {D : HGridDrivers μ N H}

/-- **The backward relation in conditional form.** For a backward half solving the scheme, the
increment `Iᵢ Zᵢ` and the martingale increment are conditionally centred, so
`E[Yᵢ₊₁ | ℱᵢ] = Yᵢ − τ fᵢ`. -/
theorem HBackwardData.IsScheme.condExp_Y_succ {B : HBackwardData D} (hB : B.IsScheme)
    (i : Fin N) :
    μ[B.Y i.succ | D.ℱ i.castSucc] =ᵐ[μ] fun ω => B.Y i.castSucc ω - D.τ * B.f i ω := by
  have hm := D.le_ambient i.castSucc
  have hA : MemLp (fun ω => B.Y i.castSucc ω - D.τ * B.f i ω) 2 μ :=
    (B.memLp_Y _).sub ((B.memLp_f i).const_mul D.τ)
  have hAm : StronglyMeasurable[D.ℱ i.castSucc] fun ω => B.Y i.castSucc ω - D.τ * B.f i ω :=
    (B.adapted_Y _).sub ((B.adapted_f i).const_mul D.τ)
  have hA1 : Integrable (fun ω => B.Y i.castSucc ω - D.τ * B.f i ω) μ := hA.integrable one_le_two
  have hI : Integrable ((D.step i).incrFun (B.Zv i)) μ :=
    ((D.step i).memLp_incrFun (B.Zv i)).integrable one_le_two
  have hM : Integrable (fun ω => B.M i.succ ω - B.M i.castSucc ω) μ :=
    ((B.memLp_M _).sub (B.memLp_M _)).integrable one_le_two
  have hIc : μ[(D.step i).incrFun (B.Zv i) | D.ℱ i.castSucc] =ᵐ[μ] 0 :=
    (condExp_congr_ae ((D.step i).coeFn_I_ae_eq_incrFun (B.Zv i)).symm).trans
      ((D.step i).condExp_I_eq_zero (B.Zv i) hm)
  have e : B.Y i.succ =ᵐ[μ] (fun ω => B.Y i.castSucc ω - D.τ * B.f i ω)
      + (D.step i).incrFun (B.Zv i) + fun ω => B.M i.succ ω - B.M i.castSucc ω := by
    filter_upwards [hB.backward i] with ω hω
    rw [hω]
    rfl
  refine (condExp_congr_ae e).trans ?_
  filter_upwards [condExp_add (hA1.add hI) hM (D.ℱ i.castSucc),
    condExp_add hA1 hI (D.ℱ i.castSucc), hIc, B.M_mart i] with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, condExp_of_stronglyMeasurable hm hAm hA1]
  simp

end Backward

end Dissertation.CoupledFBSDEJ

/-! ### The closed form -/

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ

section Closed

variable {Ω : Type*} {E : Type*} [MeasurableSpace E] (ν : Measure E) (β₂ a ε k : ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (T : ℝ)

/-- The one-step characteristic factor `φ(u) = exp (τ ψ(u))` of the sine-terminal benchmark, with
`ψ(u) = −u² σ₀² / 2 + ∫ (e^{iuh₀} − 1 − iuh₀) dν` the Lévy exponent of the forward integrand
`(σ₀, h₀)`. -/
noncomputable def sineStepChar (τ u : ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * sineLevyExponent ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) u)

/-- **The closed form of the value process of the sine-terminal benchmark** along a forward
path `X` on the grid `tᵢ = iτ`, `τ = T / N`: `Ȳᵢ = Aᵢ Xᵢ + ε ℑ(Ψᵢ e^{ikXᵢ})` with
`Aᵢ = a + β₂ (T − tᵢ)` and `Ψᵢ = φ(k)^{N − i}`, `φ(k) = exp (τ ψ(k))`. -/
noncomputable def sineYbar {N : ℕ} (X : Fin (N + 1) → Ω → ℝ) (i : Fin (N + 1)) (ω : Ω) : ℝ :=
  (a + β₂ * (T - ((i : ℕ) : ℝ) * (T / N))) * X i ω
    + ε * (sineStepChar ν σ₀ h₀ (T / N) k ^ (N - (i : ℕ))
      * Complex.exp (Complex.I * ((k * X i ω : ℝ) : ℂ))).im

variable {ν β₂ a ε k σ₀ h₀ T}

/-- **The terminal value of the closed form**: `Ψ_N = 1` and `A_N = a`, so
`Ȳ_N = a X_N + ε sin(k X_N)`. -/
theorem sineYbar_last {N : ℕ} (hN : N ≠ 0) (X : Fin (N + 1) → Ω → ℝ) (ω : Ω) :
    sineYbar ν β₂ a ε k σ₀ h₀ T X (Fin.last N) ω
      = a * X (Fin.last N) ω + ε * Real.sin (k * X (Fin.last N) ω) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hT : T - (N : ℝ) * (T / N) = 0 := by
    field_simp
    ring
  rw [sineYbar, Fin.val_last, hT, Nat.sub_self, pow_zero, one_mul, mul_zero, add_zero,
    im_exp_I_mul_ofReal]

end Closed

/-! ### The one-step characteristic factor -/

section Cell

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] (D : LevyDriver.{u, v, w} P 1 ν)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)

/-- **The one-step characteristic factor is the character of the cell map**: for the cell map
`ξᵢ = σ₀ ΔWᵢ + ∫ h₀ dÑ` of the forward integrand over `(tᵢ, tᵢ₊₁]`, `E[e^{iuξᵢ}] = φ(u)`. -/
theorem integral_exp_sineCell {τ : ℝ} (hτ : 0 < τ) (i : ℕ) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((u * levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
      (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ)) ∂P = sineStepChar ν σ₀ h₀ τ u := by
  rw [integral_exp_levyCellMap D _ (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i).le u,
    gridNode_succ_sub]
  rfl

end Cell

end Dissertation.Aposteriori

/-! ### The value process of an exact solution -/

namespace Dissertation.CoupledFBSDEJ.HVecTuple

open Dissertation.Aposteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {T : ℝ} {N : ℕ} {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {D : LevyDriver.{u, v, w} P 1 ν} {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {hτ : 0 < T / N} {Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N

/-- **The conditional character of the forward state.** For an exact solution following the
sine-terminal benchmark, `E[e^{iuXᵢ₊₁} | ℱᵢ] = e^{iuXᵢ} φ(u)`. -/
theorem condExp_exp_X_succ_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (l : ℝ) (i : Fin N) :
    P[fun ω => Complex.exp (Complex.I * ((l * (Θ.fwd 0).X i.succ ω : ℝ) : ℂ))
        | (𝔇).ℱ i.castSucc]
      =ᵐ[P] fun ω => Complex.exp (Complex.I * ((l * (Θ.fwd 0).X i.castSucc ω : ℝ) : ℂ))
        * sineStepChar ν σ₀ h₀ (T / N) l := by
  have hm := (𝔇).le_ambient i.castSucc
  have h𝒞 := (levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).le_ambient i
  have hcexp : Continuous fun x : ℝ => Complex.exp (Complex.I * ((l * x : ℝ) : ℂ)) := by
    fun_prop
  set f : Ω → ℂ := fun ω => Complex.exp (Complex.I * ((l * (Θ.fwd 0).X i.castSucc ω : ℝ) : ℂ))
    with hf
  set g : Ω → ℂ := fun ω => Complex.exp (Complex.I * ((l * levyCellMap D (gridNode (T / N) i)
    (gridNode (T / N) (i + 1)) (sineFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ)) with hg
  have hfm : StronglyMeasurable[(𝔇).ℱ i.castSucc] f :=
    hcexp.comp_stronglyMeasurable ((Θ.fwd 0).adapted_X i.castSucc)
  have hgm : StronglyMeasurable[(levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i] g :=
    hcexp.comp_stronglyMeasurable
      ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).stronglyMeasurable_j i (sineFwdIntegrand ν σ₀ h₀))
  have hgi : Integrable g P :=
    Integrable.of_bound (hgm.mono h𝒞).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_exp_I_mul_ofReal _).le)
  have hfgi : Integrable (fun ω => ContinuousLinearMap.mul ℝ ℂ (f ω) (g ω)) P := by
    refine Integrable.of_bound ((hfm.mono hm).mul (hgm.mono h𝒞)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [ContinuousLinearMap.mul_apply', norm_mul, hf, hg, norm_exp_I_mul_ofReal,
      norm_exp_I_mul_ofReal, one_mul]
  have hpt : (fun ω => Complex.exp (Complex.I * ((l * (Θ.fwd 0).X i.succ ω : ℝ) : ℂ)))
      =ᵐ[P] fun ω => ContinuousLinearMap.mul ℝ ℂ (f ω) (g ω) := by
    filter_upwards [X_succ_ae_eq_of_sineCoeffs hS hF i] with ω hω
    rw [hω, ContinuousLinearMap.mul_apply', hf, hg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine (condExp_congr_ae hpt).trans
    ((condExp_bilin_of_stronglyMeasurable_left _ hfm hfgi hgi).trans ?_)
  filter_upwards [condExp_indep_eq h𝒞 hm hgm ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).indep i)]
    with ω hω
  rw [ContinuousLinearMap.mul_apply', hω, hg, integral_exp_sineCell D σ₀ h₀ hτ i l]

/-- **The forward state is a martingale along the grid.** For an exact solution following the
sine-terminal benchmark, `E[Xᵢ₊₁ | ℱᵢ] = Xᵢ`. -/
theorem condExp_X_succ_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    P[(Θ.fwd 0).X i.succ | (𝔇).ℱ i.castSucc] =ᵐ[P] (Θ.fwd 0).X i.castSucc := by
  have hm := (𝔇).le_ambient i.castSucc
  have hXi : Integrable ((Θ.fwd 0).X i.castSucc) P :=
    ((Θ.fwd 0).memLp_X _).integrable one_le_two
  have hξm := (levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).stronglyMeasurable_j i
    (sineFwdIntegrand ν σ₀ h₀)
  rw [levyL2CellSigmaEnl_j] at hξm
  have hξi : Integrable (levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
      (sineFwdIntegrand ν σ₀ h₀)) P :=
    (memLp_levyCellMap D (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)
      (sineFwdIntegrand ν σ₀ h₀)).integrable one_le_two
  have e : (Θ.fwd 0).X i.succ =ᵐ[P] (Θ.fwd 0).X i.castSucc
      + levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
        (sineFwdIntegrand ν σ₀ h₀) := by
    filter_upwards [X_succ_ae_eq_of_sineCoeffs hS hF i] with ω hω
    rw [hω]
    rfl
  refine (condExp_congr_ae e).trans ?_
  filter_upwards [condExp_add hXi hξi ((𝔇).ℱ i.castSucc),
    condExp_indep_eq ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).le_ambient i) hm hξm
      ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).indep i)] with ω h1 h2
  rw [h1, Pi.add_apply, h2, condExp_of_stronglyMeasurable hm ((Θ.fwd 0).adapted_X _) hXi,
    integral_levyCellMap D (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i), add_zero]

/-- **The exact backward identity of the closed form.** Along an exact solution following the
sine-terminal benchmark, `E[Ȳᵢ₊₁ | ℱᵢ] = Ȳᵢ − τ β₂ Xᵢ`: the forward state is a martingale,
`Aᵢ₊₁ = Aᵢ − τ β₂`, and `Ψᵢ₊₁ E[e^{ikXᵢ₊₁} | ℱᵢ] = Ψᵢ₊₁ φ(k) e^{ikXᵢ} = Ψᵢ e^{ikXᵢ}`. -/
theorem condExp_sineYbar_succ_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    P[sineYbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X i.succ | (𝔇).ℱ i.castSucc]
      =ᵐ[P] fun ω => sineYbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X i.castSucc ω
        - T / N * β₂ * (Θ.fwd 0).X i.castSucc ω := by
  set A' : ℝ := a + β₂ * (T - ((i.succ : Fin (N + 1)) : ℕ) * (T / N)) with hA'
  set Ψ' : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i.succ : Fin (N + 1)) : ℕ)) with hΨ'
  set L : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ Ψ') with hL
  have hLz : ∀ z, L z = (Ψ' * z).im := fun z => by simp [hL]
  have hcexp : Continuous fun x : ℝ => Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) := by
    fun_prop
  have hX1 := (Θ.fwd 0).memLp_X i.succ
  have he : Integrable (fun ω => Complex.exp (Complex.I
      * ((k * (Θ.fwd 0).X i.succ ω : ℝ) : ℂ))) P :=
    Integrable.of_bound (hcexp.comp_aestronglyMeasurable hX1.aestronglyMeasurable) 1
      (ae_of_all _ fun ω => (norm_exp_I_mul_ofReal _).le)
  have hsplit : sineYbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X i.succ
      = A' • (Θ.fwd 0).X i.succ + ε • (L ∘ fun ω => Complex.exp (Complex.I
        * ((k * (Θ.fwd 0).X i.succ ω : ℝ) : ℂ))) := by
    funext ω
    simp only [sineYbar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hLz,
      hA', hΨ']
  have hLe : Integrable (L ∘ fun ω => Complex.exp (Complex.I
      * ((k * (Θ.fwd 0).X i.succ ω : ℝ) : ℂ))) P := L.integrable_comp he
  rw [hsplit]
  refine (condExp_add ((hX1.integrable one_le_two).smul A') (hLe.smul ε) _).trans ?_
  filter_upwards [condExp_smul (μ := P) A' ((Θ.fwd 0).X i.succ) ((𝔇).ℱ i.castSucc),
    condExp_smul (μ := P) ε (L ∘ fun ω => Complex.exp (Complex.I
      * ((k * (Θ.fwd 0).X i.succ ω : ℝ) : ℂ))) ((𝔇).ℱ i.castSucc),
    condExp_X_succ_of_sineCoeffs hS hF i,
    L.comp_condExp_comm (m := (𝔇).ℱ i.castSucc) he,
    condExp_exp_X_succ_of_sineCoeffs hS hF k i] with ω h1 h2 h3 h5 h6
  rw [Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3, ← h5,
    Function.comp_apply, h6, hLz]
  have hΨ : Ψ' * (Complex.exp (Complex.I * ((k * (Θ.fwd 0).X i.castSucc ω : ℝ) : ℂ))
        * sineStepChar ν σ₀ h₀ (T / N) k)
      = sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i.castSucc : Fin (N + 1)) : ℕ))
        * Complex.exp (Complex.I * ((k * (Θ.fwd 0).X i.castSucc ω : ℝ) : ℂ)) := by
    have hn : N - ((i.castSucc : Fin (N + 1)) : ℕ)
        = N - ((i.succ : Fin (N + 1)) : ℕ) + 1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hΨ', hn, pow_succ]
    ring
  rw [hΨ, sineYbar, hA']
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- The driver of the sine-terminal benchmark along an exact solution is `fᵢ = β₂ Xᵢ`. -/
theorem f_eq_of_sineCoeffs (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    (Θ.bwd 0).f i = fun ω => β₂ * (Θ.fwd 0).X i.castSucc ω := by
  rw [hF.f i 0]
  funext ω
  simp [HVecTuple.evalF, sineCoeffs, HVecTuple.nodeState]

/-- The terminal value of the sine-terminal benchmark along an exact solution is
`g = a X_N + ε sin(k X_N)`. -/
theorem g_eq_of_sineCoeffs (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) :
    (Θ.bwd 0).g = fun ω => a * (Θ.fwd 0).X (Fin.last N) ω
      + ε * Real.sin (k * (Θ.fwd 0).X (Fin.last N) ω) := by
  rw [hF.g 0]
  funext ω
  simp [HVecTuple.evalG, sineCoeffs]

/-- **The value process of the sine-terminal benchmark.** On the grid drivers over the enlarged
filtration, every exact solution following the benchmark, whatever its initial value, has at
every node `Yᵢ = Ȳᵢ = Aᵢ Xᵢ + ε ℑ(Ψᵢ e^{ikXᵢ})` almost surely, with `Aᵢ = a + β₂ (T − tᵢ)`,
`Ψᵢ = φ(k)^{N − i}` and `φ(k) = exp (τ ψ(k))`. -/
theorem Y_ae_eq_sineYbar_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (j : Fin (N + 1)) :
    (Θ.bwd 0).Y j =ᵐ[P] sineYbar ν β₂ a ε k σ₀ h₀ T (Θ.fwd 0).X j := by
  have hN : N ≠ 0 := by
    rintro rfl
    simp at hτ
  induction j using Fin.reverseInduction with
  | last =>
    filter_upwards [(hS.bwd 0).terminal] with ω hω
    rw [hω, g_eq_of_sineCoeffs hF, sineYbar_last hN]
  | cast i ih =>
    filter_upwards [(hS.bwd 0).condExp_Y_succ i, condExp_sineYbar_succ_of_sineCoeffs hS hF i,
      condExp_congr_ae (m := (𝔇).ℱ i.castSucc) ih] with ω e1 e2 e3
    rw [e1, e2, f_eq_of_sineCoeffs hF, levyL2GridDriversEnl_τ] at e3
    linarith

end Dissertation.CoupledFBSDEJ.HVecTuple
