/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSNLValue
import APosteriori.BenchmarkSineValue
import APosteriori.HVecCondLaw

/-!
# The Markov form of the exact solution of the state-nonlinear benchmark

For the state-nonlinear benchmark of §6.2.5, on the grid drivers over the enlarged filtration with
nodes `tᵢ = iτ`, `τ = T / N`, the forward integrand is the constant `s₀ = (σ₀, h₀)`, so every exact
solution has

`Xᵢ₊₁ = Sᵢ + ξᵢ`,   `Sᵢ = Xᵢ − τ tanh Yᵢ`,

with `ξᵢ = σ₀ ΔWᵢ + h₀ Ñᵢ(E)` the cell map of `s₀` over `(tᵢ, tᵢ₊₁]`. The cell map is independent
of the node σ-algebra `ℱᵢ`, and its character `exp (τ (−l² σ₀² / 2 + λ(e^{ilh₀} − 1 − ilh₀)))`,
`λ = ν(E)`, is that of `σ₀ √τ ξ + h₀ (K − λτ)` for independent `ξ ∼ N(0, 1)`, `K ∼ Poisson(λτ)`:
the law of `ξᵢ` is the law `κ` of the one-step increment. Conditioning on `ℱᵢ` freezes the
`ℱᵢ`-measurable `Sᵢ`, so `E[u(Sᵢ + ξᵢ) | ℱᵢ] = H[u](Sᵢ)` for a continuous `u` of linear growth.

The backward relation gives `E[Yᵢ₊₁ | ℱᵢ] = Yᵢ − τ f(Xᵢ)`, so backward induction from
`Y_N = g(X_N)` gives `Yᵢ − τ f(Xᵢ) = H[vᵢ₊₁](Xᵢ − τ tanh Yᵢ)`: `Yᵢ` is the zero of the residual of
`H[vᵢ₊₁]` at `Xᵢ`, which is `vᵢ(Xᵢ)`.

## Main definitions

* `snlFwdIntegrand` — the forward integrand `s₀ = (σ₀, h₀)` of the benchmark.

## Main statements

* `condExp_comp_add_ae_eq_shiftAvg` — conditioning freezes an `m`-measurable shift of an
  independent increment.
* `map_levyCellMap_snlFwdIntegrand` — the law of the cell map is the law of the increment.
* `HVecTuple.X_succ_ae_eq_of_snlCoeffs` — the forward relation of an exact solution.
* `HVecTuple.Y_ae_eq_of_snlCoeffs` — `Yᵢ = vᵢ(Xᵢ)` for every exact solution.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver
  APosteriori.OneStep MVFBSDEJ.WellPosedness.Enlarged
open scoped NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ

/-! ### Freezing an independent increment -/

section Freeze

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Conditioning freezes a measurable shift of an independent increment**: for `m ≤ 𝓕`, an
`m`-measurable `S`, a measurable `ξ` independent of `m`, and a continuous `u` with
`u(S + ξ)` integrable, `E[u(S + ξ) | m] = ∫ u(S + x) Law(ξ)(dx)` almost surely. -/
theorem condExp_comp_add_ae_eq_shiftAvg (hm : m ≤ mΩ) {S ξ : Ω → ℝ}
    (hS : Measurable[m] S) (hξ : Measurable ξ)
    (hind : Indep m (MeasurableSpace.comap ξ inferInstance) P) {u : ℝ → ℝ} (hu : Continuous u)
    (hfi : Integrable (fun ω => u (S ω + ξ ω)) P)
    (hgi : Integrable (fun ω => shiftAvg (P.map ξ) u (S ω)) P) :
    P[fun ω => u (S ω + ξ ω) | m] =ᵐ[P] fun ω => shiftAvg (P.map ξ) u (S ω) := by
  set G : ℝ → ℝ := shiftAvg (P.map ξ) u with hGdef
  have hU : StronglyMeasurable fun p : ℝ × ℝ => u (p.1 + p.2) :=
    (hu.comp continuous_add).stronglyMeasurable
  have hG : StronglyMeasurable G := hU.integral_prod_right' (ν := P.map ξ)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfi (fun s _ _ => hgi.integrableOn) ?_
    (hG.comp_measurable hS).aestronglyMeasurable).symm
  intro A hA _
  set W : Ω → ℝ × ℝ := fun ω => (S ω, A.indicator 1 ω) with hWdef
  have hWm : Measurable[m] W :=
    hS.prodMk ((measurable_const.indicator hA))
  have hW : Measurable W := hWm.mono hm le_rfl
  have hindW : IndepFun W ξ P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind (measurable_iff_comap_le.1 hWm)
  have hmap : P.map (fun ω => (W ω, ξ ω)) = (P.map W).prod (P.map ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hξ.aemeasurable).1 hindW
  have hJ : Measurable fun ω => (W ω, ξ ω) := hW.prodMk hξ
  set ψ : (ℝ × ℝ) × ℝ → ℝ := fun q => q.1.2 * u (q.1.1 + q.2) with hψ
  have hψm : StronglyMeasurable ψ :=
    (continuous_fst.snd.mul (hu.comp (continuous_fst.fst.add continuous_snd))).stronglyMeasurable
  have hind1 : ∀ ω, A.indicator (1 : Ω → ℝ) ω * u (S ω + ξ ω) = A.indicator
      (fun ω => u (S ω + ξ ω)) ω := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hind2 : ∀ ω, A.indicator (1 : Ω → ℝ) ω * G (S ω) = A.indicator (fun ω => G (S ω)) ω :=
    fun ω => by by_cases h : ω ∈ A <;> simp [h]
  have hψi : Integrable (fun ω => ψ (W ω, ξ ω)) P := by
    refine (hfi.indicator (hm A hA)).congr (ae_of_all _ fun ω => ?_)
    simp only [hψ, hWdef]
    exact (hind1 ω).symm
  have hψint : Integrable ψ ((P.map W).prod (P.map ξ)) := by
    rw [← hmap]
    exact (integrable_map_measure hψm.aestronglyMeasurable hJ.aemeasurable).2 hψi
  calc ∫ ω in A, G (S ω) ∂P = ∫ ω, A.indicator (1 : Ω → ℝ) ω * G (S ω) ∂P := by
        rw [← integral_indicator (hm A hA)]
        exact integral_congr_ae (ae_of_all _ fun ω => (hind2 ω).symm)
    _ = ∫ w, w.2 * G w.1 ∂(P.map W) :=
        (integral_map (f := fun w : ℝ × ℝ => w.2 * G w.1) hW.aemeasurable
          (measurable_snd.stronglyMeasurable.mul
            (hG.comp_measurable measurable_fst)).aestronglyMeasurable).symm
    _ = ∫ w, ∫ x, ψ (w, x) ∂(P.map ξ) ∂(P.map W) := by
        congr 1
        funext w
        simp only [hψ, hGdef, shiftAvg]
        rw [integral_const_mul]
    _ = ∫ q, ψ q ∂((P.map W).prod (P.map ξ)) := (integral_prod _ hψint).symm
    _ = ∫ ω, ψ (W ω, ξ ω) ∂P := by
        rw [← hmap, integral_map hJ.aemeasurable (by rw [hmap]; exact hψm.aestronglyMeasurable)]
    _ = ∫ ω in A, u (S ω + ξ ω) ∂P := by
        rw [← integral_indicator (hm A hA)]
        exact integral_congr_ae (ae_of_all _ fun ω => hind1 ω)

end Freeze

/-! ### The forward integrand and the law of its cell map -/

section Integrand

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] (σ₀ h₀ : ℝ)

/-- The forward integrand `s₀ = (σ₀, h₀) ∈ ℝ ⊕₂ L²(ν)` of the state-nonlinear benchmark. -/
noncomputable def snlFwdIntegrand : LevyL2Integrand 1 ν :=
  integrandCoordEquiv ν (Fin 1) (Fin 1)
    (WithLp.toLp 2 (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) σ₀,
      Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) h₀))) 0

@[simp]
theorem snlFwdIntegrand_fst : (snlFwdIntegrand ν σ₀ h₀).fst 0 = σ₀ := by
  simp [snlFwdIntegrand, integrandCoordEquiv_apply, rowsEquiv_apply]

/-- The jump coordinate of the forward integrand is the constant `h₀`. -/
theorem snlFwdIntegrand_snd : ((snlFwdIntegrand ν σ₀ h₀).snd : E → ℝ) =ᵐ[ν] fun _ => h₀ := by
  rw [show (snlFwdIntegrand ν σ₀ h₀).snd
    = lpCoord ν 0 (Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) h₀)) from rfl]
  filter_upwards [coeFn_lpCoord (0 : Fin 1) (Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) h₀)),
    Lp.coeFn_const (p := 2) (μ := ν) (EuclideanSpace.single (0 : Fin 1) h₀)] with e h1 h2
  rw [h1, h2]
  simp

end Integrand

section Law

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [IsFiniteMeasure ν] (D : LevyDriver.{u, v, w} P 1 ν)
  (σ₀ h₀ : ℝ)

/-- The character of the one-step increment `σ₀ √τ ξ + h₀ (K − λτ)`:
`exp (τ (−l² σ₀² / 2) + λτ (e^{ilh₀} − 1) − ilh₀ λτ)`. -/
theorem charFun_snlKernel {τ lam : ℝ} (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (l : ℝ) :
    charFun (snlKernel σ₀ h₀ τ lam) l
      = Complex.exp ((τ : ℂ) * (((-(l ^ 2 * σ₀ ^ 2 / 2) : ℝ) : ℂ)
        + (lam : ℂ) * Poisson.levyCharIntegrand l h₀)) := by
  have hmeas : Continuous fun x : ℝ => Complex.exp (l * x * Complex.I) := by fun_prop
  rw [charFun_apply_real, snlKernel, integral_map (measurable_snlIncr σ₀ h₀ τ lam).aemeasurable
    hmeas.aestronglyMeasurable]
  set F : ℝ → ℂ := fun z => Complex.exp (((l * (σ₀ * Real.sqrt τ) : ℝ) : ℂ) * z * Complex.I)
  set G : ℝ → ℂ := fun k => Complex.exp (((l * h₀ : ℝ) : ℂ) * k * Complex.I)
    * Complex.exp (-(((l * h₀ * (lam * τ)) : ℝ) : ℂ) * Complex.I)
  have hpt : ∀ p : ℝ × ℝ, Complex.exp (l * (snlIncr σ₀ h₀ τ lam p : ℝ) * Complex.I)
      = F p.1 * G p.2 := fun p => by
    simp only [F, G, ← Complex.exp_add, snlIncr]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  rw [snlNoise, integral_prod_mul F G]
  simp only [G]
  rw [integral_mul_const]
  have hF : ∫ z, F z ∂gaussianReal 0 1 = Complex.exp (-(((l * (σ₀ * Real.sqrt τ)) ^ 2 / 2 : ℝ)
      : ℂ)) := by
    have := charFun_gaussianReal (μ := 0) (v := 1) (l * (σ₀ * Real.sqrt τ))
    rw [charFun_apply_real] at this
    simp only [F]
    rw [this]
    congr 1
    push_cast
    ring
  have hG : ∫ k, Complex.exp (((l * h₀ : ℝ) : ℂ) * k * Complex.I)
      ∂((poissonMeasure (Real.toNNReal (lam * τ))).map (Nat.cast : ℕ → ℝ))
      = Complex.exp (((lam * τ : ℝ) : ℂ) * (Complex.exp (((l * h₀ : ℝ) : ℂ) * Complex.I) - 1)) := by
    have := charFun_map_cast_poissonMeasure (Real.toNNReal (lam * τ)) (l * h₀)
    rw [charFun_apply_real, Real.coe_toNNReal _ (mul_nonneg hlam hτ)] at this
    exact this
  rw [hF, hG, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hs : ((Real.sqrt τ : ℝ) : ℂ) ^ 2 = (τ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hτ]
  have he : Complex.exp (Complex.I * ((l * h₀ : ℝ) : ℂ))
      = Complex.exp (((l * h₀ : ℝ) : ℂ) * Complex.I) := by rw [mul_comm]
  simp only [Poisson.levyCharIntegrand]
  rw [he]
  push_cast
  linear_combination (-(l : ℂ) ^ 2 * (σ₀ : ℂ) ^ 2 / 2) * hs

/-- **The law of the cell map of the forward integrand is the law of the one-step increment**:
over `(iτ, (i + 1)τ]`, `Law(σ₀ ΔWᵢ + h₀ Ñᵢ(E)) = Law(σ₀ √τ ξ + h₀ (K − ν(E)τ))`. -/
theorem map_levyCellMap_snlFwdIntegrand {τ : ℝ} (hτ : 0 < τ) (i : ℕ) :
    P.map (levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) (snlFwdIntegrand ν σ₀ h₀))
      = snlKernel σ₀ h₀ τ (ν.real Set.univ) := by
  have hm : Measurable (levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
      (snlFwdIntegrand ν σ₀ h₀)) :=
    (measurable_levyCellMap_levyCellProfileSigma D _ _ _).mono
      ((levyCellProfileSigma_le_filtration D (gridNode_nonneg hτ.le i)
        (gridNode_lt_succ hτ i).le).trans (D.filtration.le _)) le_rfl
  haveI : IsProbabilityMeasure (P.map (levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
      (snlFwdIntegrand ν σ₀ h₀))) := Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun l => ?_)
  rw [charFun_snlKernel σ₀ h₀ hτ.le measureReal_nonneg, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (l * x * Complex.I)).aestronglyMeasurable]
  have h := integral_exp_levyCellMap D (snlFwdIntegrand ν σ₀ h₀) (gridNode_nonneg hτ.le i)
    (gridNode_lt_succ hτ i).le l
  rw [gridNode_succ_sub] at h
  have hint : ∫ e, Poisson.levyCharIntegrand l ((snlFwdIntegrand ν σ₀ h₀).snd e) ∂ν
      = (ν.real Set.univ : ℂ) * Poisson.levyCharIntegrand l h₀ := by
    rw [integral_congr_ae (snlFwdIntegrand_snd ν σ₀ h₀ |>.mono fun e he => by rw [he]),
      integral_const, Complex.real_smul]
  calc ∫ ω, Complex.exp (l * (levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
        (snlFwdIntegrand ν σ₀ h₀) ω : ℝ) * Complex.I) ∂P
      = ∫ ω, Complex.exp (Complex.I * ((l * levyCellMap D (gridNode τ i) (gridNode τ (i + 1))
        (snlFwdIntegrand ν σ₀ h₀) ω : ℝ) : ℂ)) ∂P := by
        congr 1
        funext ω
        congr 1
        push_cast
        ring
    _ = _ := by
        rw [h, sineLevyExponent, hint, snlFwdIntegrand_fst]

end Law

end APosteriori

/-! ### The exact solution -/

namespace APosteriori.CoupledFBSDEJ.HVecTuple
open MVFBSDEJ APosteriori

open APosteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {T : ℝ} {N : ℕ} {σ₀ h₀ : ℝ}
  {D : LevyDriver.{u, v, w} P 1 ν} {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {hτ : 0 < T / N} {Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N

/-- The drift of the state-nonlinear benchmark along an exact solution is `bᵢ = −tanh Yᵢ`. -/
theorem b_eq_of_snlCoeffs (hF : Θ.Follows (snlCoeffs ν σ₀ h₀) T) (i : Fin N) :
    (Θ.fwd 0).b i = fun ω => -Real.tanh ((Θ.bwd 0).Y i.castSucc ω) := by
  rw [hF.b i 0]
  funext ω
  simp [HVecTuple.evalB, snlCoeffs, HVecTuple.nodeState]

/-- The driver along an exact solution is `fᵢ = Xᵢ + ½ tanh Xᵢ`. -/
theorem f_eq_of_snlCoeffs (hF : Θ.Follows (snlCoeffs ν σ₀ h₀) T) (i : Fin N) :
    (Θ.bwd 0).f i = fun ω => snlF ((Θ.fwd 0).X i.castSucc ω) := by
  rw [hF.f i 0]
  funext ω
  simp [HVecTuple.evalF, snlCoeffs, HVecTuple.nodeState]

/-- The terminal value along an exact solution is `g = X_N + ½ tanh X_N`. -/
theorem g_eq_of_snlCoeffs (hF : Θ.Follows (snlCoeffs ν σ₀ h₀) T) :
    (Θ.bwd 0).g = fun ω => snlF ((Θ.fwd 0).X (Fin.last N) ω) := by
  rw [hF.g 0]
  funext ω
  simp [HVecTuple.evalG, snlCoeffs]

/-- **The forward relation of an exact solution of the state-nonlinear benchmark**:
`Xᵢ₊₁ = Xᵢ − τ tanh Yᵢ + ξᵢ` almost surely, with `ξᵢ` the cell map of `s₀ = (σ₀, h₀)` over
`(tᵢ, tᵢ₊₁]`. -/
theorem X_succ_ae_eq_of_snlCoeffs (hS : Θ.IsScheme) (hF : Θ.Follows (snlCoeffs ν σ₀ h₀) T)
    (i : Fin N) :
    (Θ.fwd 0).X i.succ =ᵐ[P] fun ω => (Θ.fwd 0).X i.castSucc ω
      - T / N * Real.tanh ((Θ.bwd 0).Y i.castSucc ω)
      + levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
        (snlFwdIntegrand ν σ₀ h₀) ω := by
  set s₀ := snlFwdIntegrand ν σ₀ h₀ with hs₀
  have h𝒟 := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient
  have hb := b_eq_of_snlCoeffs hF i
  have hs : (Θ.fwd 0).s i = fun _ => s₀ := by rw [hF.s i 0]; rfl
  have hμ : P Set.univ ≠ ⊤ := measure_ne_top P _
  have hsv : (Θ.fwd 0).sv i = ⟨indicatorConstLp 2 (h𝒟 i.castSucc _ MeasurableSet.univ) hμ s₀,
      mem_lpMeas_indicatorConstLp (h𝒟 i.castSucc) MeasurableSet.univ hμ⟩ := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [((Θ.fwd 0).memLp_s i).coeFn_toLp,
      indicatorConstLp_coeFn (p := 2) (hs := h𝒟 i.castSucc _ MeasurableSet.univ) (hμs := hμ)
        (c := s₀)] with ω h1 h2
    change (((Θ.fwd 0).memLp_s i).toLp _ : Ω → _) ω = _
    rw [h1, h2, Set.indicator_univ, hs]
  have hI := (levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).I_indicator i Set.univ MeasurableSet.univ
    hμ s₀
  rw [← hsv] at hI
  filter_upwards [hS.fwd 0 i,
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).coeFn_I_ae_eq_incrFun ((Θ.fwd 0).sv i),
    hI] with ω h1 h2 h3
  rw [h1, hb, ← h2, h3, Set.indicator_univ]
  simp only [levyL2CellSigmaEnl_j, levyL2GridDriversEnl_τ]
  ring

/-- **The Markov form of every exact solution of the state-nonlinear benchmark.** On the grid
drivers over the enlarged filtration, for the value recursion `v_N = g`,
`vᵢ(x) = H[vᵢ₊₁](x − τ tanh vᵢ(x)) + τ f(x)` with `λ = ν(E)`, every exact solution following the
benchmark has `Y_j = v_j(X_j)` almost surely at every node, whatever its initial value. -/
theorem Y_ae_eq_of_snlCoeffs (hS : Θ.IsScheme) (hF : Θ.Follows (snlCoeffs ν σ₀ h₀) T)
    {vv : Fin (N + 1) → ℝ → ℝ} (hlast : vv (Fin.last N) = snlF)
    (hrec : ∀ (i : Fin N) (x : ℝ), vv i.castSucc x
      = snlH σ₀ h₀ (T / N) (ν.real Set.univ) (vv i.succ)
          (x - T / N * Real.tanh (vv i.castSucc x)) + T / N * snlF x)
    (j : Fin (N + 1)) :
    (Θ.bwd 0).Y j =ᵐ[P] fun ω => vv j ((Θ.fwd 0).X j ω) := by
  obtain rfl := eq_snlVal hτ hlast hrec
  induction j using Fin.reverseInduction with
  | last =>
    filter_upwards [(hS.bwd 0).terminal] with ω hω
    rw [hω, g_eq_of_snlCoeffs hF, snlVal_last]
  | cast i ih =>
    set τ := T / N with hτdef
    set lam := ν.real Set.univ
    set u := snlVal σ₀ h₀ τ lam N i.succ with hudef
    obtain ⟨hc, -, C, hg⟩ := snlVal_good (σ₀ := σ₀) (h₀ := h₀) (lam := lam) hτ N i.succ
    obtain ⟨hHc, hHm, -⟩ := snlH_props (σ₀ := σ₀) (h₀ := h₀) (τ := τ) (lam := lam)
      (snlVal_good hτ N i.succ)
    have hC : 0 ≤ C := nonneg_of_abs_le hg
    set ξ := levyCellMap D (gridNode τ i) (gridNode τ (i + 1)) (snlFwdIntegrand ν σ₀ h₀)
    set S : Ω → ℝ := fun ω => (Θ.fwd 0).X i.castSucc ω
      - τ * Real.tanh ((Θ.bwd 0).Y i.castSucc ω)
    have hm := (𝔇).le_ambient i.castSucc
    have h𝒞 := (levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).le_ambient i
    have hξ𝒢 : Measurable[(levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i] ξ :=
      ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).stronglyMeasurable_j i
        (snlFwdIntegrand ν σ₀ h₀)).measurable
    have hξm : Measurable ξ := hξ𝒢.mono h𝒞 le_rfl
    have hind : Indep ((𝔇).ℱ i.castSucc) (MeasurableSpace.comap ξ inferInstance) P :=
      indep_of_indep_of_le_right ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).indep i).symm
        (measurable_iff_comap_le.1 hξ𝒢)
    have hXa := ((Θ.fwd 0).adapted_X i.castSucc).measurable
    have hYa := ((Θ.bwd 0).adapted_Y i.castSucc).measurable
    have hSm : Measurable[(𝔇).ℱ i.castSucc] S :=
      hXa.sub (measurable_const.mul (continuous_tanh.measurable.comp hYa))
    have hX1 : Integrable ((Θ.fwd 0).X i.castSucc) P :=
      ((Θ.fwd 0).memLp_X _).integrable one_le_two
    have hT1 : Integrable (fun ω => τ * Real.tanh ((Θ.bwd 0).Y i.castSucc ω)) P :=
      Integrable.mono' (integrable_const |τ|)
        ((measurable_const.mul (continuous_tanh.measurable.comp
          (hYa.mono hm le_rfl))).aestronglyMeasurable)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          have := (abs_tanh_lt_one ((Θ.bwd 0).Y i.castSucc ω)).le
          nlinarith [abs_nonneg τ])
    have hS1 : Integrable S P := hX1.sub hT1
    have hξ1 : Integrable ξ P :=
      (memLp_levyCellMap D (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i)
        (snlFwdIntegrand ν σ₀ h₀)).integrable one_le_two
    have hlaw : P.map ξ = snlKernel σ₀ h₀ τ lam := map_levyCellMap_snlFwdIntegrand D σ₀ h₀ hτ i
    have hfi : Integrable (fun ω => u (S ω + ξ ω)) P := by
      refine Integrable.mono' (((integrable_const C).add ((hS1.abs.add hξ1.abs).const_mul C)))
        (hc.comp_aestronglyMeasurable
          ((hSm.mono hm le_rfl).add hξm).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      have h1 := hg (S ω + ξ ω)
      have h2 := abs_add_le (S ω) (ξ ω)
      simp only [Pi.add_apply]
      nlinarith
    have hgi : Integrable (fun ω => shiftAvg (P.map ξ) u (S ω)) P := by
      rw [hlaw]
      have hb := abs_shiftAvg_le (integrable_snlKernel_id σ₀ h₀ τ lam) hc hg
      set K := C * (1 + ∫ x, |x| ∂snlKernel σ₀ h₀ τ lam)
      refine Integrable.mono' ((integrable_const K).add (hS1.abs.const_mul K))
        ((continuous_shiftAvg (integrable_snlKernel_id σ₀ h₀ τ lam) hc hg).comp_aestronglyMeasurable
          (hSm.mono hm le_rfl).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      refine (hb (S ω)).trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      ring
    have hfreeze := condExp_comp_add_ae_eq_shiftAvg hm hSm hξm hind hc hfi hgi
    rw [hlaw, ← snlH_eq_shiftAvg σ₀ h₀ τ lam hc] at hfreeze
    have hY1 : (Θ.bwd 0).Y i.succ =ᵐ[P] fun ω => u (S ω + ξ ω) := by
      filter_upwards [ih, X_succ_ae_eq_of_snlCoeffs hS hF i] with ω h1 h2
      rw [h1, h2]
    filter_upwards [(hS.bwd 0).condExp_Y_succ i, condExp_congr_ae (m := (𝔇).ℱ i.castSucc) hY1,
      hfreeze] with ω e1 e2 e3
    rw [e1, f_eq_of_snlCoeffs hF, levyL2GridDriversEnl_τ] at e2
    rw [e3] at e2
    rw [snlVal_castSucc]
    refine eq_snlSolve_of_snlRes_eq_zero hτ.le hHc hHm ?_
    unfold snlRes
    simp only [S] at e2
    linarith

end APosteriori.CoupledFBSDEJ.HVecTuple
