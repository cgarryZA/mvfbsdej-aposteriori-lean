/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.EnlGridDrivers
import APosteriori.OneStep.CellNoise
import APosteriori.TupleCoords

/-!
# The cell noise of the grid drivers

An `L²` increment step `I` from the past σ-algebra with integrands in `ℝᵈ ⊕₂ L²(ν)` restricts to
the deterministic integrands. Coordinate by coordinate this gives, for a finite index set `ι`, the
noise

`N (σ, h) = (I(σ_{i·}, h_i))_i ∈ L²(P; ℝ^ι)`,   `(σ, h) ∈ ℝ^{ι×d} ⊕₂ L²(ν; ℝ^ι)`,

which for a Lévy driver is `σ ΔW + ∫ h dÑ` on the cell. It is centred, `⟪N a, N a'⟫ = τ ⟪a, a'⟫`,
and `G N(σ, h) = N(G σ, G h)` for a matrix `G`. So every cell of the grid drivers carries a
`CellNoise`, for the driver itself and not for a copy of it on another cell.

## Main definitions

* `L2IncrementStep.constIncr` — the increment of a deterministic integrand.
* `vecIncr` — the vector noise.
* `couplingWithLp` — the map `(σ, h) ↦ (G σ, G h)`.
* `L2IncrementStep.cellNoise` — the cell noise of an increment step.
* `levyCellNoise` — the cell noise of the grid drivers of a Lévy driver.

## Main statements

* `coeFn_vecIncr` — the coordinates of the vector noise.
-/

universe u v w

open MeasureTheory ProbabilityTheory WithLp MVFBSDEJ.WellPosedness.System APosteriori.CoupledFBSDEJ
  LevyStochCalc.Driver

namespace APosteriori.OneStep

/-! ### Deterministic integrands -/

section Const

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {τ : ℝ}

/-- The deterministic integrands, as square-integrable `m`-measurable integrands. -/
noncomputable def constMeas {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] @lpMeas Ω H ℝ _ _ _ m mΩ 2 P :=
  (Lp.constL 2 P ℝ).codRestrict _ fun a =>
    mem_lpMeas_iff_aestronglyMeasurable.2
      ⟨fun _ => a, stronglyMeasurable_const, Lp.coeFn_const (p := 2) (μ := P) a⟩

theorem inner_constMeas (a a' : H) :
    inner ℝ (constMeas m P H a) (constMeas m P H a') = inner ℝ a a' := by
  rw [Submodule.coe_inner]
  change inner ℝ (Lp.const 2 P a) (Lp.const 2 P a') = _
  rw [L2.inner_def]
  have e : (fun ω => inner ℝ (Lp.const 2 P a ω) (Lp.const 2 P a' ω))
      =ᵐ[P] fun _ => (inner ℝ a a' : ℝ) := by
    filter_upwards [Lp.coeFn_const (p := 2) (μ := P) a, Lp.coeFn_const (p := 2) (μ := P) a']
      with ω h1 h2
    rw [h1, h2]; rfl
  rw [integral_congr_ae e]; simp

/-- The increment of a deterministic integrand. -/
noncomputable def L2IncrementStep.constIncr (S : L2IncrementStep P H m m' τ) :
    H →L[ℝ] Lp ℝ 2 P := S.I.comp (constMeas m P H)

theorem L2IncrementStep.inner_constIncr (S : L2IncrementStep P H m m' τ) (a a' : H) :
    inner ℝ (S.constIncr a) (S.constIncr a') = τ * inner ℝ a a' := by
  exact (S.inner_I_I _ _).trans (congrArg (τ * ·) (inner_constMeas a a'))

theorem L2IncrementStep.integral_constIncr (S : L2IncrementStep P H m m' τ) (a : H) :
    ∫ ω, S.constIncr a ω ∂P = 0 := by
  have h1 := S.inner_past (constMeas m P H a) (constMeas m P ℝ 1)
  change inner ℝ (Lp.const 2 P (1 : ℝ)) (S.constIncr a) = 0 at h1
  rw [inner_const_left] at h1
  simpa using h1

end Const

/-! ### The vector noise -/

section Vector

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {τ : ℝ}

omit [IsProbabilityMeasure P] in
/-- The inner product of `f e` and `g e'` in `L²`, for real `f, g` and vectors `e, e'`. -/
theorem inner_toSpanSingleton_compLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e e' : F) (f g : Lp ℝ 2 P) :
    inner ℝ ((ContinuousLinearMap.toSpanSingleton ℝ e).compLp f)
        ((ContinuousLinearMap.toSpanSingleton ℝ e').compLp g)
      = inner ℝ e e' * inner ℝ f g := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ e).coeFn_compLp f,
    (ContinuousLinearMap.toSpanSingleton ℝ e').coeFn_compLp g] with ω h1 h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, RCLike.inner_apply]
  ring

variable [DecidableEq ι]

/-- The vector noise `(σ, h) ↦ ∑_i I(σ_{i·}, h_i) e_i` of a scalar noise `I`. -/
noncomputable def vecIncr (ι : Type*) [Fintype ι] [DecidableEq ι]
    (I : WithLp 2 (EuclideanSpace ℝ κ × Lp ℝ 2 ν) →L[ℝ] Lp ℝ 2 P) :
    WithLp 2 (EuclideanSpace ℝ (ι × κ) × Lp (EuclideanSpace ℝ ι) 2 ν)
      →L[ℝ] Lp (EuclideanSpace ℝ ι) 2 P :=
  ∑ i, ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 P).comp
    (I.comp ((PiLp.proj 2 (fun _ : ι => WithLp 2 (EuclideanSpace ℝ κ × Lp ℝ 2 ν)) i).comp
      ((integrandCoordEquiv ν ι κ).toContinuousLinearEquiv : _ →L[ℝ] _)))

omit [IsProbabilityMeasure P] in
theorem vecIncr_apply (I : WithLp 2 (EuclideanSpace ℝ κ × Lp ℝ 2 ν) →L[ℝ] Lp ℝ 2 P)
    (a : WithLp 2 (EuclideanSpace ℝ (ι × κ) × Lp (EuclideanSpace ℝ ι) 2 ν)) :
    vecIncr ι I a = ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single i (1 : ℝ))).compLp (I (integrandCoordEquiv ν ι κ a i)) := by
  rw [vecIncr, _root_.sum_apply]
  rfl

omit [IsProbabilityMeasure P] in
/-- **The coordinates of the vector noise**: `N(a)_i = I(a_i)` almost surely. -/
theorem coeFn_vecIncr (I : WithLp 2 (EuclideanSpace ℝ κ × Lp ℝ 2 ν) →L[ℝ] Lp ℝ 2 P)
    (a : WithLp 2 (EuclideanSpace ℝ (ι × κ) × Lp (EuclideanSpace ℝ ι) 2 ν)) :
    ∀ᵐ ω ∂P, ∀ i, vecIncr ι I a ω i = I (integrandCoordEquiv ν ι κ a i) ω := by
  rw [vecIncr_apply]
  have h1 : ∀ᵐ ω ∂P, ∀ j, (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single j (1 : ℝ))).compLp (I (integrandCoordEquiv ν ι κ a j)) ω
      = I (integrandCoordEquiv ν ι κ a j) ω • EuclideanSpace.single j (1 : ℝ) :=
    ae_all_iff.2 fun j => ContinuousLinearMap.coeFn_compLp _ _
  filter_upwards [h1, Lp.coeFn_fun_finsetSum Finset.univ fun j =>
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).compLp
      (I (integrandCoordEquiv ν ι κ a j))] with ω h1 h2 i
  rw [h2, Finset.sum_congr rfl fun j _ => h1 j]
  simp [Pi.single_apply]

variable {I : WithLp 2 (EuclideanSpace ℝ κ × Lp ℝ 2 ν) →L[ℝ] Lp ℝ 2 P}

omit [IsProbabilityMeasure P] in
theorem inner_vecIncr (hI : ∀ p q, inner ℝ (I p) (I q) = τ * inner ℝ p q)
    (a a' : WithLp 2 (EuclideanSpace ℝ (ι × κ) × Lp (EuclideanSpace ℝ ι) 2 ν)) :
    inner ℝ (vecIncr ι I a) (vecIncr ι I a') = τ * inner ℝ a a' := by
  rw [vecIncr_apply, vecIncr_apply, sum_inner]
  simp only [inner_sum, inner_toSpanSingleton_compLp, hI]
  rw [← (integrandCoordEquiv ν ι κ).inner_map_map a a', PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [EuclideanSpace.inner_single_left, Ne.symm hj]
  · simp

theorem integral_vecIncr (hI : ∀ p, ∫ ω, I p ω ∂P = 0)
    (a : WithLp 2 (EuclideanSpace ℝ (ι × κ) × Lp (EuclideanSpace ℝ ι) 2 ν)) :
    ∫ ω, vecIncr ι I a ω ∂P = 0 := by
  rw [vecIncr_apply, integral_congr_ae (Lp.coeFn_fun_finsetSum Finset.univ _),
    integral_finsetSum _ fun i _ => (Lp.memLp _).integrable one_le_two]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ContinuousLinearMap.integral_compLp, ContinuousLinearMap.integral_comp_comm _
    ((Lp.memLp _).integrable one_le_two), hI, map_zero]

end Vector

/-! ### The coupling matrix -/

section Coupling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ} {τ : ℝ}

/-- The coupling matrix on the noise coefficients, `(σ, h) ↦ (G σ, G h)`. -/
noncomputable def couplingWithLp (ν : Measure E) (d : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
      →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m × Fin d))
      (Lp (EuclideanSpace ℝ (Fin m)) 2 ν)).symm.toContinuousLinearMap.comp
    (((GZ G).prodMap (GU G ν)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n × Fin d))
        (Lp (EuclideanSpace ℝ (Fin n)) 2 ν)).toContinuousLinearMap)

theorem couplingWithLp_apply (G : Matrix (Fin m) (Fin n) ℝ)
    (a : WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν)) :
    couplingWithLp ν d G a = toLp 2 (GZ G a.fst, GU G ν a.snd) := rfl

omit [IsProbabilityMeasure P] in
/-- `G N(σ, h) = N(G σ, G h)`. -/
theorem compLp_vecIncr (I : WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) →L[ℝ] Lp ℝ 2 P)
    (G : Matrix (Fin m) (Fin n) ℝ)
    (a : WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν)) :
    (GX G).compLp (vecIncr (Fin n) I a) = vecIncr (Fin m) I (couplingWithLp ν d G a) := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ ω ∂P, ∀ k, I (integrandCoordEquiv ν (Fin m) (Fin d) (couplingWithLp ν d G a) k) ω
      = ∑ i, G k i * I (integrandCoordEquiv ν (Fin n) (Fin d) a i) ω := by
    refine ae_all_iff.2 fun k => ?_
    have e : integrandCoordEquiv ν (Fin m) (Fin d) (couplingWithLp ν d G a) k
        = ∑ i, G k i • integrandCoordEquiv ν (Fin n) (Fin d) a i :=
      integrandCoordEquiv_G G a.fst a.snd k
    rw [e, map_sum]
    simp only [map_smul]
    have h2 : ∀ᵐ ω ∂P, ∀ i, (G k i • I (integrandCoordEquiv ν (Fin n) (Fin d) a i)) ω
        = G k i * I (integrandCoordEquiv ν (Fin n) (Fin d) a i) ω :=
      ae_all_iff.2 fun i => by
        filter_upwards [Lp.coeFn_smul (G k i) (I (integrandCoordEquiv ν (Fin n) (Fin d) a i))]
          with ω h
        rw [h]; rfl
    filter_upwards [h2, Lp.coeFn_fun_finsetSum Finset.univ fun i =>
      G k i • I (integrandCoordEquiv ν (Fin n) (Fin d) a i)] with ω h3 h4
    rw [h4]
    exact Finset.sum_congr rfl fun i _ => h3 i
  filter_upwards [h1, (GX G).coeFn_compLp (vecIncr (Fin n) I a), coeFn_vecIncr I a,
    coeFn_vecIncr I (couplingWithLp ν d G a)] with ω h1 h2 h3 h4
  refine PiLp.ext fun k => ?_
  rw [h2, h4 k, h1 k, GX_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [h3 i]

/-- **The cell noise of an increment step** with integrands in `ℝᵈ ⊕₂ L²(ν)`: the noise
`(σ, h) ↦ (I(σ_{i·}, h_i))_i` in the forward and in the backward dimension. -/
noncomputable def L2IncrementStep.cellNoise {𝒢 𝒢' : MeasurableSpace Ω}
    (S : L2IncrementStep P (LevyL2Integrand d ν) 𝒢 𝒢' τ) (hτ : 0 < τ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    CellNoise P (GX G)
      (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
      (WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)) τ where
  NX := vecIncr (Fin n) S.constIncr
  NY := vecIncr (Fin m) S.constIncr
  GK := couplingWithLp ν d G
  τ_pos := hτ
  inner_NX := inner_vecIncr S.inner_constIncr
  inner_NY := inner_vecIncr S.inner_constIncr
  integral_NX := integral_vecIncr S.integral_constIncr
  integral_NY := integral_vecIncr S.integral_constIncr
  comp_NX := compLp_vecIncr _ G

end Coupling

/-! ### The grid drivers -/

section Levy

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ}

/-- The cell noise of the grid drivers of a Lévy driver on the cell `(i τ, (i + 1) τ]`. -/
noncomputable def levyCellNoise (N : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (i : Fin N) :
    CellNoise P (GX G)
      (WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
      (WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)) τ :=
  ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).cellNoise hτ G

end Levy

end APosteriori.OneStep
