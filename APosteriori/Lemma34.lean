/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Def33
import APosteriori.OneStep.L2IncrementKW

/-!
# The one-step Kunita–Watanabe projection

Lemma 3.4 of the a-posteriori paper, over the enlarged filtration `ℱ = enlJoint 𝒢₀ D h𝒢₀` of a
Lévy driver along the uniform grid `tᵢ = iτ`, with `Eᵢ[·] = 𝔼[· | ℱ_{tᵢ}]`. Let
`R ∈ L²(Ω, ℱ_{tᵢ₊₁})` with `Eᵢ[R] = 0`. Then

`R = Z · ΔWᵢ + ∫ U ΔÑᵢ + ΔM`

with `Z ∈ L²(Ω, ℱ_{tᵢ}; ℝᵈ)`, `U ∈ L²(Ω, ℱ_{tᵢ}; L²(ν))` and `ΔM ∈ L²(Ω, ℱ_{tᵢ₊₁})` an admissible
increment, and the triple is unique up to null sets. Moreover `Z = τ⁻¹ Eᵢ[R ΔWᵢ]`, and `U` is
characterised weakly: `Eᵢ[R ∫ a ΔÑᵢ] = τ ∫ U a dν` for every square-integrable random mark
profile `a` measurable at `tᵢ`.

The pair `(Z, U)` is the Kunita–Watanabe coefficient `τ⁻¹ Iᵢ† R` of the increment step `Iᵢ` of the
grid drivers and `ΔM` is its remainder: the remainder is centred and orthogonal to every
increment `Iᵢ V`, which is admissibility. Uniqueness is the isometry: the difference of two
decompositions is an increment `Iᵢ δ` equal to a difference of admissible increments, hence
orthogonal to itself, and `‖Iᵢ δ‖² = τ ‖δ‖²`. The two formulas are the conditional isometry
`Eᵢ[Iᵢ V · Iᵢ W] = τ ⟪V, W⟫` at `W = (eⱼ, 0)` and `W = (0, a)`.

## Main definitions

* `IsKWDecomp` — `R = Z · ΔWᵢ + ∫ U ΔÑᵢ + ΔM` with square-integrable adapted `Z`, `U` and an
  admissible `ΔM`.

## Main statements

* `gridStep_pair_ae_eq` — `Iᵢ (Z, U) = Z · ΔWᵢ + ∫ U ΔÑᵢ`.
* `exists_isKWDecomp` — existence of the decomposition.
* `IsKWDecomp.unique` — uniqueness up to null sets.
* `IsKWDecomp.condExp_mul_gridDW`, `IsKWDecomp.Z_ae_eq` — `Z = τ⁻¹ Eᵢ[R ΔWᵢ]`.
* `IsKWDecomp.condExp_mul_gridJump` — `Eᵢ[R ∫ a ΔÑᵢ] = τ ∫ U a dν`.
* `IsKWDecomp.ae_eq_of_condExp_mul_gridJump` — the weak identity determines `U`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.OneStep
  MVFBSDEJ.WellPosedness.Enlarged

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {n : ℕ}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ n

/-! ### Pair integrands -/

omit [SigmaFinite ν] in
/-- The integrand `(z, u)` is the sum of the Brownian integrand `(z, 0)` and the jump integrand
`(0, u)`. -/
theorem pair_eq_add (z : EuclideanSpace ℝ (Fin d)) (u : Lp ℝ 2 ν) :
    (WithLp.toLp 2 (z, u) : LevyL2Integrand d ν)
      = brownianIntegrand d ν z + jumpIntegrand d ν u := by
  rw [brownianIntegrand_apply, jumpIntegrand_apply, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
    zero_add]

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- A pair of square-integrable components is a square-integrable integrand. -/
theorem memLp_pair {Z : Ω → EuclideanSpace ℝ (Fin d)} {U : Ω → Lp ℝ 2 ν} (hZ : MemLp Z 2 P)
    (hU : MemLp U 2 P) :
    MemLp (fun ω => (WithLp.toLp 2 (Z ω, U ω) : LevyL2Integrand d ν)) 2 P := by
  have e : (fun ω => (WithLp.toLp 2 (Z ω, U ω) : LevyL2Integrand d ν))
      = (fun ω => brownianIntegrand d ν (Z ω)) + fun ω => jumpIntegrand d ν (U ω) :=
    funext fun ω => pair_eq_add (Z ω) (U ω)
  rw [e]
  exact ((brownianIntegrand d ν).toContinuousLinearMap.comp_memLp' hZ).add
    ((jumpIntegrand d ν).toContinuousLinearMap.comp_memLp' hU)

omit mΩ [SigmaFinite ν] in
/-- A pair of strongly measurable components is a strongly measurable integrand. -/
theorem stronglyMeasurable_pair {m : MeasurableSpace Ω} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → Lp ℝ 2 ν} (hZ : StronglyMeasurable[m] Z) (hU : StronglyMeasurable[m] U) :
    StronglyMeasurable[m] fun ω => (WithLp.toLp 2 (Z ω, U ω) : LevyL2Integrand d ν) := by
  have e : (fun ω => (WithLp.toLp 2 (Z ω, U ω) : LevyL2Integrand d ν))
      = (fun ω => brownianIntegrand d ν (Z ω)) + fun ω => jumpIntegrand d ν (U ω) :=
    funext fun ω => pair_eq_add (Z ω) (U ω)
  rw [e]
  exact ((brownianIntegrand d ν).continuous.comp_stronglyMeasurable hZ).add
    ((jumpIntegrand d ν).continuous.comp_stronglyMeasurable hU)

/-- **The increment of a pair integrand**: for square-integrable `Z` and `U` measurable at `tᵢ`,
`Iᵢ (Z, U) = ∑ⱼ Zⱼ ΔWᵢʲ + ∫ U ΔÑᵢ` almost surely. -/
theorem gridStep_pair_ae_eq (i : Fin n) {Z : Ω → EuclideanSpace ℝ (Fin d)} {U : Ω → Lp ℝ 2 ν}
    (hZ : MemLp Z 2 P) (hZm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] Z)
    (hU : MemLp U 2 P) (hUm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] U) :
    (((𝔇).step i).I (toLpMeas _ (memLp_pair hZ hU) (stronglyMeasurable_pair hZm hUm))
      : Ω → ℝ) =ᵐ[P] fun ω => ∑ j, Z ω j * gridDW D τ i j ω
        + gridJump D h𝒢₀ hind₀ hτ i hU hUm ω := by
  have hB := (brownianIntegrand d ν).toContinuousLinearMap.comp_memLp' hZ
  have hBm := (brownianIntegrand d ν).continuous.comp_stronglyMeasurable hZm
  have hJ := (jumpIntegrand d ν).toContinuousLinearMap.comp_memLp' hU
  have hJm := (jumpIntegrand d ν).continuous.comp_stronglyMeasurable hUm
  have e : toLpMeas ((𝔇).ℱ i.castSucc) (memLp_pair hZ hU) (stronglyMeasurable_pair hZm hUm)
      = toLpMeas ((𝔇).ℱ i.castSucc) (hB.add hJ) (hBm.add hJm) :=
    toLpMeas_congr _ _ _ _ _ (Filter.Eventually.of_forall fun ω => pair_eq_add (Z ω) (U ω))
  have hWI := coeFn_levyL2StepOver_I_toLpMeas_brownian D (enlJoint 𝒢₀ D h𝒢₀)
    (filtration_le_enlJoint D h𝒢₀)
    (fun hs hst h => indep_enlJoint_comap_levyCellMap D h𝒢₀ hind₀ hs hst h)
    (gridNode_nonneg hτ.le i) (gridNode_lt_succ hτ i) hZ hZm hB hBm
  rw [e, toLpMeas_add ((𝔇).ℱ i.castSucc) hB hBm hJ hJm, map_add]
  filter_upwards [Lp.coeFn_add (((𝔇).step i).I (toLpMeas ((𝔇).ℱ i.castSucc) hB hBm))
      (((𝔇).step i).I (toLpMeas ((𝔇).ℱ i.castSucc) hJ hJm)), hWI] with ω h1 h2
  rw [h1, Pi.add_apply]
  congr 1

/-! ### The decomposition -/

/-- **The decomposition of Lemma 3.4**: `R = Z · ΔWᵢ + ∫ U ΔÑᵢ + ΔM` almost surely, with `Z` and
`U` square-integrable and measurable at `tᵢ`, and `ΔM` square-integrable, measurable at `tᵢ₊₁`
and admissible. -/
structure IsKWDecomp (i : Fin n) (R : Ω → ℝ) (Z : Ω → EuclideanSpace ℝ (Fin d))
    (U : Ω → Lp ℝ 2 ν) (ΔM : Ω → ℝ) : Prop where
  memLp_Z : MemLp Z 2 P
  measurable_Z : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] Z
  memLp_U : MemLp U 2 P
  measurable_U : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] U
  memLp_ΔM : MemLp ΔM 2 P
  measurable_ΔM : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))] ΔM
  admissible : IsAdmissibleIncr D h𝒢₀ hind₀ hτ i ΔM
  ae_eq : R =ᵐ[P] fun ω => ∑ j, Z ω j * gridDW D τ i j ω
    + gridJump D h𝒢₀ hind₀ hτ i memLp_U measurable_U ω + ΔM ω

namespace IsKWDecomp
open MVFBSDEJ APosteriori

variable {D h𝒢₀ hind₀ hτ} {i : Fin n} {R : Ω → ℝ} {Z : Ω → EuclideanSpace ℝ (Fin d)}
  {U : Ω → Lp ℝ 2 ν} {ΔM : Ω → ℝ}

/-- The decomposition as `R = Iᵢ (Z, U) + ΔM`. -/
theorem ae_eq_I (h : IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM) :
    R =ᵐ[P] fun ω => (((𝔇).step i).I (toLpMeas _ (memLp_pair h.memLp_Z h.memLp_U)
      (stronglyMeasurable_pair h.measurable_Z h.measurable_U)) : Ω → ℝ) ω + ΔM ω := by
  filter_upwards [h.ae_eq, gridStep_pair_ae_eq D h𝒢₀ hind₀ hτ i h.memLp_Z h.measurable_Z
    h.memLp_U h.measurable_U] with ω h1 h2
  rw [h1, h2]

/-- The conditional product of `R` with an increment: `Eᵢ[R · Iᵢ W] = τ ⟪(Z, U), W⟫`. -/
theorem condExp_mul_I (h : IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM) (_hR : MemLp R 2 P)
    {W : Ω → LevyL2Integrand d ν} (hW : MemLp W 2 P)
    (hWm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] W) :
    P[fun ω => R ω * (((𝔇).step i).I (toLpMeas _ hW hWm) : Ω → ℝ) ω | (𝔇).ℱ i.castSucc]
      =ᵐ[P] fun ω => τ * inner ℝ (WithLp.toLp 2 (Z ω, U ω) : LevyL2Integrand d ν) (W ω) := by
  set V := toLpMeas ((𝔇).ℱ i.castSucc) (memLp_pair h.memLp_Z h.memLp_U)
    (stronglyMeasurable_pair h.measurable_Z h.measurable_U)
  set IW := ((𝔇).step i).I (toLpMeas _ hW hWm)
  have hl := isLocal_levyL2GridDriversEnl_step D h𝒢₀ hind₀ hτ i
  have h1 : Integrable (fun ω => (((𝔇).step i).I V : Ω → ℝ) ω * (IW : Ω → ℝ) ω) P :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have h2 : Integrable (fun ω => (IW : Ω → ℝ) ω * ΔM ω) P :=
    (Lp.memLp _).integrable_mul h.memLp_ΔM
  have e : (fun ω => R ω * (IW : Ω → ℝ) ω) =ᵐ[P]
      (fun ω => (((𝔇).step i).I V : Ω → ℝ) ω * (IW : Ω → ℝ) ω)
        + fun ω => (IW : Ω → ℝ) ω * ΔM ω := by
    filter_upwards [h.ae_eq_I] with ω hω
    rw [hω, Pi.add_apply]
    ring
  filter_upwards [condExp_congr_ae (m := (𝔇).ℱ i.castSucc) e, condExp_add h1 h2 _,
    hl.condExp_I_mul_I (memLp_pair h.memLp_Z h.memLp_U)
      (stronglyMeasurable_pair h.measurable_Z h.measurable_U) hW hWm,
    h.admissible.condExp_I_mul D h𝒢₀ hind₀ hτ h.memLp_ΔM (toLpMeas _ hW hWm)]
    with ω h3 h4 h5 h6
  rw [h3, h4, Pi.add_apply, h5, h6, Pi.zero_apply, add_zero]
  rfl

/-- **`Eᵢ[R ΔWᵢʲ] = τ Zⱼ`.** -/
theorem condExp_mul_gridDW (h : IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM) (hR : MemLp R 2 P)
    (j : Fin d) :
    P[fun ω => R ω * gridDW D τ i j ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] fun ω => τ * Z ω j := by
  refine (condExp_congr_ae ?_).trans ((h.condExp_mul_I hR (memLp_const (brownianUnit ν j))
    stronglyMeasurable_const).trans ?_)
  · filter_upwards [gridDW_ae_eq_I D h𝒢₀ hind₀ hτ i j] with ω hω
    rw [hω]
  · filter_upwards with ω
    simp [brownianUnit, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right]

/-- **`Z = τ⁻¹ Eᵢ[R ΔWᵢ]`**, coordinatewise. -/
theorem Z_ae_eq (h : IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM) (hR : MemLp R 2 P) (j : Fin d) :
    (fun ω => Z ω j) =ᵐ[P] fun ω =>
      τ⁻¹ * P[fun ω => R ω * gridDW D τ i j ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] ω := by
  filter_upwards [h.condExp_mul_gridDW hR j] with ω hω
  rw [hω, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]

omit [SigmaFinite ν] in
/-- The pairing in `L²(ν)` as the integral of the product. -/
theorem integral_mul_eq_inner (f g : Lp ℝ 2 ν) :
    ∫ e, (f : E → ℝ) e * (g : E → ℝ) e ∂ν = inner ℝ f g := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun e => by
    simp only [RCLike.inner_apply, conj_trivial, mul_comm])

/-- **The weak identity for `U`**: `Eᵢ[R ∫ a ΔÑᵢ] = τ ∫ U a dν` for every square-integrable random
mark profile `a` measurable at `tᵢ`. -/
theorem condExp_mul_gridJump (h : IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM) (hR : MemLp R 2 P)
    {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
    (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a) :
    P[fun ω => R ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
      =ᵐ[P] fun ω => τ * ∫ e, (U ω : E → ℝ) e * (a ω : E → ℝ) e ∂ν := by
  refine (condExp_congr_ae ?_).trans ((h.condExp_mul_I hR
    ((jumpIntegrand d ν).toContinuousLinearMap.comp_memLp' ha)
    ((jumpIntegrand d ν).continuous.comp_stronglyMeasurable ham)).trans ?_)
  · filter_upwards with ω
    rw [gridJump_eq]
  · filter_upwards with ω
    rw [integral_mul_eq_inner]
    simp [WithLp.prod_inner_apply]

/-- **The weak identity determines `U`**: a square-integrable `U'` measurable at `tᵢ` with
`Eᵢ[R ∫ a ΔÑᵢ] = τ ∫ U' a dν` for every square-integrable random mark profile `a` measurable at
`tᵢ` agrees with `U` almost surely. -/
theorem ae_eq_of_condExp_mul_gridJump (h : IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM)
    (hR : MemLp R 2 P) {U' : Ω → Lp ℝ 2 ν} (hU' : MemLp U' 2 P)
    (hU'm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] U')
    (hw : ∀ {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
      (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a),
      P[fun ω => R ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
        =ᵐ[P] fun ω => τ * ∫ e, (U' ω : E → ℝ) e * (a ω : E → ℝ) e ∂ν) :
    U' =ᵐ[P] U := by
  have ha := hU'.sub h.memLp_U
  have ham := hU'm.sub h.measurable_U
  filter_upwards [hw ha ham, h.condExp_mul_gridJump hR ha ham] with ω h1 h2
  have e := h1.symm.trans h2
  simp only [integral_mul_eq_inner] at e
  have e' := mul_left_cancel₀ hτ.ne' e
  have hz : inner ℝ (U' ω - U ω) (U' ω - U ω) = 0 := by
    rw [inner_sub_left, ← Pi.sub_apply U' U ω, e', sub_self]
  rwa [inner_self_eq_zero, sub_eq_zero] at hz

/-- **Uniqueness of the decomposition**: two decompositions of the same `R` agree almost
surely. -/
theorem unique {Z' : Ω → EuclideanSpace ℝ (Fin d)} {U' : Ω → Lp ℝ 2 ν} {ΔM' : Ω → ℝ}
    (h : IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM) (h' : IsKWDecomp D h𝒢₀ hind₀ hτ i R Z' U' ΔM') :
    Z =ᵐ[P] Z' ∧ U =ᵐ[P] U' ∧ ΔM =ᵐ[P] ΔM' := by
  set S := (𝔇).step i
  set V := toLpMeas ((𝔇).ℱ i.castSucc) (memLp_pair h.memLp_Z h.memLp_U)
    (stronglyMeasurable_pair h.measurable_Z h.measurable_U)
  set V' := toLpMeas ((𝔇).ℱ i.castSucc) (memLp_pair h'.memLp_Z h'.memLp_U)
    (stronglyMeasurable_pair h'.measurable_Z h'.measurable_U)
  have ho := ((isAdmissibleIncr_iff D h𝒢₀ hind₀ hτ i h.memLp_ΔM h.measurable_ΔM).mp
    h.admissible).2
  have ho' := ((isAdmissibleIncr_iff D h𝒢₀ hind₀ hτ i h'.memLp_ΔM h'.measurable_ΔM).mp
    h'.admissible).2
  have e : S.I (V - V') = h'.memLp_ΔM.toLp ΔM' - h.memLp_ΔM.toLp ΔM := by
    rw [map_sub]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (S.I V) (S.I V'),
      Lp.coeFn_sub (h'.memLp_ΔM.toLp ΔM') (h.memLp_ΔM.toLp ΔM), h.memLp_ΔM.coeFn_toLp,
      h'.memLp_ΔM.coeFn_toLp, h.ae_eq_I, h'.ae_eq_I] with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
    rw [h5] at h6
    linarith
  have hz : inner ℝ (S.I (V - V')) (S.I (V - V')) = 0 := by
    conv_lhs => rhs; rw [e]
    rw [inner_sub_right, ho, ho', sub_zero]
  rw [S.inner_I_I, mul_eq_zero, inner_self_eq_zero, sub_eq_zero] at hz
  have hVV : V = V' := hz.resolve_left hτ.ne'
  have hpair : (fun ω => (WithLp.toLp 2 (Z ω, U ω) : LevyL2Integrand d ν))
      =ᵐ[P] fun ω => (WithLp.toLp 2 (Z' ω, U' ω) : LevyL2Integrand d ν) :=
    ((memLp_pair h.memLp_Z h.memLp_U).toLp_eq_toLp_iff (memLp_pair h'.memLp_Z h'.memLp_U)).mp
      (congrArg Subtype.val hVV)
  rw [hVV, sub_self, map_zero, eq_comm, sub_eq_zero] at e
  refine ⟨?_, ?_, (h.memLp_ΔM.toLp_eq_toLp_iff h'.memLp_ΔM).mp e.symm⟩
  · filter_upwards [hpair] with ω hω
    exact congrArg WithLp.fst hω
  · filter_upwards [hpair] with ω hω
    exact congrArg WithLp.snd hω

end IsKWDecomp

/-! ### Existence -/

include hτ in
/-- **Existence of the decomposition**: every `R ∈ L²(Ω, ℱ_{tᵢ₊₁})` with `Eᵢ[R] = 0` decomposes as
`R = Z · ΔWᵢ + ∫ U ΔÑᵢ + ΔM`, with `(Z, U)` the Kunita–Watanabe coefficient `τ⁻¹ Iᵢ† R` and
`ΔM` its remainder. -/
theorem exists_isKWDecomp (i : Fin n) {R : Ω → ℝ} (hR : MemLp R 2 P)
    (hRm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))] R)
    (hR0 : P[R | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] 0) :
    ∃ (Z : Ω → EuclideanSpace ℝ (Fin d)) (U : Ω → Lp ℝ 2 ν) (ΔM : Ω → ℝ),
      IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM := by
  set S := (𝔇).step i
  have hm : (𝔇).ℱ i.castSucc ≤ mΩ := (𝔇).le_ambient i.castSucc
  set K := S.kwCoeffFun hm (hR.toLp R)
  have hK : MemLp K 2 P := S.memLp_kwCoeffFun hm _
  have hKm : StronglyMeasurable[(𝔇).ℱ i.castSucc] K := S.stronglyMeasurable_kwCoeffFun hm _
  set pf := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)
  set ps := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)
  have hZ := pf.comp_memLp' hK
  have hZm := pf.continuous.comp_stronglyMeasurable hKm
  have hU := ps.comp_memLp' hK
  have hUm := ps.continuous.comp_stronglyMeasurable hKm
  refine ⟨fun ω => (K ω).fst, fun ω => (K ω).snd, S.kwRemFun hm hR,
    { memLp_Z := hZ
      measurable_Z := hZm
      memLp_U := hU
      measurable_U := hUm
      memLp_ΔM := S.memLp_kwRemFun hm hR
      measurable_ΔM := S.stronglyMeasurable_kwRemFun hm hR ((𝔇).mono (Fin.castSucc_le_succ i))
        hRm
      admissible := (isAdmissibleIncr_iff D h𝒢₀ hind₀ hτ i (S.memLp_kwRemFun hm hR)
        (S.stronglyMeasurable_kwRemFun hm hR ((𝔇).mono (Fin.castSucc_le_succ i)) hRm)).mpr
        ⟨S.condExp_kwRemFun hm hR, fun V => by
          rw [S.toLp_kwRemFun hm hR]
          exact S.inner_I_kwRem hm V _⟩
      ae_eq := ?_ }⟩
  have hKV : toLpMeas _ (memLp_pair hZ hU) (stronglyMeasurable_pair hZm hUm)
      = S.kwCoeff hm (hR.toLp R) := by
    rw [← S.toLpMeas_kwCoeffFun hm (hR.toLp R)]
    rfl
  have hdec := gridStep_pair_ae_eq D h𝒢₀ hind₀ hτ i hZ hZm hU hUm
  rw [hKV] at hdec
  filter_upwards [hdec, hR0, S.coeFn_I_ae_eq_incrFun (S.kwCoeff hm (hR.toLp R))]
    with ω h1 h2 h3
  have h4 : P[R | (𝔇).ℱ i.castSucc] ω = 0 := h2
  have h5 : R ω = S.incrFun (S.kwCoeff hm (hR.toLp R)) ω + S.kwRemFun hm hR ω := by
    rw [show S.kwRemFun hm hR ω = R ω - P[R | (𝔇).ℱ i.castSucc] ω
      - S.incrFun (S.kwCoeff hm (hR.toLp R)) ω from rfl, h4]
    ring
  rw [h5, ← h3]
  exact congrArg (· + S.kwRemFun hm hR ω) h1

end APosteriori
