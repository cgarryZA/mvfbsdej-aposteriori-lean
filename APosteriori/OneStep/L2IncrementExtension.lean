/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.L2IncrementSimple

/-!
# The increment step of an isonormal family

The increment map of an isonormal family `j` from `m` to `m'` with step size `τ` is defined on
the `m`-measurable `L²` simple integrands by `∑ₖ 1_{Bₖ} hₖ ↦ ∑ₖ 1_{Bₖ} · j hₖ`, where it is
`√τ`-Lipschitz. The simple functions of the trimmed measure `μ.trim hm`, carried into `lpMeas` by
`lpMeasToLpTrimLie`, are dense and isometrically embedded, so the map extends to a continuous
linear map on all square-integrable `m`-measurable integrands. Its three defining
properties are closed conditions, so they pass from the simple integrands to the extension, and
the result is an `L2IncrementStep`.

For `B ∈ m` the extension commutes with multiplication by `1_B`, and on `1_B · h` it is
`1_B · j h`. More generally, on the integrand `A • h` of a square-integrable `m`-measurable real
`A` and a fixed `h ∈ H` it is `A · j h`: since `j h` is independent of `m`,
`‖A · j h‖ = ‖A‖ ‖j h‖`, so `A ↦ A · j h` is a continuous linear map on `L²(m)`, and it agrees
with `A ↦ I (A • h)` on the dense simple functions.

## Main definitions

* `simpleToLpMeas` — the dense isometric embedding of the `L²` simple functions of `μ.trim hm`
  into `lpMeas`.
* `indicatorL2` — multiplication by the indicator of a measurable set, on `L²`.
* `indicatorLpMeas` — the same on the square-integrable `m`-measurable functions, for `B ∈ m`.
* `IsonormalFamily.extOp` — the increment map on all square-integrable `m`-measurable integrands.
* `L2IncrementStep.ofIsonormal` — the increment step of an isonormal family.
* `lpMeasSmulConst` — the integrand `A • h` of a real `A ∈ L²(m)` and a fixed `h ∈ H`.
* `IsonormalFamily.mulOp` — multiplication `A ↦ A · j h` of `L²(m)` by `j h`, into `L²`.

## Main statements

* `IsonormalFamily.norm_extOp_sq`, `IsonormalFamily.inner_extOp_eq_zero`,
  `IsonormalFamily.extOp_mem_lpMeas` — the three properties of the extension.
* `L2IncrementStep.ofIsonormal_I_indicatorConstLp` — the step sends `1_B · h` to `1_B · j h`.
* `L2IncrementStep.ofIsonormal_I_indicatorLpMeas` — the step commutes with multiplication by
  `1_B` for `B ∈ m`.
* `IsonormalFamily.norm_toLp_mul` — `‖A · j h‖ = ‖A‖ ‖j h‖` for `A ∈ L²(m)`.
* `L2IncrementStep.ofIsonormal_I_lpMeasSmulConst` — the step sends `A • h` to `A · j h`.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory ProbabilityTheory

attribute [local instance] Lp.simpleFunc.module Lp.simpleFunc.normedSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### The simple functions of the trimmed measure as `m`-measurable functions -/

section Embedding

variable {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : MeasurableSpace Ω} (hm : m ≤ mΩ)

/-- The `L²` simple functions of the trimmed measure `μ.trim hm`, as square-integrable
`m`-measurable functions. -/
noncomputable def simpleToLpMeas :
    @Lp.simpleFunc Ω E m _ 2 (μ.trim hm) →L[ℝ] @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ :=
  (lpMeasToLpTrimLie E ℝ 2 μ hm).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (@Lp.simpleFunc.coeToLp Ω E ℝ m _ 2 (μ.trim hm) _ _ _ _)

theorem simpleToLpMeas_apply (f : @Lp.simpleFunc Ω E m _ 2 (μ.trim hm)) :
    simpleToLpMeas hm f = (lpMeasToLpTrimLie E ℝ 2 μ hm).symm (f : Lp E 2 (μ.trim hm)) := rfl

theorem isometry_simpleToLpMeas : Isometry (simpleToLpMeas (μ := μ) (E := E) hm) :=
  (lpMeasToLpTrimLie E ℝ 2 μ hm).symm.isometry.comp isometry_subtype_coe

theorem norm_simpleToLpMeas (f : @Lp.simpleFunc Ω E m _ 2 (μ.trim hm)) :
    ‖simpleToLpMeas hm f‖ = ‖f‖ := by
  rw [simpleToLpMeas_apply, LinearIsometryEquiv.norm_map]
  rfl

theorem isUniformInducing_simpleToLpMeas :
    IsUniformInducing (simpleToLpMeas (μ := μ) (E := E) hm) :=
  (isometry_simpleToLpMeas hm).isUniformInducing

theorem denseRange_simpleToLpMeas : DenseRange (simpleToLpMeas (μ := μ) (E := E) hm) :=
  (lpMeasToLpTrimLie E ℝ 2 μ hm).symm.surjective.denseRange.comp
    (@Lp.simpleFunc.denseRange Ω E m _ 2 (μ.trim hm) _ ENNReal.ofNat_ne_top)
    (lpMeasToLpTrimLie E ℝ 2 μ hm).symm.continuous

/-- The embedding sends the simple function `1_s · c` to `1_s · c`. -/
theorem coe_simpleToLpMeas_indicatorConst {s : Set Ω} (hs : MeasurableSet[m] s)
    (hμs : μ.trim hm s ≠ ⊤) (c : E) :
    (simpleToLpMeas hm (@Lp.simpleFunc.indicatorConst Ω E m _ 2 (μ.trim hm) s hs hμs c)
      : Lp E 2 μ) = indicatorConstLp 2 (hm s hs) ((le_trim hm).trans_lt hμs.lt_top).ne c := by
  rw [simpleToLpMeas_apply, @Lp.simpleFunc.coe_indicatorConst Ω E m,
    lpMeasToLpTrimLie_symm_indicator]

end Embedding

/-! ### Multiplication by an indicator -/

section Indicator

variable {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E] {B : Set Ω}

/-- The product `1_B · f` of `f ∈ L²` with the indicator of a measurable set. -/
noncomputable def indicatorLp (hB : MeasurableSet[mΩ] B) (f : Lp E 2 μ) : Lp E 2 μ :=
  ((Lp.memLp f).indicator hB).toLp (B.indicator f)

theorem coeFn_indicatorLp (hB : MeasurableSet[mΩ] B) (f : Lp E 2 μ) :
    (indicatorLp hB f : Ω → E) =ᵐ[μ] B.indicator f :=
  MemLp.coeFn_toLp _

theorem indicatorLp_add (hB : MeasurableSet[mΩ] B) (f g : Lp E 2 μ) :
    indicatorLp hB (f + g) = indicatorLp hB f + indicatorLp hB g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorLp hB (f + g), coeFn_indicatorLp hB f, coeFn_indicatorLp hB g,
    Lp.coeFn_add f g, Lp.coeFn_add (indicatorLp hB f) (indicatorLp hB g)] with ω h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3]
  by_cases hω : ω ∈ B
  · simp only [Set.indicator_of_mem hω, h4, Pi.add_apply]
  · simp only [Set.indicator_of_notMem hω, add_zero]

theorem norm_indicatorLp_le (hB : MeasurableSet[mΩ] B) (f : Lp E 2 μ) :
    ‖indicatorLp hB f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, indicatorLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le _)

variable [NormedSpace ℝ E]

theorem indicatorLp_smul (hB : MeasurableSet[mΩ] B) (c : ℝ) (f : Lp E 2 μ) :
    indicatorLp hB (c • f) = c • indicatorLp hB f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorLp hB (c • f), coeFn_indicatorLp hB f, Lp.coeFn_smul c f,
    Lp.coeFn_smul c (indicatorLp hB f)] with ω h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2]
  by_cases hω : ω ∈ B
  · simp only [Set.indicator_of_mem hω, h3, Pi.smul_apply]
  · simp only [Set.indicator_of_notMem hω, smul_zero]

/-- Multiplication by the indicator of a measurable set, as a continuous linear map on `L²`. -/
noncomputable def indicatorL2 (hB : MeasurableSet[mΩ] B) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := indicatorLp hB
      map_add' := indicatorLp_add hB
      map_smul' := indicatorLp_smul hB }
    1 (norm_indicatorLp_le hB)

theorem coeFn_indicatorL2 (hB : MeasurableSet[mΩ] B) (f : Lp E 2 μ) :
    (indicatorL2 hB f : Ω → E) =ᵐ[μ] B.indicator f :=
  coeFn_indicatorLp hB f

theorem indicatorL2_indicatorConstLp (hB : MeasurableSet[mΩ] B) {s : Set Ω}
    (hs : MeasurableSet[mΩ] s) (hμs : μ s ≠ ⊤) (c : E) :
    indicatorL2 hB (indicatorConstLp 2 hs hμs c)
      = indicatorConstLp 2 (hB.inter hs) (measure_ne_top_of_subset Set.inter_subset_right hμs)
          c := by
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorL2 hB (indicatorConstLp 2 hs hμs c),
    @indicatorConstLp_coeFn _ _ _ 2 μ _ s hs hμs c, @indicatorConstLp_coeFn _ _ _ 2 μ _ _
      (hB.inter hs) (measure_ne_top_of_subset Set.inter_subset_right hμs) c] with ω h1 h2 h3
  rw [h1, h3]
  by_cases hω : ω ∈ B
  · rw [Set.indicator_of_mem hω, h2]
    by_cases hωs : ω ∈ s <;> simp [hω, hωs]
  · simp [hω]

theorem indicatorL2_mem_lpMeas {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hB : MeasurableSet[m] B) (f : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ) :
    indicatorL2 (hm B hB) (f : Lp E 2 μ) ∈ @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ := by
  have hf := lpMeas.aestronglyMeasurable f
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  refine ⟨B.indicator (hf.mk _), hf.stronglyMeasurable_mk.indicator hB, ?_⟩
  filter_upwards [coeFn_indicatorL2 (hm B hB) (f : Lp E 2 μ), hf.ae_eq_mk] with ω h1 h2
  rw [h1]
  by_cases hω : ω ∈ B
  · simp only [Set.indicator_of_mem hω, h2]
  · simp only [Set.indicator_of_notMem hω]

/-- Multiplication by the indicator of `B ∈ m`, on the square-integrable `m`-measurable
functions. -/
noncomputable def indicatorLpMeas {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hB : MeasurableSet[m] B) : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ →L[ℝ] @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ :=
  ((indicatorL2 (hm B hB)).comp (@lpMeas Ω E ℝ _ _ _ m mΩ 2 μ).subtypeL).codRestrict _
    (indicatorL2_mem_lpMeas hm hB)

@[simp]
theorem coe_indicatorLpMeas {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hB : MeasurableSet[m] B)
    (f : @lpMeas Ω E ℝ _ _ _ m mΩ 2 μ) :
    (indicatorLpMeas hm hB f : Lp E 2 μ) = indicatorL2 (hm B hB) (f : Lp E 2 μ) := rfl

end Indicator

/-! ### The extension -/

namespace IsonormalFamily
open APosteriori

variable {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {m m' : MeasurableSpace Ω} {τ : ℝ} (F : IsonormalFamily μ H m m' τ)
  (hm : m ≤ mΩ)

/-- The increment map of an isonormal family on all square-integrable `m`-measurable
integrands: the continuous extension of the map on simple integrands. -/
noncomputable def extOp : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (F.simpleOp hm).extend (simpleToLpMeas hm)

theorem extOp_simpleToLpMeas (f : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm)) :
    F.extOp hm (simpleToLpMeas hm f) = F.simpleOp hm f :=
  ContinuousLinearMap.extend_eq _ (denseRange_simpleToLpMeas hm)
    (isUniformInducing_simpleToLpMeas hm) f

/-- The increment map scales the energy by `τ`: `‖I U‖² = τ ‖U‖²`. -/
theorem norm_extOp_sq (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    ‖F.extOp hm U‖ ^ 2 = τ * ‖U‖ ^ 2 := by
  refine (denseRange_simpleToLpMeas hm).induction_on U
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [F.extOp_simpleToLpMeas hm, F.norm_simpleOp_sq hm, norm_simpleToLpMeas]

/-- Increments are orthogonal to the `m`-measurable variables. -/
theorem inner_extOp_eq_zero (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ)
    (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) : inner ℝ (A : Lp ℝ 2 μ) (F.extOp hm U) = 0 := by
  refine (denseRange_simpleToLpMeas hm).induction_on U
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [F.extOp_simpleToLpMeas hm]
  exact F.inner_simpleOp_eq_zero hm f A

/-- Increments are measurable for every σ-algebra containing the past and the step. -/
theorem extOp_mem_lpMeas (hm' : m' ≤ mΩ) (hmm' : m ≤ m') (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    F.extOp hm U ∈ @lpMeas Ω ℝ ℝ _ _ _ m' mΩ 2 μ := by
  refine (denseRange_simpleToLpMeas hm).induction_on U
    ((isClosed_aestronglyMeasurable hm').preimage (F.extOp hm).continuous) fun f => ?_
  rw [F.extOp_simpleToLpMeas hm]
  exact F.simpleOp_mem_lpMeas hm hmm' f

end IsonormalFamily

/-! ### The increment step of an isonormal family -/

namespace L2IncrementStep
open APosteriori

variable {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {m m' : MeasurableSpace Ω} {τ : ℝ} (F : IsonormalFamily μ H m m' τ)
  (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (hmm' : m ≤ m')

/-- The increment step of an isonormal family `j` from `m` to `m'`: the continuous linear
extension of `∑ₖ 1_{Bₖ} hₖ ↦ ∑ₖ 1_{Bₖ} · j hₖ` from the `m`-measurable simple integrands. -/
noncomputable def ofIsonormal : L2IncrementStep μ H m m' τ where
  I := F.extOp hm
  norm_sq := F.norm_extOp_sq hm
  inner_past := F.inner_extOp_eq_zero hm
  mem_next := F.extOp_mem_lpMeas hm hm' hmm'

@[simp]
theorem ofIsonormal_I : (ofIsonormal F hm hm' hmm').I = F.extOp hm := rfl

/-- The step sends `1_s · h` to `1_s · j h`. -/
theorem ofIsonormal_I_indicatorConstLp {s : Set Ω} (hs : MeasurableSet[m] s) (hμs : μ s ≠ ⊤)
    (h : H) :
    (ofIsonormal F hm hm' hmm').I
        ⟨indicatorConstLp 2 (hm s hs) hμs h, mem_lpMeas_indicatorConstLp hm hs hμs⟩
      = F.setOp s h := by
  have hμs' : μ.trim hm s ≠ ⊤ := by rwa [trim_measurableSet_eq hm hs]
  have e : (⟨indicatorConstLp 2 (hm s hs) hμs h, mem_lpMeas_indicatorConstLp hm hs hμs⟩
      : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ)
      = simpleToLpMeas hm (@Lp.simpleFunc.indicatorConst Ω H m _ 2 (μ.trim hm) s hs hμs' h) :=
    Subtype.ext (coe_simpleToLpMeas_indicatorConst hm hs hμs' h).symm
  rw [ofIsonormal_I, e, F.extOp_simpleToLpMeas hm, F.simpleOp_indicatorConst hm hs hμs'.lt_top]

theorem coeFn_ofIsonormal_I_indicatorConstLp {s : Set Ω} (hs : MeasurableSet[m] s)
    (hμs : μ s ≠ ⊤) (h : H) :
    ((ofIsonormal F hm hm' hmm').I
        ⟨indicatorConstLp 2 (hm s hs) hμs h, mem_lpMeas_indicatorConstLp hm hs hμs⟩
      : Ω → ℝ) =ᵐ[μ] s.indicator (F.j h) := by
  rw [ofIsonormal_I_indicatorConstLp F hm hm' hmm' hs hμs h]
  exact F.coeFn_setOp (hm s hs) h

/-- The step commutes with multiplication by the indicator of `B ∈ m`:
`I (1_B · U) = 1_B · I U`. -/
theorem ofIsonormal_I_indicatorLpMeas {B : Set Ω} (hB : MeasurableSet[m] B)
    (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    (ofIsonormal F hm hm' hmm').I (indicatorLpMeas hm hB U)
      = indicatorL2 (hm B hB) ((ofIsonormal F hm hm' hmm').I U) := by
  set S := ofIsonormal F hm hm' hmm'
  change (S.I.comp (indicatorLpMeas hm hB)) U = ((indicatorL2 (hm B hB)).comp S.I) U
  refine (denseRange_simpleToLpMeas hm).induction_on U
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
    fun f => ?_
  refine @Lp.simpleFunc.induction Ω H m _ 2 (μ.trim hm) two_ne_zero ENNReal.ofNat_ne_top
    (fun f => (S.I.comp (indicatorLpMeas hm hB)) (simpleToLpMeas hm f)
      = ((indicatorL2 (hm B hB)).comp S.I) (simpleToLpMeas hm f)) ?_ ?_ f
  · intro c s hs hμs
    have hμs' : μ s ≠ ⊤ := by rw [← trim_measurableSet_eq hm hs]; exact hμs.ne
    have e : simpleToLpMeas hm
        (@Lp.simpleFunc.indicatorConst Ω H m _ 2 (μ.trim hm) s hs hμs.ne c)
        = ⟨indicatorConstLp 2 (hm s hs) hμs' c, mem_lpMeas_indicatorConstLp hm hs hμs'⟩ :=
      Subtype.ext (coe_simpleToLpMeas_indicatorConst hm hs hμs.ne c)
    have hμBs : μ (B ∩ s) ≠ ⊤ := ne_top_of_le_ne_top hμs' (measure_mono Set.inter_subset_right)
    have e' : indicatorLpMeas hm hB
        ⟨indicatorConstLp 2 (hm s hs) hμs' c, mem_lpMeas_indicatorConstLp hm hs hμs'⟩
        = ⟨indicatorConstLp 2 (hm _ (hB.inter hs)) hμBs c,
          mem_lpMeas_indicatorConstLp hm (hB.inter hs) hμBs⟩ :=
      Subtype.ext (indicatorL2_indicatorConstLp (hm B hB) (hm s hs) hμs' c)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e, e',
      ofIsonormal_I_indicatorConstLp F hm hm' hmm' (hB.inter hs) hμBs,
      ofIsonormal_I_indicatorConstLp F hm hm' hmm' hs hμs']
    refine Lp.ext ?_
    filter_upwards [F.coeFn_setOp (hm _ (hB.inter hs)) c,
      coeFn_indicatorL2 (hm B hB) (F.setOp s c), F.coeFn_setOp (hm s hs) c] with ω h1 h2 h3
    rw [h1, h2]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, h3]
      by_cases hωs : ω ∈ s <;> simp [hω, hωs]
    · simp [hω]
  · intro f g hf hg _ hPf hPg
    simp only [map_add] at hPf hPg ⊢
    rw [hPf, hPg]

end L2IncrementStep

/-! ### Scalar multiples of a fixed vector -/

section SmulConst

variable {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m : MeasurableSpace Ω}

variable (μ m) in
/-- The integrand `A • h` of a square-integrable `m`-measurable real `A` and a fixed `h ∈ H`, as a
continuous linear map in `A`. -/
noncomputable def lpMeasSmulConst (h : H) :
    @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ →L[ℝ] @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ :=
  (((ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 μ).comp
    (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ).subtypeL).codRestrict _
    fun A => mem_lpMeas_compLp (ContinuousLinearMap.toSpanSingleton ℝ h) A

theorem coeFn_lpMeasSmulConst (h : H) (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) :
    ((lpMeasSmulConst μ m h A : Lp H 2 μ) : Ω → H) =ᵐ[μ] fun ω => (A : Ω → ℝ) ω • h := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ h).coeFn_compLp'
    (A : Lp ℝ 2 μ)] with ω hω
  rw [← ContinuousLinearMap.toSpanSingleton_apply ℝ h]
  exact hω

/-- On `1_s · c` the map is `1_s · (c • h)`. -/
theorem lpMeasSmulConst_indicatorConstLp (hm : m ≤ mΩ) (h : H) {s : Set Ω}
    (hs : MeasurableSet[m] s) (hμs : μ s ≠ ⊤) (c : ℝ) :
    lpMeasSmulConst μ m h ⟨indicatorConstLp 2 (hm s hs) hμs c,
        mem_lpMeas_indicatorConstLp hm hs hμs⟩
      = ⟨indicatorConstLp 2 (hm s hs) hμs (c • h), mem_lpMeas_indicatorConstLp hm hs hμs⟩ := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_lpMeasSmulConst h (⟨indicatorConstLp 2 (hm s hs) hμs c,
      mem_lpMeas_indicatorConstLp hm hs hμs⟩ : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ),
    @indicatorConstLp_coeFn _ _ _ 2 μ _ s (hm s hs) hμs c,
    @indicatorConstLp_coeFn _ _ _ 2 μ _ s (hm s hs) hμs (c • h)] with ω h1 h2 h3
  rw [h1, h3]
  change (indicatorConstLp 2 (hm s hs) hμs c : Ω → ℝ) ω • h = _
  rw [h2]
  by_cases hω : ω ∈ s <;> simp [hω]

end SmulConst

namespace IsonormalFamily
open APosteriori

variable {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m m' : MeasurableSpace Ω} {τ : ℝ} (F : IsonormalFamily μ H m m' τ)

/-! #### Products with the past -/

section Products

variable {A : Ω → ℝ} (hA : MemLp A 2 μ) (hAm : StronglyMeasurable[m] A) (h : H)
include hA hAm

omit hA in
/-- The squares of an `m`-measurable `A` and of `j h` are independent. -/
theorem indepFun_sq_sq : IndepFun (fun ω => A ω ^ 2) (fun ω => F.j h ω ^ 2) μ :=
  (F.indepFun hAm.measurable h).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)

/-- The product `A · j h` with a square-integrable `m`-measurable `A` is square-integrable. -/
theorem memLp_mul : MemLp (fun ω => A ω * F.j h ω) 2 μ := by
  refine (memLp_two_iff_integrable_sq (f := fun ω => A ω * F.j h ω)
    (hA.aestronglyMeasurable.mul (F.memLp h).aestronglyMeasurable)).mpr ?_
  have hint : Integrable (fun ω => A ω ^ 2 * F.j h ω ^ 2) μ :=
    (F.indepFun_sq_sq hAm h).integrable_mul hA.integrable_sq (F.memLp h).integrable_sq
  simpa only [mul_pow] using hint

/-- `𝔼[(A · j h)²] = 𝔼[A²] 𝔼[(j h)²]` for a square-integrable `m`-measurable `A`. -/
theorem integral_mul_sq :
    ∫ ω, (A ω * F.j h ω) ^ 2 ∂μ = (∫ ω, A ω ^ 2 ∂μ) * ∫ ω, F.j h ω ^ 2 ∂μ := by
  have e : ∫ ω, A ω ^ 2 * F.j h ω ^ 2 ∂μ = (∫ ω, A ω ^ 2 ∂μ) * ∫ ω, F.j h ω ^ 2 ∂μ :=
    (F.indepFun_sq_sq hAm h).integral_mul_eq_mul_integral
      (hA.aestronglyMeasurable.pow 2) ((F.memLp h).aestronglyMeasurable.pow 2)
  simp_rw [mul_pow]
  exact e

/-- `‖A · j h‖ = ‖A‖ ‖j h‖` in `L²` for a square-integrable `m`-measurable `A`. -/
theorem norm_toLp_mul :
    ‖(F.memLp_mul hA hAm h).toLp _‖ = ‖hA.toLp A‖ * ‖(F.memLp h).toLp (F.j h)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg ((F.memLp_mul hA hAm h).toLp _)), norm_toLp_sq,
    F.integral_mul_sq hA hAm h, ← norm_toLp_sq hA, ← norm_toLp_sq (F.memLp h), ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

end Products

/-- The product `A · j h` with `A ∈ L²(m)` is square-integrable. -/
theorem memLp_coe_mul (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) (h : H) :
    MemLp (fun ω => (A : Ω → ℝ) ω * F.j h ω) 2 μ := by
  have hA := lpMeas.aestronglyMeasurable A
  refine (F.memLp_mul ((Lp.memLp (A : Lp ℝ 2 μ)).ae_eq hA.ae_eq_mk) hA.stronglyMeasurable_mk
    h).ae_eq ?_
  filter_upwards [hA.ae_eq_mk] with ω hω
  rw [hω]

/-- `‖A · j h‖ = ‖A‖ ‖j h‖` in `L²` for `A ∈ L²(m)`. -/
theorem norm_toLp_coe_mul (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) (h : H) :
    ‖(F.memLp_coe_mul A h).toLp _‖ = ‖A‖ * ‖(F.memLp h).toLp (F.j h)‖ := by
  have hA := lpMeas.aestronglyMeasurable A
  have hAL := (Lp.memLp (A : Lp ℝ 2 μ)).ae_eq hA.ae_eq_mk
  have e1 : (F.memLp_coe_mul A h).toLp _
      = (F.memLp_mul hAL hA.stronglyMeasurable_mk h).toLp _ := by
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [hA.ae_eq_mk] with ω hω
    rw [hω]
  have e2 : hAL.toLp _ = (A : Lp ℝ 2 μ) :=
    Lp.ext (hAL.coeFn_toLp.trans hA.ae_eq_mk.symm)
  rw [e1, F.norm_toLp_mul hAL hA.stronglyMeasurable_mk h, e2]
  rfl

/-- Multiplication `A ↦ A · j h` of the square-integrable `m`-measurable variables by `j h`, as a
continuous linear map into `L²`. -/
noncomputable def mulOp (h : H) : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun A => (F.memLp_coe_mul A h).toLp _
      map_add' := fun A B => by
        refine Lp.ext ?_
        filter_upwards [(F.memLp_coe_mul (A + B) h).coeFn_toLp, (F.memLp_coe_mul A h).coeFn_toLp,
          (F.memLp_coe_mul B h).coeFn_toLp,
          Lp.coeFn_add ((F.memLp_coe_mul A h).toLp _) ((F.memLp_coe_mul B h).toLp _),
          Lp.coeFn_add (A : Lp ℝ 2 μ) (B : Lp ℝ 2 μ)] with ω h1 h2 h3 h4 h5
        rw [h4, h1, Pi.add_apply, h2, h3, Submodule.coe_add, h5, Pi.add_apply, add_mul]
      map_smul' := fun c A => by
        refine Lp.ext ?_
        filter_upwards [(F.memLp_coe_mul (c • A) h).coeFn_toLp,
          (F.memLp_coe_mul A h).coeFn_toLp, Lp.coeFn_smul c ((F.memLp_coe_mul A h).toLp _),
          Lp.coeFn_smul c (A : Lp ℝ 2 μ)] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h3, h1, Pi.smul_apply, h2, Submodule.coe_smul, h4, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_assoc] }
    ‖(F.memLp h).toLp (F.j h)‖ fun A => by
      rw [mul_comm]
      exact (F.norm_toLp_coe_mul A h).le

theorem coeFn_mulOp (h : H) (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) :
    (F.mulOp h A : Ω → ℝ) =ᵐ[μ] fun ω => (A : Ω → ℝ) ω * F.j h ω :=
  (F.memLp_coe_mul A h).coeFn_toLp

end IsonormalFamily

namespace L2IncrementStep
open APosteriori

variable {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {m m' : MeasurableSpace Ω} {τ : ℝ} (F : IsonormalFamily μ H m m' τ)
  (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (hmm' : m ≤ m')

/-- The step sends the integrand `A • h` to `A · j h` for every square-integrable
`m`-measurable real `A`. -/
theorem ofIsonormal_I_lpMeasSmulConst (h : H) (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) :
    (ofIsonormal F hm hm' hmm').I (lpMeasSmulConst μ m h A) = F.mulOp h A := by
  set S := ofIsonormal F hm hm' hmm'
  change (S.I.comp (lpMeasSmulConst μ m h)) A = F.mulOp h A
  refine (denseRange_simpleToLpMeas hm).induction_on A
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
    fun f => ?_
  refine @Lp.simpleFunc.induction Ω ℝ m _ 2 (μ.trim hm) two_ne_zero ENNReal.ofNat_ne_top
    (fun f => (S.I.comp (lpMeasSmulConst μ m h)) (simpleToLpMeas hm f)
      = F.mulOp h (simpleToLpMeas hm f)) ?_ ?_ f
  · intro c s hs hμs
    have hμs' : μ s ≠ ⊤ := by rw [← trim_measurableSet_eq hm hs]; exact hμs.ne
    have e : simpleToLpMeas hm
        (@Lp.simpleFunc.indicatorConst Ω ℝ m _ 2 (μ.trim hm) s hs hμs.ne c)
        = ⟨indicatorConstLp 2 (hm s hs) hμs' c, mem_lpMeas_indicatorConstLp hm hs hμs'⟩ :=
      Subtype.ext (coe_simpleToLpMeas_indicatorConst hm hs hμs.ne c)
    rw [ContinuousLinearMap.comp_apply, e, lpMeasSmulConst_indicatorConstLp hm h hs hμs' c,
      ofIsonormal_I_indicatorConstLp F hm hm' hmm' hs hμs']
    refine Lp.ext ?_
    filter_upwards [F.coeFn_setOp (hm s hs) (c • h),
      F.coeFn_mulOp h ⟨indicatorConstLp 2 (hm s hs) hμs' c,
        mem_lpMeas_indicatorConstLp hm hs hμs'⟩,
      @indicatorConstLp_coeFn _ _ _ 2 μ _ s (hm s hs) hμs' c, F.smul_ae c h] with ω h1 h2 h3 h4
    rw [h1, h2]
    change s.indicator (F.j (c • h)) ω = (indicatorConstLp 2 (hm s hs) hμs' c : Ω → ℝ) ω * _
    rw [h3]
    by_cases hω : ω ∈ s <;> simp [hω, h4]
  · intro f g _ _ _ hPf hPg
    simp only [map_add] at hPf hPg ⊢
    rw [hPf, hPg]

/-- The step on `A • h` is `A · j h` almost everywhere. -/
theorem coeFn_ofIsonormal_I_lpMeasSmulConst (h : H) (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) :
    ((ofIsonormal F hm hm' hmm').I (lpMeasSmulConst μ m h A) : Ω → ℝ)
      =ᵐ[μ] fun ω => (A : Ω → ℝ) ω * F.j h ω := by
  rw [ofIsonormal_I_lpMeasSmulConst]
  exact F.coeFn_mulOp h A

end L2IncrementStep

end APosteriori.OneStep
