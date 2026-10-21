/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.L2IncrementStep
import Mathlib.MeasureTheory.Integral.SetToL1
import Mathlib.Probability.Independence.Integration

/-!
# Increments of simple integrands from an isonormal family

An isonormal family from `m` to `m'` with step size `τ` is a family `h ↦ j h` of real random
variables indexed by a real inner product space `H`, linear up to null sets, with
`𝔼[(j h)²] = τ ‖h‖²`, each `j h` centred, `m'`-measurable and independent of `m`. The motivating
example is `j (z, u) = z · ΔW + ∫ u dÑ` for a Brownian increment `ΔW` and a compensated Poisson
random measure `Ñ` over one cell.

On the `m`-measurable simple integrands `U = ∑ₖ 1_{Bₖ} hₖ` the increment is
`∑ₖ 1_{Bₖ} · j hₖ`. This file constructs it as `MeasureTheory.SimpleFunc.setToSimpleFunc` of the
set function `B ↦ (h ↦ 1_B · j h)` on the `L²` simple functions of the trimmed measure
`μ.trim hm`, and shows that it satisfies the three properties of an `L2IncrementStep` on simple
integrands: the isometry up to the factor `τ`, orthogonality to the square-integrable
`m`-measurable variables, and `m'`-measurability.

## Main definitions

* `setToL2S` — `MeasureTheory.SimpleFunc.setToSimpleFunc` on the square-integrable simple
  functions.
* `IsonormalFamily` — the family `j` with its properties.
* `IsonormalFamily.setOp` — the continuous linear map `h ↦ 1_B · j h` into `L²`.
* `IsonormalFamily.simpleOp` — the increment map on the `m`-measurable `L²` simple integrands.

## Main statements

* `inner_setToL2S` — if `⟪T s x, T t y⟫ = τ ν(s ∩ t) ⟪x, y⟫`, then `setToL2S T` multiplies
  inner products by `τ`.
* `IsonormalFamily.finMeasAdditive_setOp` — `B ↦ (h ↦ 1_B · j h)` is additive on disjoint sets.
* `IsonormalFamily.inner_setOp_setOp` — its Gram identity
  `⟪1_s · j x, 1_t · j y⟫ = τ μ(s ∩ t) ⟪x, y⟫`.
* `IsonormalFamily.inner_simpleOpₗ`, `IsonormalFamily.norm_simpleOp_sq` — the isometry.
* `IsonormalFamily.inner_simpleOp_eq_zero` — orthogonality to `L²(m)`.
* `IsonormalFamily.simpleOp_mem_lpMeas` — `m'`-measurability.
-/

namespace APosteriori.OneStep
open APosteriori

open MeasureTheory ProbabilityTheory

attribute [local instance] Lp.simpleFunc.module Lp.simpleFunc.normedSpace

/-! ### `MeasureTheory.SimpleFunc.setToSimpleFunc` on square-integrable simple functions -/

section SetToL2S

variable {α E G : Type*} {mα : MeasurableSpace α} {ν : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
theorem integrable_toSimpleFunc (f : Lp.simpleFunc E 2 ν) :
    Integrable (Lp.simpleFunc.toSimpleFunc f) ν :=
  (SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).mp (Lp.simpleFunc.memLp f)

/-- The map `∑ₓ T (f⁻¹' {x}) x` on the square-integrable simple functions. -/
noncomputable def setToL2S (T : Set α → E →L[ℝ] G) (f : Lp.simpleFunc E 2 ν) : G :=
  (Lp.simpleFunc.toSimpleFunc f).setToSimpleFunc T

variable {T : Set α → E →L[ℝ] G} (h_zero : ∀ s, MeasurableSet s → ν s = 0 → T s = 0)
  (h_add : FinMeasAdditive ν T)
include h_zero h_add

theorem setToL2S_add (f g : Lp.simpleFunc E 2 ν) :
    setToL2S T (f + g) = setToL2S T f + setToL2S T g := by
  simp_rw [setToL2S]
  rw [← SimpleFunc.setToSimpleFunc_add T h_add (integrable_toSimpleFunc f)
    (integrable_toSimpleFunc g)]
  exact SimpleFunc.setToSimpleFunc_congr T h_zero h_add (integrable_toSimpleFunc _)
    (Lp.simpleFunc.add_toSimpleFunc f g)

theorem setToL2S_smul (c : ℝ) (f : Lp.simpleFunc E 2 ν) :
    setToL2S T (c • f) = c • setToL2S T f := by
  simp_rw [setToL2S]
  rw [← SimpleFunc.setToSimpleFunc_smul_real T h_add c (integrable_toSimpleFunc f)]
  exact SimpleFunc.setToSimpleFunc_congr T h_zero h_add (integrable_toSimpleFunc _)
    (Lp.simpleFunc.smul_toSimpleFunc c f)

/-- `setToL2S` as a linear map. -/
noncomputable def setToL2Sₗ : Lp.simpleFunc E 2 ν →ₗ[ℝ] G where
  toFun := setToL2S T
  map_add' := setToL2S_add h_zero h_add
  map_smul' := setToL2S_smul h_zero h_add

theorem setToL2S_indicatorConst {s : Set α} (hs : MeasurableSet s) (hμs : ν s < ⊤) (x : E) :
    setToL2S T (Lp.simpleFunc.indicatorConst 2 hs hμs.ne x) = T s x := by
  have h_empty : T ∅ = 0 := h_zero _ MeasurableSet.empty measure_empty
  refine Eq.trans ?_ (SimpleFunc.setToSimpleFunc_indicator T h_empty hs x)
  exact SimpleFunc.setToSimpleFunc_congr T h_zero h_add (integrable_toSimpleFunc _)
    (Lp.simpleFunc.toSimpleFunc_indicatorConst hs hμs.ne x)

/-- If the values of `T` lie in a submodule, so do the values of `setToL2S T`. -/
theorem setToL2S_mem (K : Submodule ℝ G)
    (hK : ∀ s, MeasurableSet s → ν s < ⊤ → ∀ x, T s x ∈ K) (f : Lp.simpleFunc E 2 ν) :
    setToL2S T f ∈ K := by
  induction f using Lp.simpleFunc.induction two_ne_zero ENNReal.ofNat_ne_top with
  | indicatorConst c hs hμs =>
    rw [setToL2S_indicatorConst h_zero h_add hs hμs]
    exact hK _ hs hμs c
  | add _ _ _ hf hg =>
    rw [setToL2S_add h_zero h_add]
    exact K.add_mem hf hg

end SetToL2S

section InnerSetToL2S

variable {α E G : Type*} {mα : MeasurableSpace α} {ν : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {T : Set α → E →L[ℝ] G} (h_zero : ∀ s, MeasurableSet s → ν s = 0 → T s = 0)
  (h_add : FinMeasAdditive ν T)
include h_zero h_add

/-- If `⟪T s x, T t y⟫ = τ ν(s ∩ t) ⟪x, y⟫` on sets of finite measure, then `setToL2S T`
multiplies inner products by `τ`. -/
theorem inner_setToL2S {τ : ℝ}
    (h_gram : ∀ s t, MeasurableSet s → MeasurableSet t → ν s < ⊤ → ν t < ⊤ → ∀ x y : E,
      inner ℝ (T s x) (T t y) = τ * (ν.real (s ∩ t) * inner ℝ x y))
    (f g : Lp.simpleFunc E 2 ν) :
    inner ℝ (setToL2S T f) (setToL2S T g) = τ * inner ℝ (f : Lp E 2 ν) (g : Lp E 2 ν) := by
  induction f using Lp.simpleFunc.induction two_ne_zero ENNReal.ofNat_ne_top with
  | indicatorConst c hs hμs =>
    induction g using Lp.simpleFunc.induction two_ne_zero ENNReal.ofNat_ne_top with
    | indicatorConst c' ht hμt =>
      rw [setToL2S_indicatorConst h_zero h_add hs hμs,
        setToL2S_indicatorConst h_zero h_add ht hμt, h_gram _ _ hs ht hμs hμt,
        Lp.simpleFunc.coe_indicatorConst, Lp.simpleFunc.coe_indicatorConst,
        L2.inner_indicatorConstLp_indicatorConstLp, smul_eq_mul]
    | add _ _ _ hf hg =>
      rw [setToL2S_add h_zero h_add, inner_add_right, hf, hg, AddSubgroup.coe_add,
        inner_add_right, mul_add]
  | add _ _ _ hf hg =>
    rw [setToL2S_add h_zero h_add, inner_add_left, hf, hg, AddSubgroup.coe_add,
      inner_add_left, mul_add]

end InnerSetToL2S

/-! ### Isonormal families -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section Family

variable (μ : Measure Ω) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An isonormal family from the σ-algebra `m` to `m'` with step size `τ`: real random variables
`j h`, indexed by `h ∈ H`, linear up to null sets, square-integrable with
`‖j h‖²_{L²} = τ ‖h‖²`, centred, `m'`-measurable and independent of `m`. -/
structure IsonormalFamily (m m' : MeasurableSpace Ω) (τ : ℝ) where
  /-- The family of variables. -/
  j : H → Ω → ℝ
  /-- Each variable is square-integrable. -/
  memLp : ∀ h, MemLp (j h) 2 μ
  /-- Additivity up to null sets. -/
  add_ae : ∀ h h', j (h + h') =ᵐ[μ] j h + j h'
  /-- Homogeneity up to null sets. -/
  smul_ae : ∀ (c : ℝ) h, j (c • h) =ᵐ[μ] c • j h
  /-- The second moment `τ ‖h‖²`. -/
  norm_sq : ∀ h, ‖(memLp h).toLp (j h)‖ ^ 2 = τ * ‖h‖ ^ 2
  /-- Each variable is centred. -/
  integral_eq_zero : ∀ h, ∫ ω, j h ω ∂μ = 0
  /-- Each variable is `m'`-measurable up to a null set. -/
  aestronglyMeasurable : ∀ h, AEStronglyMeasurable[m'] (j h) μ
  /-- Each variable is independent of `m`. -/
  indep : ∀ h, Indep m (MeasurableSpace.comap (j h) inferInstance) μ

end Family

namespace IsonormalFamily
open APosteriori

variable {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m m' : MeasurableSpace Ω} {τ : ℝ} (F : IsonormalFamily μ H m m' τ)

/-! #### Moments against the past -/

theorem integral_sq (h : H) : ∫ ω, F.j h ω ^ 2 ∂μ = τ * ‖h‖ ^ 2 := by
  rw [← APosteriori.OneStep.norm_toLp_sq (F.memLp h), F.norm_sq]

theorem norm_toLp (h : H) : ‖(F.memLp h).toLp (F.j h)‖ = Real.sqrt τ * ‖h‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), F.norm_sq, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem indepFun {A : Ω → ℝ} (hA : Measurable[m] A) (h : H) : IndepFun A (F.j h) μ :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (F.indep h) hA.comap_le)

/-- An `m`-measurable factor is uncorrelated with every `j h`. -/
theorem integral_mul_eq_zero (hm : m ≤ mΩ) {A : Ω → ℝ} (hA : StronglyMeasurable[m] A)
    (h : H) : ∫ ω, A ω * F.j h ω ∂μ = 0 := by
  have := (F.indepFun hA.measurable h).integral_mul_eq_mul_integral
    (hA.mono hm).aestronglyMeasurable (F.memLp h).aestronglyMeasurable
  simpa [F.integral_eq_zero] using this

/-- `𝔼[1_C (j h)²] = μ(C) τ ‖h‖²` for `C ∈ m`. -/
theorem integral_indicator_sq (hm : m ≤ mΩ) {C : Set Ω} (hC : MeasurableSet[m] C) (h : H) :
    ∫ ω, C.indicator (fun ω => F.j h ω ^ 2) ω ∂μ = μ.real C * (τ * ‖h‖ ^ 2) := by
  have h1 : IndepFun (C.indicator (1 : Ω → ℝ)) (F.j h) μ :=
    F.indepFun (measurable_const.indicator hC) h
  have hind : IndepFun (C.indicator (1 : Ω → ℝ)) ((fun x : ℝ => x ^ 2) ∘ F.j h) μ :=
    h1.comp measurable_id (continuous_pow 2).measurable
  have := hind.integral_mul_eq_mul_integral
    ((stronglyMeasurable_const.indicator (hm C hC)).aestronglyMeasurable)
    ((F.memLp h).integrable_sq.aestronglyMeasurable)
  rw [integral_indicator_one (hm C hC)] at this
  rw [← F.integral_sq h]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).trans this
  by_cases hω : ω ∈ C <;> simp [hω]

/-- The polarised form `𝔼[1_C · j h · j h'] = μ(C) τ ⟪h, h'⟫` for `C ∈ m`. -/
theorem integral_indicator_mul (hm : m ≤ mΩ) {C : Set Ω} (hC : MeasurableSet[m] C)
    (h h' : H) :
    ∫ ω, C.indicator (fun ω => F.j h ω * F.j h' ω) ω ∂μ = μ.real C * (τ * inner ℝ h h') := by
  have hint : ∀ x, Integrable (C.indicator fun ω => F.j x ω ^ 2) μ := fun x =>
    (F.memLp x).integrable_sq.indicator (hm C hC)
  have e : (C.indicator fun ω => F.j h ω * F.j h' ω) =ᵐ[μ] fun ω =>
      (C.indicator (fun ω => F.j (h + h') ω ^ 2) ω - C.indicator (fun ω => F.j h ω ^ 2) ω
        - C.indicator (fun ω => F.j h' ω ^ 2) ω) / 2 := by
    filter_upwards [F.add_ae h h'] with ω hω
    by_cases hωC : ω ∈ C
    · simp only [Set.indicator_of_mem hωC, hω, Pi.add_apply]
      ring
    · simp [Set.indicator_of_notMem hωC]
  rw [integral_congr_ae e, integral_div, integral_sub _ (hint _),
    integral_sub (hint _) (hint _), F.integral_indicator_sq hm hC,
    F.integral_indicator_sq hm hC, F.integral_indicator_sq hm hC,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  · ring
  · exact (hint _).sub (hint _)

/-! #### The increments restricted to a set -/

/-- The increment of `h` on the set `B`, `1_B · j h`, as an element of `L²`; it is `0` for a
non-measurable `B`. -/
noncomputable def setToL2 (B : Set Ω) (h : H) : Lp ℝ 2 μ :=
  open Classical in
  if hB : MeasurableSet[mΩ] B then ((F.memLp h).indicator hB).toLp (B.indicator (F.j h))
  else 0

theorem setToL2_of_measurableSet {B : Set Ω} (hB : MeasurableSet[mΩ] B) (h : H) :
    F.setToL2 B h = ((F.memLp h).indicator hB).toLp (B.indicator (F.j h)) :=
  dif_pos hB

theorem coeFn_setToL2 {B : Set Ω} (hB : MeasurableSet[mΩ] B) (h : H) :
    (F.setToL2 B h : Ω → ℝ) =ᵐ[μ] B.indicator (F.j h) := by
  rw [F.setToL2_of_measurableSet hB]
  exact MemLp.coeFn_toLp _

theorem setToL2_add (B : Set Ω) (h h' : H) :
    F.setToL2 B (h + h') = F.setToL2 B h + F.setToL2 B h' := by
  by_cases hB : MeasurableSet[mΩ] B
  · refine Lp.ext ?_
    filter_upwards [F.coeFn_setToL2 hB (h + h'), F.coeFn_setToL2 hB h, F.coeFn_setToL2 hB h',
      Lp.coeFn_add (F.setToL2 B h) (F.setToL2 B h'), F.add_ae h h'] with ω h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3]
    by_cases hω : ω ∈ B <;> simp [hω, h5]
  · simp [setToL2, hB]

theorem setToL2_smul (B : Set Ω) (c : ℝ) (h : H) :
    F.setToL2 B (c • h) = c • F.setToL2 B h := by
  by_cases hB : MeasurableSet[mΩ] B
  · refine Lp.ext ?_
    filter_upwards [F.coeFn_setToL2 hB (c • h), F.coeFn_setToL2 hB h,
      Lp.coeFn_smul c (F.setToL2 B h), F.smul_ae c h] with ω h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2]
    by_cases hω : ω ∈ B <;> simp [hω, h4]
  · simp [setToL2, hB]

theorem norm_setToL2_le (B : Set Ω) (h : H) : ‖F.setToL2 B h‖ ≤ Real.sqrt τ * ‖h‖ := by
  by_cases hB : MeasurableSet[mΩ] B
  · rw [F.setToL2_of_measurableSet hB, ← F.norm_toLp h, Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono (F.memLp h).eLpNorm_ne_top (eLpNorm_indicator_le _)
  · simp only [setToL2, hB, dif_neg, not_false_eq_true, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- The continuous linear map `h ↦ 1_B · j h` into `L²`. -/
noncomputable def setOp (B : Set Ω) : H →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := F.setToL2 B
      map_add' := F.setToL2_add B
      map_smul' := F.setToL2_smul B }
    (Real.sqrt τ) (F.norm_setToL2_le B)

theorem setOp_apply (B : Set Ω) (h : H) : F.setOp B h = F.setToL2 B h := rfl

theorem coeFn_setOp {B : Set Ω} (hB : MeasurableSet[mΩ] B) (h : H) :
    (F.setOp B h : Ω → ℝ) =ᵐ[μ] B.indicator (F.j h) :=
  F.coeFn_setToL2 hB h

/-- `B ↦ (h ↦ 1_B · j h)` is additive on disjoint `m`-measurable sets. -/
theorem finMeasAdditive_setOp (hm : m ≤ mΩ) : FinMeasAdditive (μ.trim hm) F.setOp := by
  intro s t hs ht _ _ hst
  ext1 h
  refine Lp.ext ?_
  filter_upwards [F.coeFn_setOp (hm _ (hs.union ht)) h, F.coeFn_setOp (hm _ hs) h,
    F.coeFn_setOp (hm _ ht) h, Lp.coeFn_add (F.setOp s h) (F.setOp t h)] with ω h1 h2 h3 h4
  change (F.setOp (s ∪ t) h : Ω → ℝ) ω = ((F.setOp s h + F.setOp t h : Lp ℝ 2 μ) : Ω → ℝ) ω
  rw [h4, h1, Pi.add_apply, h2, h3, Set.indicator_union_of_disjoint hst]

theorem setOp_eq_zero_of_measure_eq_zero (hm : m ≤ mΩ) (s : Set Ω) (hs : MeasurableSet[m] s)
    (hμs : μ.trim hm s = 0) : F.setOp s = 0 := by
  rw [trim_measurableSet_eq hm hs] at hμs
  ext1 h
  refine Lp.ext ?_
  filter_upwards [F.coeFn_setOp (hm _ hs) h, Lp.coeFn_zero ℝ 2 μ,
    measure_eq_zero_iff_ae_notMem.mp hμs] with ω h1 h2 h3
  change (F.setOp s h : Ω → ℝ) ω = ((0 : Lp ℝ 2 μ) : Ω → ℝ) ω
  rw [h2, h1, Set.indicator_of_notMem h3, Pi.zero_apply]

/-- The Gram identity `⟪1_s · j x, 1_t · j y⟫ = τ μ(s ∩ t) ⟪x, y⟫` for `s, t ∈ m`. -/
theorem inner_setOp_setOp (hm : m ≤ mΩ) {s t : Set Ω} (hs : MeasurableSet[m] s)
    (ht : MeasurableSet[m] t) (x y : H) :
    inner ℝ (F.setOp s x) (F.setOp t y) = τ * ((μ.trim hm).real (s ∩ t) * inner ℝ x y) := by
  rw [setOp_apply, setOp_apply, F.setToL2_of_measurableSet (hm _ hs),
    F.setToL2_of_measurableSet (hm _ ht), inner_toLp_toLp, measureReal_def,
    trim_measurableSet_eq hm (hs.inter ht), ← measureReal_def, mul_left_comm τ,
    ← F.integral_indicator_mul hm (hs.inter ht)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ t <;> simp [h1, h2]

/-- Each `1_s · j x` with `s ∈ m` is orthogonal to the square-integrable `m`-measurable
variables. -/
theorem setOp_mem_orthogonal (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet[m] s) (x : H) :
    F.setOp s x ∈ (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro A hA
  have hAm := mem_lpMeas_iff_aestronglyMeasurable.mp hA
  rw [L2.inner_def]
  calc ∫ ω, inner ℝ ((A : Ω → ℝ) ω) ((F.setOp s x : Ω → ℝ) ω) ∂μ
      = ∫ ω, s.indicator (hAm.mk A) ω * F.j x ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hAm.ae_eq_mk, F.coeFn_setOp (hm _ hs) x] with ω h1 h2
        rw [h1, h2]
        by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    _ = 0 := F.integral_mul_eq_zero hm (hAm.stronglyMeasurable_mk.indicator hs) x

/-- Each `1_s · j x` with `s ∈ m` is `m'`-measurable when `m ≤ m'`. -/
theorem setOp_mem_lpMeas (hm : m ≤ mΩ) (hmm' : m ≤ m') {s : Set Ω} (hs : MeasurableSet[m] s)
    (x : H) : F.setOp s x ∈ @lpMeas Ω ℝ ℝ _ _ _ m' mΩ 2 μ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  refine ⟨s.indicator ((F.aestronglyMeasurable x).mk _),
    (F.aestronglyMeasurable x).stronglyMeasurable_mk.indicator (hmm' s hs), ?_⟩
  filter_upwards [F.coeFn_setOp (hm _ hs) x, (F.aestronglyMeasurable x).ae_eq_mk] with ω h1 h2
  rw [h1]
  by_cases hω : ω ∈ s <;> simp [hω, h2]

/-! #### The increment map on simple integrands -/

variable (hm : m ≤ mΩ)

/-- The increment map `∑ₖ 1_{Bₖ} hₖ ↦ ∑ₖ 1_{Bₖ} · j hₖ` on the `L²` simple functions of the
trimmed measure, as a linear map. -/
noncomputable def simpleOpₗ : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm) →ₗ[ℝ] Lp ℝ 2 μ :=
  setToL2Sₗ (F.setOp_eq_zero_of_measure_eq_zero hm) (F.finMeasAdditive_setOp hm)

variable [CompleteSpace H]

/-- The isometry on simple integrands: `⟪I f, I g⟫ = τ ⟪f, g⟫`. -/
theorem inner_simpleOpₗ (f g : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm)) :
    inner ℝ (F.simpleOpₗ hm f) (F.simpleOpₗ hm g)
      = τ * inner ℝ (f : Lp H 2 (μ.trim hm)) (g : Lp H 2 (μ.trim hm)) :=
  inner_setToL2S (F.setOp_eq_zero_of_measure_eq_zero hm) (F.finMeasAdditive_setOp hm)
    (fun _ _ hs ht _ _ x y => F.inner_setOp_setOp hm hs ht x y) f g

theorem norm_simpleOpₗ_sq (f : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm)) :
    ‖F.simpleOpₗ hm f‖ ^ 2 = τ * ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, F.inner_simpleOpₗ hm, real_inner_self_eq_norm_sq]
  rfl

theorem norm_simpleOpₗ (f : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm)) :
    ‖F.simpleOpₗ hm f‖ = Real.sqrt τ * ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (F.simpleOpₗ hm f)), F.norm_simpleOpₗ_sq,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The increment map on the `L²` simple functions of the trimmed measure. -/
noncomputable def simpleOp : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm) →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous (F.simpleOpₗ hm) (Real.sqrt τ) fun f => (F.norm_simpleOpₗ hm f).le

/-- On `1_s · c` the increment map is `1_s · j c`. -/
theorem simpleOp_indicatorConst {s : Set Ω} (hs : MeasurableSet[m] s) (hμs : μ.trim hm s < ⊤)
    (c : H) :
    F.simpleOp hm (@Lp.simpleFunc.indicatorConst Ω H m _ 2 (μ.trim hm) s hs hμs.ne c)
      = F.setOp s c :=
  setToL2S_indicatorConst (F.setOp_eq_zero_of_measure_eq_zero hm) (F.finMeasAdditive_setOp hm)
    hs hμs c

/-- On simple integrands the increment map scales the energy by `τ`. -/
theorem norm_simpleOp_sq (f : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm)) :
    ‖F.simpleOp hm f‖ ^ 2 = τ * ‖f‖ ^ 2 :=
  F.norm_simpleOpₗ_sq hm f

/-- The increments of simple integrands are orthogonal to `L²(m)`. -/
theorem simpleOp_mem_orthogonal (f : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm)) :
    F.simpleOp hm f ∈ (@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ :=
  setToL2S_mem (F.setOp_eq_zero_of_measure_eq_zero hm) (F.finMeasAdditive_setOp hm) _
    (fun _ hs _ x => F.setOp_mem_orthogonal hm hs x) f

/-- On simple integrands the increments are orthogonal to the `m`-measurable variables. -/
theorem inner_simpleOp_eq_zero (f : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm))
    (A : @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ) : inner ℝ (A : Lp ℝ 2 μ) (F.simpleOp hm f) = 0 :=
  (Submodule.mem_orthogonal _ _).mp (F.simpleOp_mem_orthogonal hm f) A A.2

/-- The increments of simple integrands are `m'`-measurable. -/
theorem simpleOp_mem_lpMeas (hmm' : m ≤ m') (f : @Lp.simpleFunc Ω H m _ 2 (μ.trim hm)) :
    F.simpleOp hm f ∈ @lpMeas Ω ℝ ℝ _ _ _ m' mΩ 2 μ :=
  setToL2S_mem (F.setOp_eq_zero_of_measure_eq_zero hm) (F.finMeasAdditive_setOp hm) _
    (fun _ hs _ x => F.setOp_mem_lpMeas hm hmm' hs x) f

end IsonormalFamily

end APosteriori.OneStep
