/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.LpJointRepresentative
import APosteriori.OneStep.L2IncrementExtension
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Freezing the past in an increment step

Let `j` be an isonormal family independent of the past `m` and `I` its increment step on the
square-integrable `m`-measurable integrands. For an `m`-measurable square-integrable `ξ` and
continuous coefficients `q_i` of linear growth, `i` in a finite set, the vector `(I(q_i(ξ)))_i`
is, conditionally on `m`, distributed as `(j(q_i(x)))_i` at `x = ξ`: on every event `B ∈ m`

`Law_B(ξ, (I(q_i(ξ)))_i) = (Law_B(ξ) ⊗ P) ∘ ((x, ω) ↦ (x, (w_i(x, ω))_i))⁻¹`

for jointly measurable versions `w_i(x, ·)` of `j(q_i(x))`.

## Main statements

* `IsonormalFamily.map_restrict_pi` — a finite vector of variables of the family is independent
  of the past.
* `IsonormalFamily.I_eq_of_eqOn` — locality of the step: where an integrand equals the constant
  `h`, its increment is `j(h)`.
* `IsonormalFamily.map_restrict_freeze` — the freezing identity.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace APosteriori.OneStep

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Limits of test functions -/

section Limits

variable {𝕏 : Type*} [NormedAddCommGroup 𝕏]

/-- Integrals of a bounded continuous function converge along almost sure convergence of the
first variable and `L²` convergence of the coordinates of the second. -/
theorem tendsto_integral_boundedContinuous {ι : Type*} [Finite ι] {ξ : ℕ → Ω → 𝕏} {ξ' : Ω → 𝕏}
    (hξm : ∀ n, AEStronglyMeasurable (ξ n) P) (hξ : ∀ᵐ ω ∂P, Tendsto (ξ · ω) atTop (𝓝 (ξ' ω)))
    {V : ℕ → ι → Lp ℝ 2 P} {V' : ι → Lp ℝ 2 P} (hV : ∀ i, Tendsto (V · i) atTop (𝓝 (V' i)))
    (φ : 𝕏 × (ι → ℝ) →ᵇ ℝ) (B : Set Ω) :
    Tendsto (fun n => ∫ ω in B, φ (ξ n ω, fun i => V n i ω) ∂P) atTop
      (𝓝 (∫ ω in B, φ (ξ' ω, fun i => V' i ω) ∂P)) := by
  haveI := Fintype.ofFinite ι
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hm : ∀ U : ι → Lp ℝ 2 P, AEStronglyMeasurable (fun ω i => U i ω) P := fun U =>
    (aemeasurable_pi_lambda _ fun i =>
      (Lp.aestronglyMeasurable (U i)).aemeasurable).aestronglyMeasurable
  have h0 : Tendsto (fun n => eLpNorm ((fun ω i => V (ns n) i ω) - fun ω i => V' i ω) 2 P)
      atTop (𝓝 0) := by
    have h3 : ∀ i, Tendsto (fun n => eLpNorm (⇑(V (ns n) i) - ⇑(V' i)) 2 P) atTop (𝓝 0) :=
      fun i => (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => V (ns n) i) (V' i)).1
        ((hV i).comp hns)
    have h1 : Tendsto (fun n => ∑ i, eLpNorm (⇑(V (ns n) i) - ⇑(V' i)) 2 P) atTop (𝓝 0) := by
      have h2 := tendsto_finsetSum (Finset.univ : Finset ι) (a := fun _ => (0 : ℝ≥0∞))
        fun i _ => h3 i
      rwa [Finset.sum_const_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun n => ?_
    set f : ι → Ω → ℝ := fun i ω => ‖V (ns n) i ω - V' i ω‖ with hf
    have hfm : ∀ i ∈ Finset.univ, AEStronglyMeasurable (f i) P := fun i _ =>
      ((Lp.aestronglyMeasurable (V (ns n) i)).sub (Lp.aestronglyMeasurable (V' i))).norm
    have h2 : eLpNorm ((fun ω i => V (ns n) i ω) - fun ω i => V' i ω) 2 P
        ≤ eLpNorm (∑ i, f i) 2 P := by
      refine eLpNorm_mono fun ω => ?_
      rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
        Finset.single_le_sum (f := fun i => f i ω)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    refine h2.trans ((eLpNorm_sum_le hfm one_le_two).trans (Finset.sum_le_sum fun i _ => ?_))
    exact (eLpNorm_norm (⇑(V (ns n) i) - ⇑(V' i))).le
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => hm (V (ns n))) (hm V') h0).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun ω => φ.norm_coe_le_norm _) ?_⟩
  · exact (φ.continuous.comp_aestronglyMeasurable
      ((hξm _).prodMk (hm _))).mono_measure Measure.restrict_le_self
  · refine ae_restrict_of_ae ?_
    filter_upwards [hξ, hae] with ω h1 h2
    exact (φ.continuous.tendsto _).comp
      ((h1.comp (hns.comp hms.tendsto_atTop)).prodMk_nhds h2)

/-- A strongly measurable function is a pointwise limit of simple functions bounded by twice its
norm. -/
theorem exists_simpleFunc_tendsto [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    [SecondCountableTopology 𝕏] {Ω' : Type*} [MeasurableSpace Ω'] {ξ : Ω' → 𝕏}
    (hξ : Measurable ξ) :
    ∃ s : ℕ → SimpleFunc Ω' 𝕏, (∀ n ω, ‖s n ω‖ ≤ 2 * ‖ξ ω‖)
      ∧ ∀ ω, Tendsto (s · ω) atTop (𝓝 (ξ ω)) := by
  refine ⟨SimpleFunc.approxOn ξ hξ Set.univ 0 (Set.mem_univ _), fun n ω => ?_, fun ω => ?_⟩
  · rw [two_mul]; exact SimpleFunc.norm_approxOn_zero_le hξ (Set.mem_univ _) ω n
  · exact SimpleFunc.tendsto_approxOn hξ (Set.mem_univ _) (by simp)

/-- Simple approximations of a square-integrable `ξ` along which coefficients of linear growth are
dominated by a square-integrable function. -/
theorem exists_simpleFunc_dominated [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    [SecondCountableTopology 𝕏] {H : Type*} [NormedAddCommGroup H] {ι : Type*} {ξ : Ω → 𝕏}
    (hξ : MemLp ξ 2 P) (hξm : StronglyMeasurable[m] ξ) {q : ι → 𝕏 → H} {K : ℝ}
    (hK : ∀ i x, ‖q i x‖ ≤ K * (1 + ‖x‖)) :
    ∃ (s : ℕ → @SimpleFunc Ω m 𝕏) (g : Ω → ℝ), (∀ ω, Tendsto (fun n => s n ω) atTop (𝓝 (ξ ω)))
      ∧ MemLp g 2 P ∧ ∀ i n ω, ‖q i (s n ω)‖ ≤ g ω := by
  obtain ⟨s, hs, hslim⟩ := @exists_simpleFunc_tendsto 𝕏 _ _ _ _ Ω m ξ hξm.measurable
  refine ⟨s, fun ω => |K| * (1 + 2 * ‖ξ ω‖), hslim,
    ((memLp_const (1 : ℝ)).add (hξ.norm.const_mul 2)).const_mul |K|, fun i n ω => ?_⟩
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK i 0); simpa using this
  refine (hK i _).trans ?_
  rw [abs_of_nonneg hK0]
  exact mul_le_mul_of_nonneg_left (by linarith [hs n ω]) hK0

omit [IsProbabilityMeasure P] in
/-- `L²` convergence of integrands dominated by a square-integrable function. -/
theorem tendsto_toLpMeas {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → Ω → H} {u' : Ω → H} (hu : ∀ n, MemLp (u n) 2 P)
    (hum : ∀ n, StronglyMeasurable[m] (u n)) (hu' : MemLp u' 2 P)
    (hum' : StronglyMeasurable[m] u') {g : Ω → ℝ} (hg : MemLp g 2 P)
    (hle : ∀ n ω, ‖u n ω‖ ≤ g ω) (hlim : ∀ ω, Tendsto (u · ω) atTop (𝓝 (u' ω))) :
    Tendsto (fun n => toLpMeas m (hu n) (hum n)) atTop (𝓝 (toLpMeas m hu' hum')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ n, ‖toLpMeas m (hu n) (hum n) - toLpMeas m hu' hum'‖
      = √(∫ ω, ‖u n ω - u' ω‖ ^ 2 ∂P) := fun n => by
    have h1 := norm_toLpMeas_sq m ((hu n).sub hu') ((hum n).sub hum')
    rw [← toLpMeas_sub, ← Real.sqrt_sq (norm_nonneg _), h1]
    rfl
  simp only [e]
  rw [show (0 : ℝ) = √(∫ _ω, (0 : ℝ) ∂P) by simp]
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  refine tendsto_integral_of_dominated_convergence (fun ω => 4 * g ω ^ 2)
    (fun n => (((hu n).sub hu').aestronglyMeasurable.norm.pow 2))
    (hg.integrable_sq.const_mul 4) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · have h1 := hle n ω
    have h2 : ‖u' ω‖ ≤ g ω := le_of_tendsto' (hlim ω).norm fun n => hle n ω
    have h3 := norm_sub_le (u n ω) (u' ω)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (u n ω - u' ω)]
  · have := ((hlim ω).sub_const (u' ω)).norm.pow 2
    simpa using this

end Limits

/-! ### Finite vectors of an isonormal family -/

namespace IsonormalFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {τ : ℝ} (F : IsonormalFamily P H m m' τ) {ι : Type*}

omit [IsProbabilityMeasure P] in
/-- A linear combination of variables of the family is the variable of the combination. -/
theorem sum_ae_eq [Fintype ι] (t : ι → ℝ) (h : ι → H) :
    (fun ω => ∑ i, t i * F.j (h i) ω) =ᵐ[P] F.j (∑ i, t i • h i) := by
  classical
  have key : ∀ s : Finset ι, (fun ω => ∑ i ∈ s, t i * F.j (h i) ω)
      =ᵐ[P] F.j (∑ i ∈ s, t i • h i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [F.smul_ae 0 0] with ω h
      rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ (0 : H), h]
      simp
    | insert a s ha ih =>
      filter_upwards [ih, F.add_ae (t a • h a) (∑ i ∈ s, t i • h i), F.smul_ae (t a) (h a)]
        with ω h1 h2 h3
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h2, Pi.add_apply, h3, h1]
      rfl
  exact key Finset.univ

omit [IsProbabilityMeasure P] in
theorem aemeasurable_pi [Finite ι] (h : ι → H) : AEMeasurable (fun ω i => F.j (h i) ω) P :=
  aemeasurable_pi_lambda _ fun i => (F.memLp (h i)).aestronglyMeasurable.aemeasurable

/-- A finite vector of variables of an isonormal family is independent of the past. -/
theorem map_restrict_pi [Finite ι] (hm : m ≤ mΩ) (h : ι → H) {B : Set Ω} (hB : MeasurableSet[m] B) :
    (P.restrict B).map (fun ω i => F.j (h i) ω) = P B • P.map (fun ω i => F.j (h i) ω) := by
  classical
  haveI := Fintype.ofFinite ι
  have hae := F.aemeasurable_pi h
  have hae' := hae.mono_measure (Measure.restrict_le_self (s := B))
  haveI : IsFiniteMeasure (P B • P.map fun ω i => F.j (h i) ω) :=
    Measure.smul_finite _ (measure_ne_top P B)
  refine Measure.ext_of_charFunDual (funext fun ℓ => ?_)
  have hc : Continuous fun v : ι → ℝ => Complex.exp (ℓ v * Complex.I) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_smul_measure,
    integral_map hae' hc.aestronglyMeasurable, integral_map hae hc.aestronglyMeasurable]
  set t : ι → ℝ := fun i => ℓ (Pi.single i 1)
  have e1 : ∀ v : ι → ℝ, ℓ v = ∑ i, t i * v i := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (v i) = v i • (Pi.single i 1 : ι → ℝ) by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  have e2 : (fun ω => Complex.exp (ℓ (fun i => F.j (h i) ω) * Complex.I))
      =ᵐ[P] fun ω => Complex.exp (F.j (∑ i, t i • h i) ω * Complex.I) := by
    filter_upwards [F.sum_ae_eq t h] with ω hω
    rw [e1, ← hω]
  rw [integral_congr_ae e2, integral_congr_ae (ae_restrict_of_ae e2)]
  set k := ∑ i, t i • h i
  have hk := F.aestronglyMeasurable k
  have hc' : Continuous fun r : ℝ => Complex.exp (r * Complex.I) := by fun_prop
  have hi : ∀ r : ℝ, ‖Complex.exp (r * Complex.I)‖ ≤ 1 := fun r =>
    (Complex.norm_exp_ofReal_mul_I r).le
  have hkm := (F.memLp k).aestronglyMeasurable
  have hint : Integrable (fun ω => Complex.exp (F.j k ω * Complex.I)) P :=
    (integrable_const (1 : ℝ)).mono' (hc'.comp_aestronglyMeasurable hkm)
      (ae_of_all _ fun ω => hi _)
  have hind : IndepFun (B.indicator fun _ => (1 : ℂ))
      (fun ω => Complex.exp (F.j k ω * Complex.I)) P := by
    have h1 : Indep m (MeasurableSpace.comap (F.j k) inferInstance) P := F.indep k
    refine (indep_of_indep_of_le_right (indep_of_indep_of_le_left h1 ?_) ?_)
    · exact (measurable_const.indicator hB).comap_le
    · rintro _ ⟨A, hA, rfl⟩
      exact ⟨_, hc'.measurable hA, rfl⟩
  have h3 := hind.integral_mul_eq_mul_integral
    ((aestronglyMeasurable_const.indicator (hm B hB))) hint.aestronglyMeasurable
  have e3 : ((B.indicator fun _ => (1 : ℂ)) * fun ω => Complex.exp (F.j k ω * Complex.I))
      = B.indicator fun ω => Complex.exp (F.j k ω * Complex.I) := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [e3, integral_indicator (hm B hB), integral_indicator (hm B hB)] at h3
  rw [h3]
  simp [Measure.real]

variable [CompleteSpace H] (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (hmm' : m ≤ m')

/-- **Locality of the increment step**: on an event of the past where an integrand equals the
constant `h`, its increment is `j(h)`. -/
theorem I_eq_of_eqOn {u : Ω → H} (hu : MemLp u 2 P) (hum : StronglyMeasurable[m] u) {B : Set Ω}
    (hB : MeasurableSet[m] B) (h : H) (he : ∀ ω ∈ B, u ω = h) :
    ∀ᵐ ω ∂P, ω ∈ B → (L2IncrementStep.ofIsonormal F hm hm' hmm').I (toLpMeas m hu hum) ω
      = F.j h ω := by
  have e : indicatorLpMeas hm hB (toLpMeas m hu hum)
      = ⟨indicatorConstLp 2 (hm B hB) (measure_ne_top P B) h,
        mem_lpMeas_indicatorConstLp hm hB (measure_ne_top P B)⟩ := by
    refine Subtype.ext (Lp.ext ?_)
    rw [coe_indicatorLpMeas]
    filter_upwards [coeFn_indicatorL2 (hm B hB) (hu.toLp u), hu.coeFn_toLp,
      @indicatorConstLp_coeFn _ _ _ 2 P _ B (hm B hB) (measure_ne_top P B) h] with ω h1 h2 h3
    rw [coe_toLpMeas, h1, h3]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, h2, he ω hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have h1 := L2IncrementStep.ofIsonormal_I_indicatorLpMeas F hm hm' hmm' hB (toLpMeas m hu hum)
  rw [e] at h1
  filter_upwards [L2IncrementStep.coeFn_ofIsonormal_I_indicatorConstLp F hm hm' hmm' hB
    (measure_ne_top P B) h, coeFn_indicatorL2 (hm B hB)
      ((L2IncrementStep.ofIsonormal F hm hm' hmm').I (toLpMeas m hu hum))] with ω h2 h3 hω
  rw [h1, h3, Set.indicator_of_mem hω, Set.indicator_of_mem hω] at h2
  exact h2

/-- The increment of a deterministic integrand `h` is `j(h)`. -/
theorem I_const (h : H) :
    ((L2IncrementStep.ofIsonormal F hm hm' hmm').I
      (toLpMeas m (memLp_const h) stronglyMeasurable_const) : Ω → ℝ) =ᵐ[P] F.j h := by
  filter_upwards [F.I_eq_of_eqOn hm hm' hmm' (memLp_const h) stronglyMeasurable_const
    MeasurableSet.univ h fun _ _ => rfl] with ω hω
  exact hω (Set.mem_univ ω)

variable {𝕏 : Type*} [NormedAddCommGroup 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
  [SecondCountableTopology 𝕏]

omit [MeasurableSpace 𝕏] [BorelSpace 𝕏] [SecondCountableTopology 𝕏] in
include hm hm' hmm' in
/-- The expectation of a test function of `x` and `(j(q_i(x)))_i` is continuous in `x`. -/
theorem continuous_integral_test [Finite ι] (φ : 𝕏 × (ι → ℝ) →ᵇ ℝ) {q : ι → 𝕏 → H}
    (hq : ∀ i, Continuous (q i)) :
    Continuous fun x => ∫ ω, φ (x, fun i => F.j (q i x) ω) ∂P := by
  set S := L2IncrementStep.ofIsonormal F hm hm' hmm'
  have h : ∀ x, ∫ ω, φ (x, fun i => F.j (q i x) ω) ∂P = ∫ ω in Set.univ, φ (x, fun i => S.I
      (toLpMeas m (memLp_const (q i x)) stronglyMeasurable_const) ω) ∂P := fun x => by
    rw [Measure.restrict_univ]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i => F.I_const hm hm' hmm' (q i x)] with ω h
    simp only [S, h]
  refine continuous_iff_seqContinuous.2 fun x x' hx => ?_
  simp only [Function.comp_def, h]
  refine tendsto_integral_boundedContinuous (fun n => aestronglyMeasurable_const)
    (ae_of_all _ fun _ => hx) (fun i => (S.I.continuous.tendsto _).comp ?_) φ _
  obtain ⟨C, hC⟩ := (((hq i).tendsto x').comp hx).norm.bddAbove_range
  exact tendsto_toLpMeas (fun n => memLp_const _) (fun n => stronglyMeasurable_const) _ _
    (memLp_const C) (fun n ω => hC ⟨n, rfl⟩) fun ω => ((hq i).tendsto x').comp hx

omit [MeasurableSpace 𝕏] [BorelSpace 𝕏] [SecondCountableTopology 𝕏] in
/-- The freezing identity for simple functions of the past and a test function. -/
theorem setIntegral_simpleFunc [Finite ι] (φ : 𝕏 × (ι → ℝ) →ᵇ ℝ) (q : ι → 𝕏 → H)
    (s : @SimpleFunc Ω m 𝕏)
    (hu : ∀ i, MemLp (fun ω => q i (s ω)) 2 P)
    (hum : ∀ i, StronglyMeasurable[m] fun ω => q i (s ω)) {B : Set Ω}
    (hB : MeasurableSet[m] B) :
    ∫ ω in B, φ (s ω, fun i =>
        (L2IncrementStep.ofIsonormal F hm hm' hmm').I (toLpMeas m (hu i) (hum i)) ω) ∂P
      = ∫ ω in B, (∫ ω', φ (s ω, fun i => F.j (q i (s ω)) ω') ∂P) ∂P := by
  classical
  set S := L2IncrementStep.ofIsonormal F hm hm' hmm'
  have hfin := @SimpleFunc.finite_range Ω 𝕏 m s
  set R := hfin.toFinset
  have hBx : ∀ x, MeasurableSet[m] (B ∩ s ⁻¹' {x}) := fun x =>
    hB.inter (@SimpleFunc.measurableSet_fiber Ω 𝕏 m s x)
  have hU : B = ⋃ x ∈ R, B ∩ s ⁻¹' {x} := by
    ext ω
    simp [R]
  have hd : (R : Set 𝕏).PairwiseDisjoint fun x => B ∩ s ⁻¹' {x} := fun x _ y _ hxy =>
    Set.disjoint_left.2 fun ω h1 h2 => hxy (h1.2.symm.trans h2.2)
  have hVm : ∀ V : ι → Ω → ℝ, (∀ i, AEStronglyMeasurable (V i) P) →
      AEStronglyMeasurable (fun ω i => V i ω) P := fun V hV =>
    (aemeasurable_pi_lambda _ fun i => (hV i).aemeasurable).aestronglyMeasurable
  have hsm : StronglyMeasurable (s : Ω → 𝕏) :=
    (@SimpleFunc.stronglyMeasurable _ _ m _ s).mono hm
  have hi1 : Integrable (fun ω => φ (s ω, fun i => S.I (toLpMeas m (hu i) (hum i)) ω)) P :=
    (integrable_const ‖φ‖).mono' (φ.continuous.comp_aestronglyMeasurable
      (hsm.aestronglyMeasurable.prodMk (hVm _ fun i => Lp.aestronglyMeasurable _)))
      (ae_of_all _ fun _ => φ.norm_coe_le_norm _)
  have hi2 : Integrable (fun ω => ∫ ω', φ (s ω, fun i => F.j (q i (s ω)) ω') ∂P) P := by
    refine (integrable_const ‖φ‖).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (((@SimpleFunc.stronglyMeasurable _ _ m _
        (@SimpleFunc.map _ _ _ m (fun x => ∫ ω', φ (x, fun i => F.j (q i x) ω') ∂P) s)).mono
          hm)).aestronglyMeasurable
    · refine (norm_integral_le_of_norm_le_const (C := ‖φ‖)
        (ae_of_all _ fun _ => φ.norm_coe_le_norm _)).trans (by simp)
  rw [hU, integral_biUnion_finset _ (fun x _ => hm _ (hBx x)) hd fun x _ => hi1.integrableOn,
    integral_biUnion_finset _ (fun x _ => hm _ (hBx x)) hd fun x _ => hi2.integrableOn]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : ∫ ω in B ∩ s ⁻¹' {x}, (∫ ω', φ (s ω, fun i => F.j (q i (s ω)) ω') ∂P) ∂P
      = P.real (B ∩ s ⁻¹' {x}) * ∫ ω', φ (x, fun i => F.j (q i x) ω') ∂P := by
    rw [setIntegral_congr_fun (hm _ (hBx x))
      (g := fun _ => ∫ ω', φ (x, fun i => F.j (q i x) ω') ∂P) (fun ω hω => by
        simp only [show s ω = x from hω.2]), setIntegral_const, smul_eq_mul]
  have e2 : ∫ ω in B ∩ s ⁻¹' {x}, φ (s ω, fun i => S.I (toLpMeas m (hu i) (hum i)) ω) ∂P
      = ∫ ω in B ∩ s ⁻¹' {x}, φ (x, fun i => F.j (q i x) ω) ∂P := by
    refine setIntegral_congr_ae (hm _ (hBx x)) ?_
    filter_upwards [ae_all_iff.2 fun i => F.I_eq_of_eqOn hm hm' hmm' (hu i) (hum i) (hBx x)
      (q i x) fun ω hω => by rw [show s ω = x from hω.2]] with ω h1 hω
    rw [show s ω = x from hω.2]
    congr 2
    exact funext fun i => h1 i hω
  have hc : Continuous fun v : ι → ℝ => φ (x, v) := by fun_prop
  have hae := F.aemeasurable_pi fun i => q i x
  rw [e1, e2, ← integral_map (f := fun v : ι → ℝ => φ (x, v))
    (hae.mono_measure Measure.restrict_le_self) hc.aestronglyMeasurable,
    F.map_restrict_pi hm _ (hBx x), integral_smul_measure,
    integral_map hae hc.aestronglyMeasurable]
  rfl

/-- The freezing identity for a test function. -/
theorem setIntegral_freeze_test [Finite ι] (φ : 𝕏 × (ι → ℝ) →ᵇ ℝ) {ξ : Ω → 𝕏} (hξ : MemLp ξ 2 P)
    (hξm : StronglyMeasurable[m] ξ) {q : ι → 𝕏 → H} (hq : ∀ i, Continuous (q i)) {K : ℝ}
    (hK : ∀ i x, ‖q i x‖ ≤ K * (1 + ‖x‖)) (hu : ∀ i, MemLp (fun ω => q i (ξ ω)) 2 P)
    (hum : ∀ i, StronglyMeasurable[m] fun ω => q i (ξ ω)) {B : Set Ω}
    (hB : MeasurableSet[m] B) :
    ∫ ω in B, φ (ξ ω, fun i =>
        (L2IncrementStep.ofIsonormal F hm hm' hmm').I (toLpMeas m (hu i) (hum i)) ω) ∂P
      = ∫ ω in B, (∫ ω', φ (ξ ω, fun i => F.j (q i (ξ ω)) ω') ∂P) ∂P := by
  set S := L2IncrementStep.ofIsonormal F hm hm' hmm'
  set Φ : 𝕏 → ℝ := fun x => ∫ ω', φ (x, fun i => F.j (q i x) ω') ∂P
  have hΦc : Continuous Φ := F.continuous_integral_test hm hm' hmm' φ hq
  have hΦb : ∀ x, ‖Φ x‖ ≤ ‖φ‖ := fun x => (norm_integral_le_of_norm_le_const (C := ‖φ‖)
    (ae_of_all _ fun _ => φ.norm_coe_le_norm _)).trans (by simp)
  obtain ⟨s, g, hslim, hg, hsle⟩ := exists_simpleFunc_dominated hξ hξm hK
  have hsm : ∀ n, StronglyMeasurable[m] (s n : Ω → 𝕏) := fun n =>
    @SimpleFunc.stronglyMeasurable _ _ m _ (s n)
  have hsum : ∀ i n, StronglyMeasurable[m] fun ω => q i (s n ω) := fun i n =>
    (hq i).comp_stronglyMeasurable (hsm n)
  have hsu : ∀ i n, MemLp (fun ω => q i (s n ω)) 2 P := fun i n =>
    hg.mono' ((hsum i n).mono hm).aestronglyMeasurable (ae_of_all _ fun ω => hsle i n ω)
  have h3 : ∀ n, ∫ ω in B, φ (s n ω, fun i => S.I (toLpMeas m (hsu i n) (hsum i n)) ω) ∂P
      = ∫ ω in B, Φ (s n ω) ∂P := fun n =>
    F.setIntegral_simpleFunc hm hm' hmm' φ q (s n) (fun i => hsu i n) (fun i => hsum i n) hB
  change _ = ∫ ω in B, Φ (ξ ω) ∂P
  clear_value S Φ
  have h1 := tendsto_integral_boundedContinuous (P := P) (ξ := fun n => s n) (ξ' := ξ)
    (fun n => ((hsm n).mono hm).aestronglyMeasurable) (ae_of_all _ hslim)
    (V := fun n i => S.I (toLpMeas m (hsu i n) (hsum i n)))
    (V' := fun i => S.I (toLpMeas m (hu i) (hum i)))
    (fun i => (S.I.continuous.tendsto _).comp (tendsto_toLpMeas (fun n => hsu i n)
      (fun n => hsum i n) _ _ hg (fun n ω => hsle i n ω)
      fun ω => ((hq i).tendsto _).comp (hslim ω))) φ B
  have h2 : Tendsto (fun n => ∫ ω in B, Φ (s n ω) ∂P) atTop (𝓝 (∫ ω in B, Φ (ξ ω) ∂P)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun n => (hΦc.comp_stronglyMeasurable ((hsm n).mono hm)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => hΦb _)
      (ae_of_all _ fun ω => (hΦc.tendsto _).comp (hslim ω))
  exact tendsto_nhds_unique h1 (h2.congr fun n => (h3 n).symm)

/-- **Freezing the past.** For an `m`-measurable square-integrable `ξ`, continuous coefficients
`q_i` of linear growth and jointly measurable versions `w_i(x, ·)` of `j(q_i(x))`, the joint law of
`ξ` and `(I(q_i(ξ)))_i` on an event of the past is the image of `Law(ξ) ⊗ P` under
`(x, ω) ↦ (x, (w_i(x, ω))_i)`. -/
theorem map_restrict_freeze [Finite ι] {ξ : Ω → 𝕏} (hξ : MemLp ξ 2 P)
    (hξm : StronglyMeasurable[m] ξ) {q : ι → 𝕏 → H} (hq : ∀ i, Continuous (q i))
    {K : ℝ} (hK : ∀ i x, ‖q i x‖ ≤ K * (1 + ‖x‖)) (hu : ∀ i, MemLp (fun ω => q i (ξ ω)) 2 P)
    (hum : ∀ i, StronglyMeasurable[m] fun ω => q i (ξ ω)) {w : ι → 𝕏 → Ω → ℝ}
    (hw : ∀ i, Measurable (Function.uncurry (w i))) (hwj : ∀ i x, w i x =ᵐ[P] F.j (q i x))
    {B : Set Ω} (hB : MeasurableSet[m] B) :
    (P.restrict B).map (fun ω => (ξ ω, fun i =>
        (L2IncrementStep.ofIsonormal F hm hm' hmm').I (toLpMeas m (hu i) (hum i)) ω))
      = (((P.restrict B).map ξ).prod P).map fun p => (p.1, fun i => w i p.1 p.2) := by
  set S := L2IncrementStep.ofIsonormal F hm hm' hmm'
  have hξ' : Measurable ξ := (hξm.mono hm).measurable
  have hwm : Measurable fun p : 𝕏 × Ω => (p.1, fun i => w i p.1 p.2) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun i => hw i)
  have hIm : AEMeasurable (fun ω => (ξ ω, fun i => S.I (toLpMeas m (hu i) (hum i)) ω))
      (P.restrict B) := (hξ'.aemeasurable.prodMk (aemeasurable_pi_lambda _ fun i =>
        (Lp.aestronglyMeasurable _).aemeasurable)).mono_measure Measure.restrict_le_self
  haveI : IsFiniteMeasure ((P.restrict B).map ξ) := inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map hIm φ.continuous.aestronglyMeasurable,
    integral_map hwm.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_prod (fun p : 𝕏 × Ω => φ (p.1, fun i => w i p.1 p.2))
      ((integrable_const ‖φ‖).mono'
      (φ.continuous.measurable.comp hwm).aestronglyMeasurable
      (ae_of_all _ fun _ => φ.norm_coe_le_norm _))]
  set Φ : 𝕏 → ℝ := fun x => ∫ ω', φ (x, fun i => w i x ω') ∂P with hΦ
  have hΦj : ∀ x, Φ x = ∫ ω', φ (x, fun i => F.j (q i x) ω') ∂P := fun x => by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i => hwj i x] with ω h
    simp only [h]
  have hΦc : Continuous Φ := by
    simp only [funext hΦj]
    exact F.continuous_integral_test hm hm' hmm' φ hq
  rw [integral_map (hξ'.aemeasurable) hΦc.aestronglyMeasurable]
  simp only [hΦj]
  exact (F.setIntegral_freeze_test hm hm' hmm' φ hξ hξm hq hK hu hum hB)

include hm hm' hmm' in
/-- Jointly measurable versions of `j(q(x))` for a continuous coefficient `q`. -/
theorem exists_measurable_version {q : 𝕏 → H} (hq : Continuous q) :
    ∃ w : 𝕏 → Ω → ℝ, Measurable (Function.uncurry w) ∧ ∀ x, w x =ᵐ[P] F.j (q x) := by
  set S := L2IncrementStep.ofIsonormal F hm hm' hmm'
  have hc : Continuous fun x => S.I
      (toLpMeas m (memLp_const (μ := P) (p := 2) (q x)) stronglyMeasurable_const) := by
    refine S.I.continuous.comp (continuous_iff_seqContinuous.2 fun x x' hx => ?_)
    obtain ⟨C, hC⟩ := ((hq.tendsto x').comp hx).norm.bddAbove_range
    exact tendsto_toLpMeas (fun n => memLp_const _) (fun n => stronglyMeasurable_const) _ _
      (memLp_const C) (fun n ω => hC ⟨n, rfl⟩) fun ω => (hq.tendsto x').comp hx
  refine ⟨lpRep hc.stronglyMeasurable, measurable_uncurry_lpRep _, fun x => ?_⟩
  exact (lpRep_ae_eq hc.stronglyMeasurable x).trans (F.I_const hm hm' hmm' (q x))

end IsonormalFamily

end APosteriori.OneStep
