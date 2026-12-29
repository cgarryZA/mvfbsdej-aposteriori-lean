/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.CellIncrement
import APosteriori.HGridResidualPaths
import APosteriori.HVecNodeState

/-!
# The noise of a cell with integrands of the past

For a square-integrable `ℱ_i`-measurable `ξ` and continuous functions `q` of linear growth with
values in the integrand space, expectations of functions of `ξ` and the increments of `q(ξ)` over
the cell `i` are computed by freezing `ξ`: on an event of the past they are the expectations of the
functions of `x` and the increments of the deterministic integrand `q(x)`, integrated over `x = ξ`.

## Main definitions

* `vecIncrFun` — the vector increment `(I_i(U_a))_a` of an integrand with values in
  `ℝ^{ι × d} ⊕₂ L²(ν; ℝ^ι)`.

## Main statements

* `setIntegral_step` — the freezing identity for the forward noise, the backward noise and one
  scalar increment.
* `coeFn_step_I_indicatorConstLp` — the increment of `1_B h` is `1_B I(h)`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System

/-! ### Vector increments -/

section Vector

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [MeasurableSpace E]
  {ν : Measure E} {N d : ℕ} {ι : Type*} [Fintype ι]
  (𝒟 : HGridDrivers P N (LevyL2Integrand d ν)) (i : Fin N)

/-- The vector increment `(I_i(U_a))_a` over the cell `i` of an integrand with values in
`ℝ^{ι × d} ⊕₂ L²(ν; ℝ^ι)`. -/
noncomputable def vecIncrFun
    (U : Ω → WithLp 2 (EuclideanSpace ℝ (ι × Fin d) × Lp (EuclideanSpace ℝ ι) 2 ν)) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  toLp 2 fun a => 𝒟.incr i (fun ω' => integrandCoordEquiv ν ι (Fin d) (U ω') a) ω

variable {𝒟 i} {U : Ω → WithLp 2 (EuclideanSpace ℝ (ι × Fin d) × Lp (EuclideanSpace ℝ ι) 2 ν)}
  (hU : MemLp U 2 P) (hUm : StronglyMeasurable[𝒟.ℱ i.castSucc] U)

theorem continuous_integrandCoord (a : ι) : Continuous fun w : WithLp 2
    (EuclideanSpace ℝ (ι × Fin d) × Lp (EuclideanSpace ℝ ι) 2 ν) =>
      integrandCoordEquiv ν ι (Fin d) w a :=
  (PiLp.continuous_apply 2 _ a).comp (integrandCoordEquiv ν ι (Fin d)).continuous

theorem norm_integrandCoord_le (a : ι)
    (w : WithLp 2 (EuclideanSpace ℝ (ι × Fin d) × Lp (EuclideanSpace ℝ ι) 2 ν)) :
    ‖integrandCoordEquiv ν ι (Fin d) w a‖ ≤ ‖w‖ :=
  (PiLp.norm_apply_le _ a).trans (LinearIsometryEquiv.norm_map _ _).le

include hU in
theorem memLp_integrandCoord (a : ι) :
    MemLp (fun ω => integrandCoordEquiv ν ι (Fin d) (U ω) a) 2 P :=
  hU.of_le ((continuous_integrandCoord a).comp_aestronglyMeasurable hU.1)
    (ae_of_all _ fun _ => norm_integrandCoord_le a _)

include hUm in
theorem stronglyMeasurable_integrandCoord (a : ι) :
    StronglyMeasurable[𝒟.ℱ i.castSucc] fun ω => integrandCoordEquiv ν ι (Fin d) (U ω) a :=
  (continuous_integrandCoord a).comp_stronglyMeasurable hUm

include hU hUm in
theorem memLp_vecIncrFun : MemLp (vecIncrFun 𝒟 i U) 2 P :=
  memLp_piLp_iff.2 fun a => by
    simp only [vecIncrFun]
    rw [𝒟.incr_eq i (memLp_integrandCoord hU a) (stronglyMeasurable_integrandCoord hUm a)]
    exact (𝒟.step i).memLp_incrFun _

include hU hUm in
theorem stronglyMeasurable_vecIncrFun : StronglyMeasurable[𝒟.ℱ i.succ] (vecIncrFun 𝒟 i U) :=
  stronglyMeasurable_toLp_pi fun a => by
    rw [𝒟.incr_eq i (memLp_integrandCoord hU a) (stronglyMeasurable_integrandCoord hUm a)]
    exact (𝒟.step i).stronglyMeasurable_incrFun _

end Vector

/-! ### Freezing on a cell -/

section Levy

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N) {n m : ℕ}

/-- **Freezing the past on a cell**, for finitely many scalar increments. -/
theorem setIntegral_incr_freeze {ι : Type*} [Finite ι] {𝕏 : Type*} [NormedAddCommGroup 𝕏]
    [MeasurableSpace 𝕏] [BorelSpace 𝕏] [SecondCountableTopology 𝕏] {ξ : Ω → 𝕏}
    (hξ : MemLp ξ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] ξ)
    {q : ι → 𝕏 → LevyL2Integrand d ν} (hq : ∀ j, Continuous (q j)) {K : ℝ}
    (hK : ∀ j x, ‖q j x‖ ≤ K * (1 + ‖x‖)) (hu : ∀ j, MemLp (fun ω => q j (ξ ω)) 2 P)
    {φ : 𝕏 × (ι → ℝ) → ℝ} (hφ : Measurable φ)
    (hi : Integrable (fun ω => φ (ξ ω, fun j =>
      (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun ω' => q j (ξ ω')) ω)) P)
    {B : Set Ω}
    (hB : MeasurableSet[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] B) :
    IntegrableOn (fun ω => ∫ ω', φ (ξ ω, fun j =>
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (q j (ξ ω)) ω') ∂P) B P ∧
    ∫ ω in B, φ (ξ ω, fun j =>
        (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun ω' => q j (ξ ω')) ω) ∂P
      = ∫ ω in B, (∫ ω', φ (ξ ω, fun j =>
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (q j (ξ ω)) ω') ∂P) ∂P := by
  haveI := Fintype.ofFinite ι
  obtain ⟨F, hF, hI⟩ := exists_isonormal_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i
  have hm := (enlJoint 𝒢₀ D h𝒢₀).le (gridNode τ i)
  have hm' := (enlJoint 𝒢₀ D h𝒢₀).le (gridNode τ (i + 1))
  have hmm' := (enlJoint 𝒢₀ D h𝒢₀).mono (gridNode_lt_succ hτ i).le
  have hum : ∀ j, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] fun ω => q j (ξ ω) :=
    fun j => (hq j).comp_stronglyMeasurable hξm
  choose w hw hwj using fun j => F.exists_measurable_version hm hm' hmm' (hq j)
  have key := F.map_restrict_freeze hm hm' hmm' hξ hξm hq hK hu hum hw hwj hB
  have e1 : ∀ᵐ ω ∂P, ∀ j, (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i
      (fun ω' => q j (ξ ω')) ω
        = (L2IncrementStep.ofIsonormal F hm hm' hmm').I (toLpMeas _ (hu j) (hum j)) ω :=
    ae_all_iff.2 fun j => by
      rw [HGridDrivers.incr_eq _ i (hu j) (hum j)]
      have h1 := ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).coeFn_I_ae_eq_incrFun
        (toLpMeas _ (hu j) (hum j))
      rw [hI] at h1
      exact h1.symm
  have e2 : ∀ x, ∀ᵐ ω ∂P, ∀ j, w j x ω
      = ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (q j x) ω := fun x =>
    ae_all_iff.2 fun j => ((hwj j x).trans (EventuallyEq.of_eq (hF _))).trans
      (coeFn_constIncr_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i (q j x)).symm
  set V : Ω → 𝕏 × (ι → ℝ) := fun ω => (ξ ω, fun j =>
    (L2IncrementStep.ofIsonormal F hm hm' hmm').I (toLpMeas _ (hu j) (hum j)) ω) with hV
  have hVm : AEMeasurable V P := (hξ.1.aemeasurable).prodMk
    (aemeasurable_pi_lambda _ fun j => (Lp.aestronglyMeasurable _).aemeasurable)
  have hW : Measurable fun p : 𝕏 × Ω => (p.1, fun j => w j p.1 p.2) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun j => hw j)
  have hiV : Integrable (fun ω => φ (V ω)) (P.restrict B) :=
    (hi.congr (by filter_upwards [e1] with ω h; simp only [hV, h])).restrict
  have hξr : AEMeasurable ξ (P.restrict B) :=
    hξ.1.aemeasurable.mono_measure Measure.restrict_le_self
  have hip : Integrable (fun p : 𝕏 × Ω => φ (p.1, fun j => w j p.1 p.2))
      (((P.restrict B).map ξ).prod P) := by
    have h1 : Integrable φ ((P.restrict B).map V) :=
      (integrable_map_measure hφ.aestronglyMeasurable
        (hVm.mono_measure Measure.restrict_le_self)).2 hiV
    rw [key] at h1
    exact (integrable_map_measure hφ.aestronglyMeasurable hW.aemeasurable).1 h1
  have e3 : ∀ x, ∫ ω', φ (x, fun j => w j x ω') ∂P = ∫ ω', φ (x, fun j =>
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (q j x) ω') ∂P := fun x => by
    refine integral_congr_ae ?_
    filter_upwards [e2 x] with ω' h
    simp only [h]
  refine ⟨(((integrable_map_measure hip.integral_prod_left.1 hξr).1 hip.integral_prod_left).congr
    (ae_of_all _ fun ω => e3 (ξ ω))), ?_⟩
  calc ∫ ω in B, φ (ξ ω, fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i
        (fun ω' => q j (ξ ω')) ω) ∂P
      = ∫ ω in B, φ (V ω) ∂P := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [e1] with ω h
        simp only [hV, h]
    _ = ∫ p, φ (p.1, fun j => w j p.1 p.2) ∂((P.restrict B).map ξ).prod P := by
        rw [← integral_map (hVm.mono_measure Measure.restrict_le_self) hφ.aestronglyMeasurable, key,
          integral_map hW.aemeasurable hφ.aestronglyMeasurable]
    _ = ∫ x, (∫ ω', φ (x, fun j => w j x ω') ∂P) ∂(P.restrict B).map ξ := integral_prod _ hip
    _ = ∫ ω in B, (∫ ω', φ (ξ ω, fun j => w j (ξ ω) ω') ∂P) ∂P :=
        integral_map hξr hip.integral_prod_left.1
    _ = _ := integral_congr_ae (ae_of_all _ fun ω => e3 (ξ ω))

/-- **The freezing identity for one step**: the forward noise with the integrand `a(ξ)`, the
backward noise with the integrand `k(ξ)` and the increment of a constant `h`. -/
theorem setIntegral_step {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemLp ξ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] ξ)
    {a : EuclideanSpace ℝ (Fin n) →
      WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν)}
    {k : EuclideanSpace ℝ (Fin n) →
      WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)}
    (ha : Continuous a) (hk : Continuous k) {K : ℝ} (haK : ∀ x, ‖a x‖ ≤ K * (1 + ‖x‖))
    (hkK : ∀ x, ‖k x‖ ≤ K * (1 + ‖x‖)) (hau : MemLp (fun ω => a (ξ ω)) 2 P)
    (hku : MemLp (fun ω => k (ξ ω)) 2 P) (h : LevyL2Integrand d ν)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (hΦ : Measurable Φ)
    (hi : Integrable (fun ω => Φ (ξ ω,
      vecIncrFun (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i (fun ω => a (ξ ω)) ω,
      vecIncrFun (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i (fun ω => k (ξ ω)) ω,
      (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun _ => h) ω)) P) {B : Set Ω}
    (hB : MeasurableSet[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] B) :
    IntegrableOn (fun ω => ∫ ω', Φ (ξ ω,
        vecIncr (Fin n) ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (a (ξ ω)) ω',
        vecIncr (Fin m) ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (k (ξ ω)) ω',
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h ω') ∂P) B P ∧
    ∫ ω in B, Φ (ξ ω,
        vecIncrFun (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i (fun ω => a (ξ ω)) ω,
        vecIncrFun (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) i (fun ω => k (ξ ω)) ω,
        (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun _ => h) ω) ∂P
      = ∫ ω in B, (∫ ω', Φ (ξ ω,
        vecIncr (Fin n) ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (a (ξ ω)) ω',
        vecIncr (Fin m) ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (k (ξ ω)) ω',
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h ω') ∂P) ∂P := by
  set q : Fin n ⊕ Fin m ⊕ Unit → EuclideanSpace ℝ (Fin n) → LevyL2Integrand d ν := fun j x =>
    Sum.elim (fun c => integrandCoordEquiv ν (Fin n) (Fin d) (a x) c)
      (Sum.elim (fun c => integrandCoordEquiv ν (Fin m) (Fin d) (k x) c) fun _ => h) j with hq
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (haK 0)
    simpa using this
  have hqc : ∀ j, Continuous (q j) := by
    rintro (c | c | c)
    · exact (continuous_integrandCoord c).comp ha
    · exact (continuous_integrandCoord c).comp hk
    · exact continuous_const
  have hqK : ∀ j x, ‖q j x‖ ≤ (K + ‖h‖) * (1 + ‖x‖) := by
    rintro (c | c | c) x
    · refine ((norm_integrandCoord_le c _).trans (haK x)).trans ?_
      gcongr; linarith [norm_nonneg h]
    · refine ((norm_integrandCoord_le c _).trans (hkK x)).trans ?_
      gcongr; linarith [norm_nonneg h]
    · change ‖h‖ ≤ _
      nlinarith [norm_nonneg h, norm_nonneg x, mul_nonneg hK0 (norm_nonneg x),
        mul_nonneg (norm_nonneg h) (norm_nonneg x)]
  have hqu : ∀ j, MemLp (fun ω => q j (ξ ω)) 2 P := by
    rintro (c | c | c)
    · exact memLp_integrandCoord hau c
    · exact memLp_integrandCoord hku c
    · exact memLp_const h
  have hφ : Measurable fun p : EuclideanSpace ℝ (Fin n) × (Fin n ⊕ Fin m ⊕ Unit → ℝ) =>
      Φ (p.1, toLp 2 fun c => p.2 (.inl c), toLp 2 fun c => p.2 (.inr (.inl c)),
        p.2 (.inr (.inr ()))) := by
    refine hΦ.comp (measurable_fst.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)))
    · exact (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_lambda _ fun c => (measurable_pi_apply _).comp measurable_snd)
    · exact (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_lambda _ fun c => (measurable_pi_apply _).comp measurable_snd)
    · exact (measurable_pi_apply _).comp measurable_snd
  have e3 : ∀ x, ∫ ω', Φ (x, toLp 2 fun c => ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step
        i).constIncr (q (.inl c) x) ω', toLp 2 fun c => ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ
        N).step i).constIncr (q (.inr (.inl c)) x) ω',
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (q (.inr (.inr ())) x) ω') ∂P
      = ∫ ω', Φ (x,
        vecIncr (Fin n) ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (a x) ω',
        vecIncr (Fin m) ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (k x) ω',
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h ω') ∂P := fun x => by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_vecIncr ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr
      (a x), coeFn_vecIncr ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr
      (k x)] with ω' h1 h2
    have e1 : (toLp 2 fun c => ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr
        (q (.inl c) x) ω') = vecIncr (Fin n)
          ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (a x) ω' :=
      PiLp.ext fun c => (h1 c).symm
    have e2 : (toLp 2 fun c => ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr
        (q (.inr (.inl c)) x) ω') = vecIncr (Fin m)
          ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr (k x) ω' :=
      PiLp.ext fun c => (h2 c).symm
    rw [e1, e2]
    rfl
  obtain ⟨h1, h2⟩ := setIntegral_incr_freeze 𝒢₀ D h𝒢₀ hind₀ hτ i hξ hξm hqc hqK hqu hφ hi hB
  exact ⟨h1.congr (ae_of_all _ fun ω => e3 (ξ ω)),
    h2.trans (integral_congr_ae (ae_of_all _ fun ω => e3 (ξ ω)))⟩

/-- The increment of a constant integrand. -/
theorem incr_const (h : LevyL2Integrand d ν) :
    (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr i (fun _ => h)
      =ᵐ[P] ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h := by
  rw [HGridDrivers.incr_eq _ i (memLp_const h) stronglyMeasurable_const]
  exact (L2IncrementStep.coeFn_I_ae_eq_incrFun _ _).symm

/-- The increment of `1_B h` for an event `B` of the past is `1_B I(h)`. -/
theorem coeFn_step_I_indicatorConstLp {B : Set Ω}
    (hB : MeasurableSet[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc] B)
    (hB' : P B ≠ ⊤) (h : LevyL2Integrand d ν) :
    (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).I
      ⟨indicatorConstLp 2 ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _ B hB) hB' h,
        mem_lpMeas_indicatorConstLp ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _) hB
          hB'⟩ : Ω → ℝ)
      =ᵐ[P] B.indicator (((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr h) := by
  obtain ⟨F, hF, hI⟩ := exists_isonormal_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i
  have h1 := L2IncrementStep.coeFn_ofIsonormal_I_indicatorConstLp F
    ((enlJoint 𝒢₀ D h𝒢₀).le (gridNode τ i)) ((enlJoint 𝒢₀ D h𝒢₀).le (gridNode τ (i + 1)))
    ((enlJoint 𝒢₀ D h𝒢₀).mono (gridNode_lt_succ hτ i).le) hB hB' h
  rw [← hI] at h1
  refine h1.trans ?_
  filter_upwards [coeFn_constIncr_levyStep 𝒢₀ D h𝒢₀ hind₀ hτ i h] with ω h2
  simp only [Set.indicator, h2, hF]

end Levy

end APosteriori.OneStep
