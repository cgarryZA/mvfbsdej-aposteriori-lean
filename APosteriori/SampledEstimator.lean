/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SampledResidualBound

/-!
# The channels of the estimator of the grid sampling

Let `Θ̌` be the grid sampling of a solution `Θ` of (1.1) in `𝒮` over the enlarged filtration, as
a bare candidate over the grid drivers `levyL2GridDriversEnl` with step `τ = T / N`. Its
residuals are the coefficient-freezing and the integrand-averaging defects of the solution
(`resX_sampledCand_ae_eq`, `resY_sampledCand_ae_eq`), so the channels of its estimator of
Definition 3.9 are controlled cell by cell: the drift, diffusion, jump and driver channels
`∑ⱼ 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |ψ_s − ψ̌ⱼ|² ds` by the freezing sum of Lemma B.1, and the integrand channels
`∑ⱼ 𝔼 ∫_{tⱼ}^{tⱼ₊₁} (|Z_s − Žⱼ|²_F + ‖U_s − Ǔⱼ‖²_{L²(ν)}) ds` by the integrand part of the
path-regularity modulus `Reg(τ)`. `APosteriori.Discgap` assembles them into
(B.3).

## Main statements

* `measurable_uncurry_lintegral_sub_coeFn` — the mark integral against a random element of
  `L²(ν)` is jointly measurable.
* `sum_lintegral_le_freezeSum`, `sum_lintegral_le_regIntegrand` — sums of cell energies below the
  freezing sum and the integrand part of `Reg`.
* `sum_drift_le_freezeSum`, `sum_diffusion_le_freezeSum`, `sum_jump_le_freezeSum`,
  `sum_driver_le_freezeSum` — the coefficient channels below the freezing sum.
* `sum_Z_le_regIntegrand`, `sum_U_le_regIntegrand` — the integrand channels below the integrand
  part of `Reg`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec APosteriori.CoupledFBSDEJ LevyStochCalc
                LevyStochCalc.Driver LevyStochCalc.BSDEJ.Solves
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

/-! ### Measurability of mark integrals -/

section Measurability

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [mE : MeasurableSpace E]
  {ν : Measure E} [SigmaFinite ν]

/-- **The mark integral against a random element of `L²(ν)` is jointly measurable**: for `φ`
measurable in `(ω, s, e)` and a strongly measurable `A : Ω → L²(ν)`,
`(ω, s) ↦ ∫_E |φ(ω, s, e) − A(ω)(e)|² ν(de)` is measurable. -/
theorem measurable_uncurry_lintegral_sub_coeFn {φ : Ω → ℝ → E → ℝ}
    (hφ : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2) {A : Ω → Lp ℝ 2 ν}
    (hA : StronglyMeasurable A) :
    Measurable (Function.uncurry fun ω s => ∫⁻ e, ‖φ ω s e - A ω e‖ₑ ^ 2 ∂ν) := by
  have e : (Function.uncurry fun ω s => ∫⁻ e, ‖φ ω s e - A ω e‖ₑ ^ 2 ∂ν)
      = fun p : Ω × ℝ => ∫⁻ e, ‖φ p.1 p.2 e - lpRep (m := mΩ) hA p.1 e‖ₑ ^ 2 ∂ν := by
    funext p
    refine lintegral_congr_ae ?_
    filter_upwards [lpRep_ae_eq (m := mΩ) hA p.1] with e he
    simp only [he]
  rw [e]
  have hr := measurable_uncurry_lpRep (m := mΩ) hA
  exact (((hφ.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).sub
    (hr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).enorm.pow_const
      2).lintegral_prod_right'

end Measurability

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L : ℝ} {N : ℕ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-! ### Sums of cell energies -/

section Sums

variable {ℱ : Filtration ℝ mΩ}

/-- **Cell energies below the freezing sum**: if jointly measurable `Gⱼ ≥ 0` satisfy, for almost
every `s` of the cell `[tⱼ, tⱼ₊₁]`, `Gⱼ(ω, s)` at most the squared freezing defect almost surely,
then `∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} Gⱼ ds` is at most the freezing sum. -/
theorem sum_lintegral_le_freezeSum (G : Fin N → Ω → ℝ → ℝ≥0∞)
    (hG : ∀ j, Measurable (Function.uncurry (G j)))
    (hle : ∀ j : Fin N, ∀ᵐ s ∂(volume.restrict (Set.Icc (gridPt T N j) (gridPt T N (j + 1)))),
      ∀ᵐ ω ∂P, G j ω s ≤ freezeSq ℱ P ν T N C X Y Z U j s ω) :
    ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)), G j ω s ∂volume ∂P
      ≤ freezeSum ℱ P ν T N C X Y Z U := by
  rw [freezeSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [lintegral_lintegral_swap (hG j).aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [hle j] with s hs
  exact lintegral_mono_ae hs

omit [IsProbabilityMeasure P] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Cell energies below the integrand part of `Reg`**: if `Gⱼ(ω, s)` is almost surely, for
almost every `s` of the cell, at most `|Z_s − Žⱼ|²_F + ‖U_s − Ǔⱼ‖²_{L²(ν)}`, then
`∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} Gⱼ ds` is at most the integrand part of `Reg(τ)`. -/
theorem sum_lintegral_le_regIntegrand (G : Fin N → Ω → ℝ → ℝ≥0∞)
    (hle : ∀ j : Fin N, ∀ᵐ ω ∂P,
      ∀ᵐ s ∂(volume.restrict (Set.Icc (gridPt T N j) (gridPt T N (j + 1)))),
        G j ω s ≤ ‖zMat Z ω s - zCell ℱ P T N Z j ω‖ₑ ^ 2
          + ‖uFib ν U ω s - uCell ℱ P ν T N U j ω‖ₑ ^ 2) :
    ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)), G j ω s ∂volume ∂P
      ≤ regIntegrand ℱ P ν T N Z U := by
  rw [regIntegrand, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun j _ => ?_
  refine lintegral_mono_ae ?_
  filter_upwards [hle j] with ω hω
  exact lintegral_mono_ae hω

omit [IsProbabilityMeasure P] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- A finite sum of cell energies of jointly measurable functions is the cell energy of the sum. -/
theorem sum_sum_lintegral_eq {ι : Type*} (S : Finset ι) (F : ι → Fin N → Ω → ℝ → ℝ≥0∞)
    (hF : ∀ a j, Measurable (Function.uncurry (F a j))) :
    ∑ a ∈ S, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
        F a j ω s ∂volume ∂P
      = ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
        ∑ a ∈ S, F a j ω s ∂volume ∂P := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : ∀ a ∈ S, Measurable fun ω => ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
      F a j ω s := fun a _ => (hF a j).lintegral_prod_right'
  rw [← lintegral_finsetSum _ hm]
  refine lintegral_congr fun ω => ?_
  have hm' : ∀ a ∈ S, Measurable fun s => F a j ω s := fun a _ =>
    (hF a j).comp measurable_prodMk_left
  exact (lintegral_finsetSum _ hm').symm

end Sums

/-! ### The channels of the grid sampling -/

section Channels

variable (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N) (hJ : JointBorel T C)

omit [IsProbabilityMeasure P] [MeasurableSpace.CountablyGenerated E] in
/-- For a tuple in `ℍ²_weak`, almost surely, at almost every time of the horizon, every
coordinate of the jump integrand is square integrable in the mark. -/
theorem ae_ae_memLp_U {ℱ : Filtration ℝ mΩ} (hw : PaperWeakTuple ℱ P ν T X Y Z U) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ c,
      MemLp (fun e => U c s ω e) 2 ν := by
  have hc : ∀ c, ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      MemLp (fun e => U c s ω e) 2 ν := fun c => by
    have hm := measurable_U_of_tuple hw c
    have hg : Measurable fun q : (Ω × ℝ) × E => ‖U c q.1.2 q.1.1 q.2‖ₑ ^ 2 :=
      (hm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).enorm.pow_const 2
    have hfin : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ∫⁻ e, ‖U c s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P ≠ ⊤ := by
      have := hw.U_sq c
      simpa only [Poisson.Compensated.markedEnergy, ← enorm_eq_nnnorm] using this
    filter_upwards [ae_lt_top hg.lintegral_prod_right'.lintegral_prod_right' hfin] with ω hω
    filter_upwards [ae_lt_top (hg.lintegral_prod_right'.comp measurable_prodMk_left) hω.ne]
      with s hs
    exact memLp_two_of_lintegral_enorm_sq_lt_top
      ((hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        ).aestronglyMeasurable) hs
  filter_upwards [ae_all_iff.2 hc] with ω hω
  exact ae_all_iff.2 hω

include hJ in
/-- **The forward drift channel**: `∑ₐ ∑ⱼ 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |b_{a,s} − b̌_{a,j}|² ds` is at most the
freezing sum. -/
theorem sum_drift_le_freezeSum :
    ∑ a, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
        ‖driftProc P T C X Y Z U a ω s
          - (sampledCand h hτ).toTuple.evalB C T j a ω‖ₑ ^ 2 ∂volume ∂P
      ≤ freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U := by
  have hT := pos_of_div_pos hτ
  set Θ := (sampledCand h hτ).toTuple with hΘ
  have hbm : ∀ j a, Measurable (Θ.evalB C T j a) := fun j a =>
    ((HVecTuple.adapted_evalB (Θ := Θ) hT.le hJ j a).mono
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _)).measurable
  have hF : ∀ j a, Measurable fun p : Ω × ℝ =>
      ‖driftProc P T C X Y Z U a p.1 p.2 - Θ.evalB C T j a p.1‖ₑ ^ 2 := fun j a =>
    ((h.b_meas a).sub ((hbm j a).comp measurable_fst)).enorm.pow_const 2
  rw [Finset.sum_comm]
  have hswap : ∀ j : Fin N, ∑ a, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
      ‖driftProc P T C X Y Z U a ω s - Θ.evalB C T j a ω‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
        ∑ a, ‖driftProc P T C X Y Z U a ω s - Θ.evalB C T j a ω‖ₑ ^ 2 ∂volume ∂P := fun j => by
    rw [← lintegral_finsetSum _ fun a _ => (hF j a).lintegral_prod_right']
    refine lintegral_congr fun ω => ?_
    exact (lintegral_finsetSum _ fun a _ => (hF j a).comp measurable_prodMk_left).symm
  simp_rw [hswap]
  refine sum_lintegral_le_freezeSum _ (fun j => Finset.measurable_sum _ fun a _ => hF j a)
    fun j => ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  refine Eventually.of_forall fun ω => ?_
  have hsT := Icc_gridPt_subset hT.le j.isLt hs
  have e : ∑ a, ‖driftProc P T C X Y Z U a ω s - Θ.evalB C T j a ω‖ₑ ^ 2
      = ‖C.b s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
        - C.b (gridPt T N j) (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U j ω)
          (lawP2 P (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U j))‖ₑ ^ 2 := by
    rw [enorm_euclidean_sq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hb := congrFun (evalB_sampledCand h hτ j a) ω
    rw [← hΘ] at hb
    rw [hb]
    simp only [driftProc, Set.indicator_of_mem hsT, PiLp.sub_apply]
  rw [e, freezeSq]
  exact le_self_add.trans (le_self_add.trans le_self_add)

include hJ in
/-- **The forward diffusion channel**:
`∑ₐ ∑ⱼ 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |σ_{a·,s} − σ̌_{a·,j}|² ds` is at most the freezing sum. -/
theorem sum_diffusion_le_freezeSum :
    ∑ a, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
        ∑ l, ‖diffusionProc P T C X Y Z U a s ω l
          - ((sampledCand h hτ).toTuple.evalS C T j a ω).fst l‖ₑ ^ 2 ∂volume ∂P
      ≤ freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U := by
  have hT := pos_of_div_pos hτ
  set Θ := (sampledCand h hτ).toTuple with hΘ
  have hsm : ∀ j a l, Measurable fun ω => (Θ.evalS C T j a ω).fst l := fun j a l =>
    (((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν))).continuous.comp_stronglyMeasurable
      ((HVecTuple.adapted_evalS (Θ := Θ) hT.le hJ j a).mono
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _))).measurable
  have hF : ∀ a j, Measurable (Function.uncurry fun ω s =>
      ∑ l, ‖diffusionProc P T C X Y Z U a s ω l - (Θ.evalS C T j a ω).fst l‖ₑ ^ 2) :=
    fun a j => Finset.measurable_sum _ fun l _ =>
      ((h.σ_meas a l).sub ((hsm j a l).comp measurable_fst)).enorm.pow_const 2
  rw [sum_sum_lintegral_eq _ _ hF]
  refine sum_lintegral_le_freezeSum _ (fun j => Finset.measurable_sum _ fun a _ => hF a j)
    fun j => ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  refine Eventually.of_forall fun ω => ?_
  have hsT := Icc_gridPt_subset hT.le j.isLt hs
  have e : ∑ a, ∑ l, ‖diffusionProc P T C X Y Z U a s ω l - (Θ.evalS C T j a ω).fst l‖ₑ ^ 2
      = ‖C.σ s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
        - C.σ (gridPt T N j) (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U j ω)
          (lawP2 P (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U j))‖ₑ ^ 2 := by
    rw [enorm_euclidean_sq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    have hs' := congrFun (evalS_sampledCand h hτ j a) ω
    rw [← hΘ] at hs'
    rw [hs', integrandCoordEquiv_apply]
    simp only [diffusionProc, Set.indicator_of_mem hsT, PiLp.sub_apply]
    rfl
  rw [e, freezeSq]
  exact le_add_self.trans (le_self_add.trans le_self_add)

include hJ in
/-- **The forward jump channel**: `∑ₐ ∑ⱼ 𝔼 ∫_{tⱼ}^{tⱼ₊₁} ‖γ_{a,s} − ȟ_{a,j}‖²_{L²(ν)} ds` is at most
the freezing sum, the jump coefficient being evaluated at the predictable tuple. -/
theorem sum_jump_le_freezeSum :
    ∑ a, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)), ∫⁻ e,
        ‖jumpProc T γ a s ω e - ((sampledCand h hτ).toTuple.evalS C T j a ω).snd e‖ₑ ^ 2
          ∂ν ∂volume ∂P
      ≤ freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U := by
  have hT := pos_of_div_pos hτ
  set Θ := (sampledCand h hτ).toTuple with hΘ
  have hsm : ∀ j a, StronglyMeasurable fun ω => (Θ.evalS C T j a ω).snd := fun j a =>
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).continuous.comp_stronglyMeasurable
      ((HVecTuple.adapted_evalS (Θ := Θ) hT.le hJ j a).mono
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _))
  have hF : ∀ a j, Measurable (Function.uncurry fun ω s =>
      ∫⁻ e, ‖jumpProc T γ a s ω e - (Θ.evalS C T j a ω).snd e‖ₑ ^ 2 ∂ν) := fun a j =>
    measurable_uncurry_lintegral_sub_coeFn (h.γ_meas a) (hsm j a)
  rw [sum_sum_lintegral_eq _ _ hF]
  refine sum_lintegral_le_freezeSum _ (fun j => Finset.measurable_sum _ fun a _ => hF a j)
    fun j => ?_
  have hsub := Icc_gridPt_subset (N := N) hT.le j.isLt
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hsub h.jump_rep] with s hs hrep
  filter_upwards [hrep] with ω hω
  have hsT := hsub hs
  have e : ∑ a, ∫⁻ e, ‖jumpProc T γ a s ω e - (Θ.evalS C T j a ω).snd e‖ₑ ^ 2 ∂ν
      = ‖C.h s (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s ω)
          (lawP2 P (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s))
        - C.h (gridPt T N j) (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U j ω)
          (lawP2 P (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U j))‖ₑ ^ 2 := by
    rw [← sum_lintegral_sub_lpCoord_eq (F := fun e a => γ a s ω e) hω]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs' := congrFun (evalS_sampledCand h hτ j a) ω
    rw [← hΘ] at hs'
    rw [hs', integrandCoordEquiv_apply]
    simp only [jumpProc, Set.indicator_of_mem hsT]
    rfl
  rw [e, freezeSq]
  exact le_add_self

include hJ in
/-- **The backward drift channel**: `∑_c ∑ⱼ 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |f_{c,s} − f̌_{c,j}|² ds` is at most the
freezing sum. -/
theorem sum_driver_le_freezeSum :
    ∑ c, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
        ‖driverProc P T C X Y Z U c ω s
          - (sampledCand h hτ).toTuple.evalF C T j c ω‖ₑ ^ 2 ∂volume ∂P
      ≤ freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U := by
  have hT := pos_of_div_pos hτ
  set Θ := (sampledCand h hτ).toTuple with hΘ
  have hfm : ∀ j c, Measurable (Θ.evalF C T j c) := fun j c =>
    ((HVecTuple.adapted_evalF (Θ := Θ) hT.le hJ j c).mono
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _)).measurable
  have hF : ∀ c j, Measurable (Function.uncurry fun ω s =>
      ‖driverProc P T C X Y Z U c ω s - Θ.evalF C T j c ω‖ₑ ^ 2) := fun c j =>
    ((h.f_meas c).sub ((hfm j c).comp measurable_fst)).enorm.pow_const 2
  rw [sum_sum_lintegral_eq _ _ hF]
  refine sum_lintegral_le_freezeSum _ (fun j => Finset.measurable_sum _ fun c _ => hF c j)
    fun j => ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  refine Eventually.of_forall fun ω => ?_
  have hsT := Icc_gridPt_subset hT.le j.isLt hs
  have e : ∑ c, ‖driverProc P T C X Y Z U c ω s - Θ.evalF C T j c ω‖ₑ ^ 2
      = ‖C.f s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
        - C.f (gridPt T N j) (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U j ω)
          (lawP2 P (sampledTuple (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U j))‖ₑ ^ 2 := by
    rw [enorm_euclidean_sq]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hf := congrFun (evalF_sampledCand h hτ j c) ω
    rw [← hΘ] at hf
    rw [hf]
    simp only [driverProc, Set.indicator_of_mem hsT, PiLp.sub_apply]
  rw [e, freezeSq]
  exact le_add_self.trans le_self_add

/-- **The backward Brownian channel**: `∑_c ∑ⱼ 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |Z_{c·,s} − Ž_{c·,j}|² ds` is at
most the integrand part of `Reg(τ)`. -/
theorem sum_Z_le_regIntegrand :
    ∑ c, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
        ∑ l, ‖Z c s ω l - ((sampledCand h hτ).Z c j ω).fst l‖ₑ ^ 2 ∂volume ∂P
      ≤ regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U := by
  have hw := h.toPaperWeakTuple
  have hzm : ∀ j c l, Measurable fun ω => ((sampledCand h hτ).Z c j ω).fst l := fun j c l =>
    (((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν))).continuous.comp_stronglyMeasurable
      (((sampledCand h hτ).adapted_Z c j).mono
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _))).measurable
  have hF : ∀ c j, Measurable (Function.uncurry fun ω s =>
      ∑ l, ‖Z c s ω l - ((sampledCand h hτ).Z c j ω).fst l‖ₑ ^ 2) := fun c j =>
    Finset.measurable_sum _ fun l _ =>
      ((measurable_Z_of_tuple hw c l).sub ((hzm j c l).comp measurable_fst)).enorm.pow_const 2
  rw [sum_sum_lintegral_eq _ _ hF]
  refine sum_lintegral_le_regIntegrand _ fun j => Eventually.of_forall fun ω =>
    Eventually.of_forall fun s => ?_
  refine le_of_eq_of_le ?_ le_self_add
  rw [enorm_euclidean_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  rfl

/-- **The backward jump channel**: `∑_c ∑ⱼ 𝔼 ∫_{tⱼ}^{tⱼ₊₁} ‖U_{c,s} − Ǔ_{c,j}‖²_{L²(ν)} ds` is at
most the integrand part of `Reg(τ)`. -/
theorem sum_U_le_regIntegrand :
    ∑ c, ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)), ∫⁻ e,
        ‖U c s ω e - ((sampledCand h hτ).Z c j ω).snd e‖ₑ ^ 2 ∂ν ∂volume ∂P
      ≤ regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U := by
  have hT := pos_of_div_pos hτ
  have hw := h.toPaperWeakTuple
  have hsm : ∀ j c, StronglyMeasurable fun ω => ((sampledCand h hτ).Z c j ω).snd := fun j c =>
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).continuous.comp_stronglyMeasurable
      (((sampledCand h hτ).adapted_Z c j).mono
        ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _))
  have hF : ∀ c j, Measurable (Function.uncurry fun ω s =>
      ∫⁻ e, ‖U c s ω e - ((sampledCand h hτ).Z c j ω).snd e‖ₑ ^ 2 ∂ν) := fun c j =>
    measurable_uncurry_lintegral_sub_coeFn (measurable_U_of_tuple hw c) (hsm j c)
  rw [sum_sum_lintegral_eq _ _ hF]
  refine sum_lintegral_le_regIntegrand _ fun j => ?_
  filter_upwards [ae_ae_memLp_U hw] with ω hω
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_gridPt_subset (N := N) hT.le j.isLt)
    hω] with s hs
  refine le_of_eq_of_le (Eq.trans ?_ (sum_lintegral_sub_lpCoord_eq (F := fun e c => U c s ω e)
    (coeFn_uLift (u := fun e c => U c s ω e) hs).symm)) le_add_self
  rfl

end Channels

end APosteriori
