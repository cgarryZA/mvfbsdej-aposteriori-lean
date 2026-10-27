/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8NonlinearMean
import APosteriori.TupleMeanCoord
import APosteriori.Acceptance.Sec3
import APosteriori.NonlinearMeanNumerics
import APosteriori.NonlinearMeanConstruction

/-!
# §6.2.2 of the a-posteriori paper, nonlinear mean dependence: proofs

## Main statements

* `APosteriori.Acceptance.sec8_nonlinmean_lawterm` — the added law term, and
  `sec8_nonlinmean_lawterm_hypotheses` — its hypotheses can be met.
* `APosteriori.Acceptance.sec8_nonlinmean_admiss` — the hypotheses of the paper, and
  `sec8_nonlinmean_admiss_hypotheses` — its hypotheses hold.
* `APosteriori.Acceptance.sec8_nonlinmean_reference` — the exact discrete reference, and
  `sec8_nonlinmean_reference_hypotheses` — its hypotheses hold at `λ = 1`, `T = 1`, with a
  Gaussian initial datum of law `N(0.75, 1)`.
* `APosteriori.Acceptance.sec8_nonlinmean_numerics` — the numbers of the reference at `λ = 1` on
  the grid `N = 40`, and `sec8_nonlinmean_numerics_hypotheses` — its hypotheses hold there.
-/

open MeasureTheory ProbabilityTheory Filter WithLp

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec APosteriori APosteriori.Spec APosteriori.CoupledFBSDEJ
        MVFBSDEJ.Law APosteriori.Law LevyStochCalc.Driver

universe u v w

/-- §6.2.2, the added law term. -/
theorem sec8_nonlinmean_lawterm : APosteriori.PaperSpec.sec8_nonlinmean_lawterm.{u, v} := by
  intro lam hlam
  refine ⟨⟨Real.toNNReal (2 * lam), LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    fun m₁ m₂ => ?_, ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg hlam]
    have h := lipschitzWith_tanh.dist_le_mul (x / (1 / 2)) (y / (1 / 2))
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show x / (1 / 2) - y / (1 / 2) = 2 * (x - y) by ring, abs_mul, abs_two] at h
    nlinarith [mul_le_mul_of_nonneg_left h hlam]
  · have h := inner_nonlinMeanDriver_sub_nonneg hlam (EuclideanSpace.single 0 m₁)
      (EuclideanSpace.single 0 m₂)
    rw [MVFBSDEJ.WellPosedness.System.GX_one, ContinuousLinearMap.id_apply, PiLp.inner_apply,
      Fin.sum_univ_one,
      PiLp.sub_apply, PiLp.sub_apply, nonlinMeanDriver_apply, nonlinMeanDriver_apply,
      RCLike.inner_apply', conj_trivial] at h
    simp only [PiLp.single_apply, if_true] at h
    nlinarith [h]
  · intro Ω mΩ ℱ P _ E _ ν _ _ t p hp p' hp' base m₁ m₂ hI
    obtain ⟨Θ, μ⟩ := p
    obtain ⟨Θ', μ'⟩ := p'
    obtain ⟨-, h2, hμ⟩ := hp
    obtain ⟨-, h2', hμ'⟩ := hp'
    dsimp only at h2 h2' hμ hμ' hI m₁ m₂ ⊢
    subst hμ hμ'
    obtain ⟨hI', heq⟩ := integral_pairing27_addMeanDriver (C := base)
      (φ := nonlinMeanDriver lam) 1 t h2 h2' hI
    refine ⟨hI', ?_⟩
    change ∫ ω, pairing27 1 (base.addMeanDriver (nonlinMeanDriver lam)) t (Θ ω) (Θ' ω)
      (lawP2 P Θ) (lawP2 P Θ') ∂P = _
    rw [heq, MVFBSDEJ.WellPosedness.System.GX_one, ContinuousLinearMap.id_apply,
      PiLp.inner_apply, Fin.sum_univ_one,
      PiLp.sub_apply, PiLp.sub_apply, nonlinMeanDriver_apply, nonlinMeanDriver_apply,
      RCLike.inner_apply', conj_trivial, fst_tupleMean_lawP2_apply h2,
      fst_tupleMean_lawP2_apply h2']
    simp only [m₁, m₂]
    ring

/-- **The hypotheses of the added law term can be met**: `λ = 1 ≥ 0`, and over every filtered
probability space and finite mark measure, at every time, the zero tuple with its law is a
diagonal input whose pairing for the scalar linear benchmark is integrable. -/
theorem sec8_nonlinmean_lawterm_hypotheses :
    (0 : ℝ) ≤ 1 ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ) (P : Measure Ω)
      [IsProbabilityMeasure P] {E : Type} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
      [MeasurableSpace.CountablyGenerated E] (t : ℝ),
      ((fun _ => 0 : Ω → TupleH ν 1 1 1), lawP2 P (fun _ => 0 : Ω → TupleH ν 1 1 1))
          ∈ diagonalInputs ν 1 1 1 ℱ P t
        ∧ Integrable (fun _ : Ω => pairing27 1 (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 / 5) (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
            (Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) t 0 0
            (lawP2 P (fun _ => 0 : Ω → TupleH ν 1 1 1))
            (lawP2 P (fun _ => 0 : Ω → TupleH ν 1 1 1))) P :=
  ⟨zero_le_one, fun _ _ _ _ _ _ _ _ _ =>
    ⟨mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const 0), integrable_const _⟩⟩

/-- §6.2.2, the hypotheses of the paper for the benchmark with nonlinear mean dependence. -/
theorem sec8_nonlinmean_admiss : APosteriori.PaperSpec.sec8_nonlinmean_admiss.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T lam hT hlam ξ₀ hξ hξ2
  obtain ⟨hJ, h22, h23, h25, h31, hti, hC1⟩ := nonlinMean_assumptionsB (ℱ := ℱ) (P := P)
    (ν := ν) hT hlam hξ hξ2
  exact ⟨hJ, h22, h23, h25, h31, hC1, fun τ => timeModulus_eq_zero_of_timeIndependent hti τ⟩

/-- **The hypotheses of the admissibility hold** at `T = 1`, `λ ∈ {0, 1}`, with the initial datum
`0`, over every filtered probability space. -/
theorem sec8_nonlinmean_admiss_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
      ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ) (P : Measure Ω)
        [IsProbabilityMeasure P],
        StronglyMeasurable[ℱ 0] (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin 1)))
          ∧ MemLp (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin 1))) 2 P :=
  ⟨one_pos, le_rfl, zero_le_one, fun _ _ => ⟨stronglyMeasurable_const, memLp_const 0⟩⟩

/-- §6.2.2, the exact discrete reference of the benchmark with nonlinear mean dependence. -/
theorem sec8_nonlinmean_reference : APosteriori.PaperSpec.sec8_nonlinmean_reference.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ lam A Θ hlast hrec hs hf hlaw m
  have hrec' : ∀ i : Fin N, A i.castSucc
      = (A i.succ + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ)
        / (1 + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ * A i.succ) := hrec
  have hA := HVecTuple.riccati_eq_one hτ.le hlast hrec
  have hm0 : m 0 = 3 / 4 := by
    have h := integral_map (μ := P) hlaw.aemeasurable
      (aestronglyMeasurable_id (μ := Measure.map ((Θ.fwd 0).X 0) P))
    rw [hlaw.map_eq] at h
    simp only [id] at h
    rw [integral_id_gaussianReal] at h
    exact h.symm
  refine ⟨hA, hm0, Θ.nonlinOffset lam A, fun k => HVecTuple.Y_ae_eq_nonlinMean hs hf hlast hrec' k,
    HVecTuple.nonlinOffset_last Θ A, fun i => HVecTuple.nonlinOffset_castSucc Θ A i,
    fun i => HVecTuple.integral_X_succ_nonlinMean hs hf hlast hrec' i, fun i => ?_,
    fun k => HVecTuple.M_ae_eq_zero_nonlinMean hs hf hlast hrec' k⟩
  filter_upwards [HVecTuple.Z_ae_eq_nonlinMean hs hf hlast hrec' i] with ω hω
  rw [hω, hA i.succ]
  refine ⟨?_, ?_⟩
  · rw [WithLp.smul_fst, PiLp.smul_apply, integrandCoordEquiv_apply, toLp_fst, rowsEquiv_apply,
      smul_eq_mul]
    simp only
    norm_num
  · rw [WithLp.smul_snd, integrandCoordEquiv_apply, toLp_snd,
      show (toLp 2 (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2 : ℝ),
        Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))) :
          WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 1) × Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)).snd
        = Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) from rfl]
    filter_upwards [Lp.coeFn_smul ((1 : ℝ) / (1 + 1)) (lpCoord ν 0
        (Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))),
      coeFn_lpCoord (0 : Fin 1) (Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2))),
      Lp.coeFn_const (p := 2) (μ := ν) (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))]
      with e h1 h2 h3
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, h3]
    simp only [Function.const_apply, PiLp.single_apply, if_true]
    norm_num

/-- **The hypotheses of the exact discrete reference hold at `λ = 1`**: over a probability space
carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with an independent initial datum of law
`N(0.75, 1)` generating `𝒢₀`, on some grid of the horizon `T = 1` there is an exact discrete
solution of the benchmark with nonlinear mean dependence at `λ = 1` started at that datum,
together with the scalar Riccati recursion `A ≡ 1`. -/
theorem sec8_nonlinmean_reference_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (N : ℕ) (_ : NeZero N) (hτ : 0 < (1 : ℝ) / N) (A : Fin (N + 1) → ℝ)
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      A (Fin.last N) = 1
      ∧ (∀ i : Fin N, A i.castSucc = (A i.succ + 1 / N) / (1 + 1 / N * A i.succ))
      ∧ Θ.IsScheme ∧ Θ.Follows (nonlinMeanCoeffs (Measure.dirac (0 : ℝ)) 1) 1
      ∧ HasLaw ((Θ.fwd 0).X 0) (gaussianReal (3 / 4) 1) P := by
  obtain ⟨Ω, _, P, _, D, ξ, hξm, hξlaw, hind⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) (X₀ : Ω → ℝ),
        Measurable X₀ ∧ HasLaw X₀ (gaussianReal (3 / 4) 1) P ∧
          Indep (MeasurableSpace.comap X₀ inferInstance) (⨆ t, D.filtration t) P :=
    LevyDriver.exists_gaussianInitial 1 ℝ (Measure.dirac (0 : ℝ)) (3 / 4) 1
  have h𝒢₀ : MeasurableSpace.comap ξ inferInstance ≤ ‹MeasurableSpace Ω› := hξm.comap_le
  have hξ𝒢 : StronglyMeasurable[MeasurableSpace.comap ξ inferInstance] ξ :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hξ2 : MemLp ξ 2 P := by
    have h := memLp_id_gaussianReal (μ := (3 / 4 : ℝ)) (v := 1) 2
    rw [← hξlaw.map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hξm.aemeasurable).mp h
  let ξ₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => ξ ω • EuclideanSpace.single 0 1
  have hξ₀m : StronglyMeasurable[MVFBSDEJ.WellPosedness.Enlarged.enlJoint
      (MeasurableSpace.comap ξ inferInstance) D h𝒢₀ 0] ξ₀ :=
    (hξ𝒢.smul_const _).mono
      (MVFBSDEJ.WellPosedness.Enlarged.le_enlJoint_zero (D := D) (h𝒢₀ := h𝒢₀))
  have hξ₀2 : MemLp ξ₀ 2 P := by
    have e : ξ₀ = ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∘ ξ := by
      funext ω
      simp [ξ₀, ContinuousLinearMap.smulRight_apply]
    rw [e]
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp_memLp' hξ2
  obtain ⟨hJ, h22, h23, h25, h31, -, -⟩ := nonlinMean_assumptionsB
    (ℱ := MVFBSDEJ.WellPosedness.Enlarged.enlJoint (MeasurableSpace.comap ξ inferInstance) D
      h𝒢₀) (P := P) (ν := Measure.dirac (0 : ℝ)) (lam := 1) one_pos zero_le_one hξ₀m hξ₀2
  obtain ⟨τ₀, hτ₀, hwp⟩ := thm_wp.{0, 0, 0} (MeasurableSpace.comap ξ inferInstance)
    (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind one_pos one_pos 1 one_pos _ _ _ _ 1 _ ξ₀ hJ h22
    h23 MVFBSDEJ.WellPosedness.System.rank_one_eq_min h25
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / τ₀)
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs : (1 : ℝ) / N < τ₀ := (one_div_lt hτ₀ hNpos).mp hN'
  obtain ⟨Θ, hs, hf, h0, -⟩ := hwp N hτ (h31 N) hτs
  refine ⟨Ω, MeasurableSpace.comap ξ inferInstance, inferInstance, P, inferInstance, D, h𝒢₀,
    hind, N, inferInstance, hτ, fun _ => 1, Θ, rfl, fun i => ?_, hs, hf, hξlaw.congr ?_⟩
  · field_simp
  · filter_upwards [h0 0] with ω hω
    rw [hω]
    simp [ξ₀]

/-- §6.2.2, the numbers of the exact discrete reference at `λ = 1` on the grid `N = 40`. -/
theorem sec8_nonlinmean_numerics : APosteriori.PaperSpec.sec8_nonlinmean_numerics.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ hτ Θ hs hf hlaw m
  obtain ⟨-, hm0, C, -, hlast, hC, hm, -, -⟩ := sec8_nonlinmean_reference.{u, v, w} 𝒢₀ ν P D h𝒢₀
    hind₀ 1 40 hτ 1 (fun _ => 1) Θ rfl (fun _ => by norm_num) hs hf hlaw
  have h40 : (1 : ℝ) / ((40 : ℕ) : ℝ) = 1 / 40 := by norm_num
  simp only [h40] at hC hm
  let mN : ℕ → ℝ := fun n => if h : n < 41 then m ⟨n, h⟩ else 0
  let CN : ℕ → ℝ := fun n => if h : n < 41 then C ⟨n, h⟩ else 0
  have emN : ∀ k : Fin (40 + 1), mN k = m k := fun k => dif_pos k.isLt
  have eCN : ∀ k : Fin (40 + 1), CN k = C k := fun k => dif_pos k.isLt
  have hsh : APosteriori.NonlinearMeanNumerics.IsShooting mN CN := by
    intro i hi
    have e1 : mN (i + 1) = m (⟨i, hi⟩ : Fin 40).succ := emN (⟨i, hi⟩ : Fin 40).succ
    have e2 : CN (i + 1) = C (⟨i, hi⟩ : Fin 40).succ := eCN (⟨i, hi⟩ : Fin 40).succ
    have e3 : mN i = m (⟨i, hi⟩ : Fin 40).castSucc := emN (⟨i, hi⟩ : Fin 40).castSucc
    have e4 : CN i = C (⟨i, hi⟩ : Fin 40).castSucc := eCN (⟨i, hi⟩ : Fin 40).castSucc
    have hCi := hC ⟨i, hi⟩
    have hmi := hm ⟨i, hi⟩
    rw [e1, e2, e3, e4, show (2 : ℝ) * m (⟨i, hi⟩ : Fin 40).castSucc
      = m (⟨i, hi⟩ : Fin 40).castSucc / (1 / 2) by ring]
    rw [eq_div_iff (by norm_num)] at hCi
    constructor <;> linarith
  have hm0' : mN 0 = 3 / 4 := (emN 0).trans hm0
  have hlast' : CN 40 = mN 40 / 5 := by
    rw [show (40 : ℕ) = ((Fin.last 40 : Fin (40 + 1)) : ℕ) from rfl, emN, eCN, hlast]
    ring
  obtain ⟨hdec, habs, htanh⟩ := APosteriori.NonlinearMeanNumerics.numerics hm0' hsh hlast'
  refine ⟨hm0, fun i => ?_, ?_, fun k => ?_⟩
  · have := hdec i i.isLt
    rwa [show i.val + 1 = (i.succ : ℕ) from rfl, show i.val = (i.castSucc : ℕ) from rfl, emN,
      emN] at this
  · rw [← emN (Fin.last 40)]
    norm_num at habs ⊢
    exact habs
  · have := htanh k (Nat.lt_succ_iff.mp k.isLt)
    rw [emN, show 2 * m k = m k / (1 / 2) by ring] at this
    linarith

/-- **The hypotheses of the numbers hold on the grid `N = 40`**: over a probability space
carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with an independent initial datum of law
`N(0.75, 1)` generating `𝒢₀`, on the grid `N = 40` of the horizon `T = 1` there is an exact
discrete solution of the benchmark with nonlinear mean dependence at `λ = 1` started at that
datum. -/
theorem sec8_nonlinmean_numerics_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (hτ : 0 < (1 : ℝ) / (40 : ℕ))
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ 40) 1 1),
      Θ.IsScheme ∧ Θ.Follows (nonlinMeanCoeffs (Measure.dirac (0 : ℝ)) 1) 1
      ∧ HasLaw ((Θ.fwd 0).X 0) (gaussianReal (3 / 4) 1) P := by
  obtain ⟨Ω, _, P, _, D, ξ, hξm, hξlaw, hind⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) (X₀ : Ω → ℝ),
        Measurable X₀ ∧ HasLaw X₀ (gaussianReal (3 / 4) 1) P ∧
          Indep (MeasurableSpace.comap X₀ inferInstance) (⨆ t, D.filtration t) P :=
    LevyDriver.exists_gaussianInitial 1 ℝ (Measure.dirac (0 : ℝ)) (3 / 4) 1
  have h𝒢₀ : MeasurableSpace.comap ξ inferInstance ≤ ‹MeasurableSpace Ω› := hξm.comap_le
  have hξ2 : MemLp ξ 2 P := by
    have h := memLp_id_gaussianReal (μ := (3 / 4 : ℝ)) (v := 1) 2
    rw [← hξlaw.map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hξm.aemeasurable).mp h
  have hτ : 0 < (1 : ℝ) / (40 : ℕ) := by norm_num
  set Dg := levyL2GridDriversEnl (MeasurableSpace.comap ξ inferInstance) D h𝒢₀ hind hτ 40
  have hξ0 : StronglyMeasurable[Dg.ℱ 0] ξ := by
    rw [levyL2GridDriversEnl_ℱ_zero]
    exact ((measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable).mono
      (MVFBSDEJ.WellPosedness.Enlarged.le_enlJoint_zero (D := D) (h𝒢₀ := h𝒢₀))
  have hmean : ∫ ω, ξ ω ∂P = 3 / 4 := by
    have h := integral_map (μ := P) hξlaw.aemeasurable
      (aestronglyMeasurable_id (μ := Measure.map ξ P))
    rw [hξlaw.map_eq] at h
    simp only [id] at h
    rw [integral_id_gaussianReal] at h
    exact h.symm
  obtain ⟨mN, CN, hm0, hsh, hlast⟩ := APosteriori.NonlinearMeanNumerics.exists_solution
  have hDτ : Dg.τ = 1 / 40 := by
    rw [levyL2GridDriversEnl_τ]
    norm_num
  let m : Fin (40 + 1) → ℝ := fun k => mN k
  let C : Fin (40 + 1) → ℝ := fun k => CN k
  have hC : ∀ i : Fin 40, C i.castSucc * (1 + Dg.τ)
      = 2 / 5 * m i.castSucc * Dg.τ + 1 * Dg.τ * Real.tanh (m i.castSucc / (1 / 2))
        + C i.succ := by
    intro i
    obtain ⟨-, h2⟩ := hsh i i.isLt
    simp only [m, C, Fin.val_castSucc, Fin.val_succ, hDτ]
    rw [h2, show mN i / (1 / 2) = 2 * mN i by ring]
    ring
  have hm : ∀ i : Fin 40, m i.succ
      = m i.castSucc + Dg.τ * (1 / 5 * m i.castSucc - (m i.castSucc + C i.castSucc)) := by
    intro i
    obtain ⟨h1, -⟩ := hsh i i.isLt
    simp only [m, C, Fin.val_castSucc, Fin.val_succ, hDτ]
    rw [h1]
    ring
  have hlast' : C (Fin.last 40) = 1 / 5 * m (Fin.last 40) := by
    simp only [m, C, Fin.val_last]
    rw [hlast]
    ring
  have hm0' : ∫ ω, ξ ω ∂P = m 0 := by
    rw [hmean]
    exact hm0.symm
  refine ⟨Ω, MeasurableSpace.comap ξ inferInstance, inferInstance, P, inferInstance, D, h𝒢₀,
    hind, hτ, NonlinMeanRef.tuple Dg 1 m C ξ hξ2 hξ0,
    NonlinMeanRef.isScheme_tuple hξ2 hξ0 hC hlast',
    NonlinMeanRef.follows_tuple hξ2 hξ0 hm0' hm 1, ?_⟩
  rw [NonlinMeanRef.tuple_fwd_X_zero]
  exact hξlaw

end APosteriori.Acceptance
