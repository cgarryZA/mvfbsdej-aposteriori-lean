/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8NonlinearMean
import Dissertation.Acceptance.B.Sec3
import LevyStochCalc.Driver.GaussianInitial

/-!
# §8.2 of the a-posteriori paper, nonlinear mean dependence: proofs

## Main statements

* `Dissertation.Acceptance.B.sec8_nonlinmean_lawterm` — the added law term, and
  `sec8_nonlinmean_lawterm_hypotheses` — its hypotheses can be met.
* `Dissertation.Acceptance.B.sec8_nonlinmean_admiss` — the hypotheses of the paper, and
  `sec8_nonlinmean_admiss_hypotheses` — its hypotheses hold.
* `Dissertation.Acceptance.B.sec8_nonlinmean_reference` — the exact discrete reference, and
  `sec8_nonlinmean_reference_hypotheses` — its hypotheses hold at `λ = 1`, `T = 1`, with a
  Gaussian initial datum of law `N(0.75, 1)`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.Aposteriori Dissertation.Aposteriori.Spec Dissertation.CoupledFBSDEJ
  Dissertation.Law LevyStochCalc.Driver

universe u v w

/-- The coordinate of the state mean of the law of a square-integrable tuple is the mean of the
coordinate. -/
theorem fst_tupleMean_lawP2_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {Θ : Ω → TupleH ν n m d}
    (hΘ : MemLp Θ 2 P) (a : Fin n) :
    (tupleMean (lawP2 P Θ)).1 a = ∫ ω, (Θ ω).1 a ∂P := by
  have h := hΘ.integrable one_le_two
  rw [tupleMean_lawP2 hΘ, fst_integral h]
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm h.fst
  simpa using hc.symm

/-- §8.2, the added law term. -/
theorem sec8_nonlinmean_lawterm : PaperSpec.B.sec8_nonlinmean_lawterm.{u, v} := by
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
    rw [Dissertation.WellPosedness.System.GX_one, ContinuousLinearMap.id_apply, PiLp.inner_apply,
      Fin.sum_univ_one,
      PiLp.sub_apply, PiLp.sub_apply, nonlinMeanDriver_apply, nonlinMeanDriver_apply,
      RCLike.inner_apply', conj_trivial] at h
    simp only [PiLp.sub_apply, PiLp.single_apply, if_true] at h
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
    rw [heq, Dissertation.WellPosedness.System.GX_one, ContinuousLinearMap.id_apply,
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
  ⟨zero_le_one, fun _ P _ _ _ _ _ _ _ =>
    ⟨mk_mem_diagonalInputs stronglyMeasurable_const (memLp_const 0), integrable_const _⟩⟩

/-- §8.2, the hypotheses of the paper for the benchmark with nonlinear mean dependence. -/
theorem sec8_nonlinmean_admiss : PaperSpec.B.sec8_nonlinmean_admiss.{u, v} := by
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

/-- §8.2, the exact discrete reference of the benchmark with nonlinear mean dependence. -/
theorem sec8_nonlinmean_reference : PaperSpec.B.sec8_nonlinmean_reference.{u, v, w} := by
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
    simp only [PiLp.single_apply, if_true]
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
  have hξ₀m : StronglyMeasurable[Dissertation.WellPosedness.Enlarged.enlJoint
      (MeasurableSpace.comap ξ inferInstance) D h𝒢₀ 0] ξ₀ :=
    (hξ𝒢.smul_const _).mono
      (Dissertation.WellPosedness.Enlarged.le_enlJoint_zero (D := D) (h𝒢₀ := h𝒢₀))
  have hξ₀2 : MemLp ξ₀ 2 P := by
    have e : ξ₀ = ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∘ ξ := by
      funext ω
      simp [ξ₀, ContinuousLinearMap.smulRight_apply]
    rw [e]
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp_memLp' hξ2
  obtain ⟨hJ, h22, h23, h25, h31, -, -⟩ := nonlinMean_assumptionsB
    (ℱ := Dissertation.WellPosedness.Enlarged.enlJoint (MeasurableSpace.comap ξ inferInstance) D
      h𝒢₀) (P := P) (ν := Measure.dirac (0 : ℝ)) (lam := 1) one_pos zero_le_one hξ₀m hξ₀2
  obtain ⟨τ₀, hτ₀, hwp⟩ := thm_wp.{0, 0, 0} (MeasurableSpace.comap ξ inferInstance)
    (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind one_pos one_pos 1 one_pos _ _ _ _ 1 _ ξ₀ hJ h22
    h23 Dissertation.WellPosedness.Existence.rank_one_eq_min h25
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

end Dissertation.Acceptance.B
