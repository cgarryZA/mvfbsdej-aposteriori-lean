/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Riccati
import APosteriori.BenchmarkDiscreteFeedback
import APosteriori.HVecBenchmark
import APosteriori.HVecEnlTheorems
import APosteriori.BenchmarkCentredGrid
import APosteriori.BenchmarkContRate
import APosteriori.BenchmarkMarkInstance
import APosteriori.ScalarRiccatiMat
import APosteriori.FullRicRec
import LevyStochCalc.Driver.GaussianInitial

/-!
# Section 6.1.1 of the a-posteriori paper: proofs

Proofs of the propositions of `APosteriori.PaperSpec.Sec8Riccati`, and instances of their
hypotheses: exact discrete solutions of the linear benchmark at the parameters of Table 1.

## Main statements

* `APosteriori.Acceptance.sec8_riccati_affine`, `sec8_riccati_feedback`,
  `sec8_riccati_feedback_explicit`, `sec8_riccati_solvable` — the four propositions.
* `APosteriori.Acceptance.sec8_riccati_hypotheses` — their hypotheses hold at the parameters of
  Table 1, with nonzero diffusion and jump floor and a positive Riccati recursion.
* `APosteriori.Acceptance.sec8_riccati_invertible` — the two inverted matrices are invertible.
* `APosteriori.Acceptance.sec8_riccati_centred` — `𝔼Xᵢ = 𝔼Yᵢ = 0` and `pᵢ ≡ 0` for a centred
  initial datum on every grid, and `sec8_riccati_centred_hypotheses` — its hypotheses hold at the parameters of Table 1,
  with a Gaussian initial datum.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §6.1.1, the affine relation `Yᵢ = Pᵢ Xᵢ + pᵢ`. -/
theorem sec8_riccati_affine : APosteriori.PaperSpec.sec8_riccati_affine.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ Pr Θ hβ₁
    hβ₂ hl hc hs hf i
  obtain rfl := HLinearBase.eq_riccatiMat_of_rec hl hc
  exact HVecTuple.exists_Y_ae_eq_riccatiMat_of_benchCoeffs hβ₁ hβ₂ hs hf i

/-- §6.1.1, the feedback systems. -/
theorem sec8_riccati_feedback : APosteriori.PaperSpec.sec8_riccati_feedback.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ Pr Θ hβ₁
    hβ₂ hl hc hs hf i
  obtain rfl := HLinearBase.eq_riccatiMat_of_rec hl hc
  filter_upwards [HVecTuple.feedbackZ_of_benchCoeffs hβ₁ hβ₂ hs hf i,
    HVecTuple.feedbackU_of_benchCoeffs hβ₁ hβ₂ hs hf i] with ω h1 h2
  exact ⟨h1, h2⟩

/-- §6.1.1, the explicit feedback. -/
theorem sec8_riccati_feedback_explicit :
    APosteriori.PaperSpec.sec8_riccati_feedback_explicit.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ Pr Θ hβ₁
    hβ₂ hl hc hs hf i
  obtain rfl := HLinearBase.eq_riccatiMat_of_rec hl hc
  exact HVecTuple.feedback_explicit_of_benchCoeffs hβ₁ hβ₂ hs hf i

/-- §6.1.1, unique solvability of the feedback systems. -/
theorem sec8_riccati_solvable : APosteriori.PaperSpec.sec8_riccati_solvable.{v} := by
  intro E _ ν T N _ hτ n m d G β₁ β₂ σ₀ h₀ Pr hβ₁ hβ₂ hl hc i
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain rfl := HLinearBase.eq_riccatiMat_of_rec hl hc
  exact ⟨HLinearBase.posSemidef_riccatiMat_mul_transpose
      (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) hβ₁ hβ₂ i.succ,
    fun x hx => HLinearBase.one_le_of_mem_spectrum_one_add_smul_riccatiMat
      (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) hβ₁ hβ₂ hβ₁ i.succ hx,
    HLinearBase.existsUnique_feedbackZ (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) hβ₁ hβ₂
      i.succ _,
    HLinearBase.existsUnique_feedbackU (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) hβ₁ hβ₂
      i.succ h₀⟩

/-- **The hypotheses of §6.1.1 hold at the parameters of Table 1.** Over a probability space
carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ` (one mark, `ν(E) = 1`), with `𝒢₀ = ⊥` and
`T = 1`, for some number `N` of steps the linear benchmark at `n = m = 1`, `G = 1`,
`ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2` has an exact discrete solution, and the matrix
Riccati recursion has a solution with positive entries, so the integrands
`(1 + β₁ P_{i+1})⁻¹ P_{i+1} (σ₀, h₀)` are not zero. -/
theorem sec8_riccati_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Pr : Fin (N + 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Pr (Fin.last N) = 1
      ∧ (∀ i : Fin N, Pr i.castSucc
          = (1 + (1 * (1 / (N : ℝ))) • (Pr i.succ * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ))⁻¹
            * (Pr i.succ + (1 * (1 / (N : ℝ))) • 1))
      ∧ Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
          (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 1
      ∧ ∀ k, 0 < Pr k 0 0 := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θ, hs, hf⟩ :=
    exists_benchSolution_of_measure (Measure.dirac (0 : ℝ)) (abar := 1 / 5) (cbar := 1 / 5)
      (Gbar := 1 / 5) (EuclideanSpace.single (0, 0) (1 / 2))
      (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      (by norm_num) (by norm_num)
  have hA := fullRicRec_pos (τ := 1 / (N : ℝ)) hτ.le zero_le_one zero_le_one (N := N)
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ,
    fun k => fullRicRec (1 / N) 1 1 N k • 1, Θ, ?_, fun i => ?_, hs, hf, fun k => ?_⟩
  · simp only [fullRicRec, Fin.reverseInduction_last, one_smul]
  · have hne : 1 + 1 * (1 / (N : ℝ)) * fullRicRec (1 / N) 1 1 N i.succ ≠ 0 := by
      have := hA i.succ
      positivity
    have hrec : fullRicRec (1 / N) 1 1 N i.castSucc = (fullRicRec (1 / N) 1 1 N i.succ
        + 1 / N * 1) / (1 + 1 / N * 1 * fullRicRec (1 / N) 1 1 N i.succ) := by
      simp only [fullRicRec, Fin.reverseInduction_castSucc]
    dsimp only
    rw [riccati_step_scalar hne, hrec]
    congr 1
    ring
  · simpa using hA k

/-- §6.1.1, the centred benchmark has no offset. -/
theorem sec8_riccati_centred : APosteriori.PaperSpec.sec8_riccati_centred.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Pr Θ
    habar hcbar hGbar hβ₁ hβ₂ _ _ hξ0 hl hrec hs hf hX0
  obtain rfl := HLinearBase.eq_riccatiMat_of_rec hl hrec
  have h0 : ∀ a, ∫ ω, (Θ.fwd a).X 0 ω ∂P = 0 := fun a => by
    rw [integral_congr_ae (hX0 a)]
    exact hξ0 a
  obtain ⟨hx, hy⟩ := HVecTuple.integral_eq_zero_of_centred_of_nonneg habar hβ₁ (by linarith)
    (by linarith) hs hf h0
  exact ⟨fun i a => hx a i, fun i c => hy c i, fun i c =>
    HVecTuple.Y_ae_eq_riccatiMat_of_centred_of_nonneg habar hcbar hGbar hβ₁ hβ₂ hs hf h0 i c⟩

/-- §6.1.1, the matrices inverted in the exact discrete reference are invertible. -/
theorem sec8_riccati_invertible : APosteriori.PaperSpec.sec8_riccati_invertible := by
  intro T N _ hτ n m G β₁ β₂ Pr hβ₁ hβ₂ hl hc i
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain rfl := HLinearBase.eq_riccatiMat_of_rec hl hc
  have hunit : ∀ {c : ℝ}, 0 ≤ c →
      IsUnit (1 + c • (riccatiMat G β₁ β₂ (T / N) N i.succ * Gᵀ)) := fun {c} hc0 => by
    rw [← spectrum.zero_notMem_iff ℝ]
    intro h0
    have := HLinearBase.one_le_of_mem_spectrum_one_add_smul_riccatiMat
      (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) hβ₁ hβ₂ hc0 i.succ h0
    linarith
  exact ⟨hunit (mul_nonneg hβ₁ hτ.le), hunit hβ₁⟩

/-- **The hypotheses of the zero offset hold at the reported parameters.** Over a probability
space carrying a Lévy driver with `d = 1`, `ν = δ₀` on `ℝ` (one mark, `ν(E) = 1`) and a standard
Gaussian `ξ` independent of the driver, with `𝒢₀ = σ(ξ)` and `T = 1`: for the linear benchmark at
`n = m = 1`, `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2` (Table 1, §6.1.1),
`ξ` is a centred square-integrable `𝒢₀`-measurable initial datum, and on grids of every fineness
there is an exact discrete solution started at `ξ`, with a solution of the Riccati recursion. -/
theorem sec8_riccati_centred_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (ξ : Ω → ℝ),
      HasLaw ξ (gaussianReal 0 1) P ∧ MemLp ξ 2 P ∧ StronglyMeasurable[𝒢₀] ξ
      ∧ ∫ ω, ξ ω ∂P = 0
      ∧ ∀ τ₀ > 0, ∃ (N : ℕ) (_ : NeZero N) (hτ : 0 < (1 : ℝ) / N), (1 : ℝ) / N ≤ τ₀
        ∧ ∃ (Pr : Fin (N + 1) → Matrix (Fin 1) (Fin 1) ℝ)
          (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
          Pr (Fin.last N) = 1
          ∧ (∀ i : Fin N, Pr i.castSucc
              = (1 + (1 * (1 / (N : ℝ))) • (Pr i.succ * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ))⁻¹
                * (Pr i.succ + (1 * (1 / (N : ℝ))) • 1))
          ∧ Θ.IsScheme
          ∧ Θ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (1 / 5) (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
              (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 1
          ∧ ∀ a, (Θ.fwd a).X 0 = fun ω => ξ ω := by
  obtain ⟨Ω, _, P, _, D, ξ, hξm, hξlaw, hind⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) (X₀ : Ω → ℝ),
        Measurable X₀ ∧ HasLaw X₀ (gaussianReal 0 1) P ∧
          Indep (MeasurableSpace.comap X₀ inferInstance) (⨆ t, D.filtration t) P :=
    LevyDriver.exists_gaussianInitial 1 ℝ (Measure.dirac (0 : ℝ)) 0 1
  have h𝒢₀ : MeasurableSpace.comap ξ inferInstance ≤ ‹MeasurableSpace Ω› := hξm.comap_le
  have hξ𝒢 : StronglyMeasurable[MeasurableSpace.comap ξ inferInstance] ξ :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hξ2 : MemLp ξ 2 P := by
    have h := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2
    rw [← hξlaw.map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hξm.aemeasurable).mp h
  have hξ0 : ∫ ω, ξ ω ∂P = 0 := by
    have h := integral_map (μ := P) hξm.aemeasurable
      (aestronglyMeasurable_id (μ := Measure.map ξ P))
    rw [hξlaw.map_eq] at h
    simp only [id] at h
    rw [integral_id_gaussianReal] at h
    exact h.symm
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 := by
    rw [Matrix.rank_one, Fintype.card_fin, min_self]
  have hdet : (1 / 5 : ℝ) ^ 2 * (MVFBSDEJ.WellPosedness.System.sMin
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4 < (1 + 1 / 5) * 1 := by
    rw [sMin_one]
    norm_num
  refine ⟨Ω, MeasurableSpace.comap ξ inferInstance, inferInstance, P, inferInstance, D, h𝒢₀, hind,
    ξ, hξlaw, hξ2, hξ𝒢, hξ0, fun τ₀ hτ₀ => ?_⟩
  obtain ⟨hJ, hc, hN⟩ := Spec.bench_nodeHyps (ν := Measure.dirac (0 : ℝ))
    (ℱ := MVFBSDEJ.WellPosedness.Enlarged.enlJoint (MeasurableSpace.comap ξ inferInstance) D
      h𝒢₀) (P := P) (T := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 1 / 5) (cbar := 1 / 5) (Gbar := 1 / 5)
    (β₁ := 1) (β₂ := 1) (σ₀ := EuclideanSpace.single (0, 0) (1 / 2))
    (h₀ := Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
    (d := 1) one_pos hI one_pos zero_le_one (fun h => absurd h (lt_irrefl 1)) (by norm_num) hdet
  have hτ₁0 := apostMesh_pos (L := max (benchLip (d := 1) (Measure.dirac (0 : ℝ))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) 1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 5))) hI one_ne_zero one_ne_zero zero_le_one hc
  set τ₁ := apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max (benchLip (d := 1) (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
      1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5))) 1 1
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) 1 1))
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) 1 1)) with hτ₁
  have hmin : 0 < min τ₀ τ₁ := lt_min hτ₀ hτ₁0
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / min τ₀ τ₁)
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hmin).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hmin hNpos).mp hN').le
  obtain ⟨Θ, hs, hf, h0, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl
    (MeasurableSpace.comap ξ inferInstance) D h𝒢₀ hind hτ hI one_ne_zero one_ne_zero hc (hN N) hJ
    (hτs.trans (min_le_right _ _)) (ξ₀ := fun _ => ξ) (fun _ => hξ2) fun _ =>
      hξ𝒢.mono (MVFBSDEJ.WellPosedness.Enlarged.le_enlJoint_zero
        (𝒢₀ := MeasurableSpace.comap ξ inferInstance) (D := D) (h𝒢₀ := h𝒢₀))
  exact ⟨N, inferInstance, hτ, hτs.trans (min_le_left _ _),
    riccatiMat (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (1 / (N : ℝ)) N, Θ, riccatiMat_last _ _ _ _,
    fun i => riccatiMat_castSucc _ _ _ i, hs, hf, h0⟩

end APosteriori.Acceptance
