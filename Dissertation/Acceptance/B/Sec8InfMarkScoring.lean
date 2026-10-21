/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8InfMarkScoring
import Dissertation.Aposteriori.TruncatedScoring
import Dissertation.Aposteriori.IntegrandEffectivity
import Dissertation.Aposteriori.HVecBenchmark
import Dissertation.Aposteriori.HVecExistence
import Dissertation.Aposteriori.HVecEnlExistence
import Dissertation.Aposteriori.HVecEnlTheorems
import Dissertation.Aposteriori.BenchmarkInfActivity

/-!
# §8.1.5 of the a-posteriori paper: proofs for truncation-only scoring

The two sides of Remark 8.1 for any grid increments isometric up to `τ` and orthogonal to the
past (`CoupledFBSDEJ.HVecCand.Dpi_Epi_bench_one`) give `Dπ` and both estimators in the energy of
the perturbation, which is `‖v‖² S`; the energy of the mark shape is `Λ |w|²` in `L²(ν)` and
`wᵀ (ΛI − Σ(η)) w` in `L²(ν_η)`. The truncated increments of the witness are the increments of the
Lévy driver at the integrands extended by zero from `(η, ∞)`.

## Main statements

* `Dissertation.Acceptance.B.sec8_infmark_truncated_scoring` — the matched and the truncated
  estimators and the inflation of the off-profile ratio.
* `Dissertation.Acceptance.B.sec8_infmark_truncated_scoring_hypotheses` — its hypotheses hold at
  `Λ = 1`, `η = 10⁻³`, `T = 1`, the off-profile direction `q₂` with coefficients `aᵢ = 1`, over a
  Lévy driver of mark measure `ν` and its truncated increments.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori Dissertation.Aposteriori.Spec
  Dissertation.WellPosedness.Enlarged LevyStochCalc.Driver

universe u

/-- §8.1.5, truncation-only scoring against matched scoring. -/
theorem sec8_infmark_truncated_scoring : PaperSpec.B.sec8_infmark_truncated_scoring.{u} := by
  intro Ω mΩ P _ ℱ Λ η T N _ hΛ hη hη1 hT D Dη hDτ hD hDητ hDη abar cbar Gbar β₁ β₂ σ₀ h₀ h₀η
    ξ₀ w v vη a Θπ Θ Θπη Θη hv hvη hπ hfπ hξ hX hY hM hZ hπη hfπη hξη hXη hYη hMη hZη
  obtain ⟨hDpi, hE⟩ := HVecCand.Dpi_Epi_bench_one hT hD hπ hfπ hξ Θ hX hY hM
  obtain ⟨-, hEη⟩ := HVecCand.Dpi_Epi_bench_one hT hDη hπη hfπη hξη Θη hXη hYη hMη
  have e1 := sum_integral_norm_sq_of_shift (μ := P) D.τ Θ.Z (fun c => (Θπ.bwd c).Z) a v hZ
  have e2 := sum_integral_norm_sq_of_shift (μ := P) Dη.τ Θη.Z (fun c => (Θπη.bwd c).Z) a vη hZη
  have hn1 := norm_sq_shape_nuInf hΛ.le w v hv
  have hn2 := norm_sq_shape_nuInf_restrict hΛ.le hη w vη hvη
  dsimp only
  rw [hDpi, hE, hEη, e1, e2, hn1, hn2, hDτ, hDητ]
  set S := ∑ i, T / N * ∫ ω, a i ω ^ 2 ∂P
  refine ⟨by ring, by ring, by ring, fun j hj => ?_⟩
  subst hj
  have h1 : (Pi.single j 1 : Fin 4 → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp
  have h2 : (Pi.single j 1 : Fin 4 → ℝ) ⬝ᵥ ((Λ • (1 : Matrix (Fin 4) (Fin 4) ℝ)
      - markGram (nuInf Λ) (Set.Ioc 0 η) 4) *ᵥ Pi.single j 1)
      = Λ - markGram (nuInf Λ) (Set.Ioc 0 η) 4 j j := by
    simp [Matrix.mulVec_single, Matrix.sub_apply, Matrix.one_apply_eq]
  rw [h1, h2]
  set σ := markGram (nuInf Λ) (Set.Ioc 0 η) 4 j j
  rcases eq_or_ne S 0 with hS | hS
  · simp [hS]
  rcases eq_or_ne (Λ - σ) 0 with hσ | hσ
  · simp [hσ]
  have hb : 1 + β₁ ^ 2 ≠ 0 := by positivity
  field_simp

/-- **The hypotheses of the truncation-only scoring statement hold** at `Λ = 1`,
`η = 10⁻³`, `T = 1`: over a probability space carrying a Lévy driver of mark measure `ν`, with the
filtration of the enlarged basis, for some number `N` of steps, the grid drivers of the Lévy
driver and its truncated increments (the increments at the integrands extended by zero from
`(η, ∞)`) carry exact discrete solutions of the scalar linear benchmark with `ā = 0`,
`c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = 1/2`, the jump floor `h₀ = χ_∞ / 2` over `ν` and its
restriction over `ν_η`, and initial datum `0`; the candidates have the jump integrands shifted by
the off-profile direction `q₂` with coefficients `aᵢ = 1`, so that `S = 1 > 0`. -/
theorem sec8_infmark_truncated_scoring_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›) (N : ℕ) (_ : NeZero N)
      (D : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (nuInf 1))))
      (Dη : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin 1)
        × Lp ℝ 2 ((nuInf 1).restrict (Set.Ioi (1 / 1000))))))
      (h₀η : Lp (EuclideanSpace ℝ (Fin 1)) 2 ((nuInf 1).restrict (Set.Ioi (1 / 1000))))
      (v : Lp ℝ 2 (nuInf 1)) (vη : Lp ℝ 2 ((nuInf 1).restrict (Set.Ioi (1 / 1000))))
      (Θπ : HVecTuple D 1 1) (Θ : HVecCand D 1 1) (Θπη : HVecTuple Dη 1 1)
      (Θη : HVecCand Dη 1 1),
      (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1
      ∧ D.τ = 1 / N ∧ D.LeFiltration ℱ 1 ∧ Dη.τ = 1 / N ∧ Dη.LeFiltration ℱ 1
      ∧ h₀η =ᵐ[(nuInf 1).restrict (Set.Ioi (1 / 1000))]
          h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))
      ∧ v =ᵐ[nuInf 1]
          (fun e => ∑ k, (Pi.single 2 1 : Fin 4 → ℝ) k * weightedFeature k e)
      ∧ vη =ᵐ[(nuInf 1).restrict (Set.Ioi (1 / 1000))]
          (fun e => ∑ k, (Pi.single 2 1 : Fin 4 → ℝ) k * weightedFeature k e)
      ∧ Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (nuInf 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2))
          (h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)))) 1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) ∧ (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ (∀ c i ω, Θ.Z c i ω = (Θπ.bwd c).Z i ω
          + WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
            (fun (_ : Fin N) (_ : Ω) => (1 : ℝ)) i ω • v))
      ∧ Θπη.IsScheme
      ∧ Θπη.Follows (benchCoeffs ((nuInf 1).restrict (Set.Ioi (1 / 1000)))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1
          (EuclideanSpace.single (0, 0) (1 / 2)) h₀η) 1
      ∧ (∀ a, (Θπη.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∀ a k, Θη.X a k =ᵐ[P] (Θπη.fwd a).X k) ∧ (∀ c k, Θη.Y c k =ᵐ[P] (Θπη.bwd c).Y k)
      ∧ (∀ c k, Θη.M c k =ᵐ[P] (Θπη.bwd c).M k)
      ∧ (∀ c i ω, Θη.Z c i ω = (Θπη.bwd c).Z i ω
          + WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)),
            (fun (_ : Fin N) (_ : Ω) => (1 : ℝ)) i ω • vη))
      ∧ 0 < ∑ i : Fin N, 1 / (N : ℝ) * ∫ ω, (fun (_ : Fin N) (_ : Ω) => (1 : ℝ)) i ω ^ 2 ∂P := by
  obtain ⟨Ω, _, P, _, hL⟩ := LevyDriver.exists 1 ℝ (nuInf 1)
  obtain ⟨L⟩ : Nonempty (LevyDriver.{0, 0, 0} P 1 (nuInf 1)) := hL
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, L.filtration t) P := indep_bot_left _
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 := by
    rw [Matrix.rank_one, Fintype.card_fin, min_self]
  have hs : MeasurableSet (Set.Ioi (1 / 1000 : ℝ)) := measurableSet_Ioi
  set σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1) := EuclideanSpace.single (0, 0) (1 / 2)
  set h₀ := h0Inf 1 (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))
  set h₀η : Lp (EuclideanSpace ℝ (Fin 1)) 2 ((nuInf 1).restrict (Set.Ioi (1 / 1000))) :=
    ((Lp.memLp h₀).restrict (Set.Ioi (1 / 1000))).toLp h₀
  obtain ⟨hJ, hc, hN⟩ := bench_nodeHyps (ν := nuInf 1)
    (ℱ := enlJoint ⊥ L bot_le) (P := P) (T := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 0) (cbar := 1 / 5) (Gbar := 1 / 5)
    (β₁ := 1) (β₂ := 1) (σ₀ := σ₀) (h₀ := h₀) (d := 1) one_pos hI
    one_pos zero_le_one (fun h => absurd h (lt_irrefl 1)) (by norm_num) (by norm_num)
  obtain ⟨hJη, hcη, hNη⟩ := bench_nodeHyps (ν := (nuInf 1).restrict (Set.Ioi (1 / 1000)))
    (ℱ := enlJoint ⊥ L bot_le) (P := P) (T := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 0) (cbar := 1 / 5) (Gbar := 1 / 5)
    (β₁ := 1) (β₂ := 1) (σ₀ := σ₀) (h₀ := h₀η) (d := 1) one_pos hI
    one_pos zero_le_one (fun h => absurd h (lt_irrefl 1)) (by norm_num) (by norm_num)
  set b := min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1)
  set L₁ := max (benchLip (d := 1) (nuInf 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1)
    (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5))
  set L₂ := max (benchLip (d := 1) ((nuInf 1).restrict (Set.Ioi (1 / 1000)))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5))
  have hw₁ := wpMesh_pos (L := L₁) hI one_ne_zero one_ne_zero zero_le_one hc
  have hw₂ := wpMesh_pos (L := L₂) hI one_ne_zero one_ne_zero zero_le_one hcη
  set τ₀ := min (wpMesh (1 : Matrix (Fin 1) (Fin 1) ℝ) L₁ 1 1 b b)
    (wpMesh (1 : Matrix (Fin 1) (Fin 1) ℝ) L₂ 1 1 b b)
  have hτ₀ : 0 < τ₀ := lt_min hw₁ hw₂
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / τ₀)
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs : (1 : ℝ) / N ≤ τ₀ := ((one_div_lt hτ₀ hNpos).mp hN').le
  have hD : (levyL2GridDriversEnl ⊥ L bot_le hind₀ hτ N).LeFiltration (enlJoint ⊥ L bot_le) 1 :=
    levyL2GridDriversEnl_leFiltration ⊥ L bot_le hind₀ hτ
  have hNT : (N : ℝ) * (levyL2GridDriversEnl ⊥ L bot_le hind₀ hτ N).τ ≤ 1 :=
    (natCast_mul_levyL2GridDriversEnl_τ ⊥ L bot_le hind₀ hτ).le
  have hDτ : (levyL2GridDriversEnl ⊥ L bot_le hind₀ hτ N).τ = 1 / N :=
    levyL2GridDriversEnl_τ ⊥ L bot_le hind₀ hτ N
  generalize levyL2GridDriversEnl ⊥ L bot_le hind₀ hτ N = D at hD hNT hDτ
  set ι := LinearIsometry.withLpProdMap 2
    (LinearIsometry.id : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))
    (extendByZeroL2 (nuInf 1) hs)
  have hDη := hD.restrictIntegrand ι
  have hDητ : (D.restrictIntegrand ι).τ = 1 / N := (D.restrictIntegrand_τ ι).trans hDτ
  have hNTη : (N : ℝ) * (D.restrictIntegrand ι).τ ≤ 1 := by
    rw [D.restrictIntegrand_τ ι]
    exact hNT
  generalize D.restrictIntegrand ι = Dη at hDη hDητ hNTη
  obtain ⟨Θπ, hs₁, hf₁, h0₁⟩ := HVecTuple.exists_isScheme_follows hI one_ne_zero one_ne_zero hc
    zero_le_one (hN N) hJ hD hNT (by rw [hDτ]; exact hτs.trans (min_le_left _ _))
    (ξ₀ := fun _ _ => (0 : ℝ)) (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  obtain ⟨Θπη, hs₂, hf₂, h0₂⟩ := HVecTuple.exists_isScheme_follows hI one_ne_zero one_ne_zero hcη
    zero_le_one (hNη N) hJη hDη hNTη (by rw [hDητ]; exact hτs.trans (min_le_right _ _))
    (ξ₀ := fun _ _ => (0 : ℝ)) (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  set v := (memLp_weightedFeature 1 2).toLp (weightedFeature 2)
  set vη := ((memLp_weightedFeature 1 2).restrict (Set.Ioi (1 / 1000 : ℝ))).toLp
    (weightedFeature 2)
  have hsum : (fun e => ∑ k, (Pi.single 2 1 : Fin 4 → ℝ) k * weightedFeature k e)
      = weightedFeature 2 := by
    funext e
    simp [Pi.single_apply]
  refine ⟨Ω, inferInstance, P, inferInstance, enlJoint ⊥ L bot_le, N, inferInstance, D, Dη, h₀η,
    v, vη, Θπ, Θπ.cand.shiftZ fun _ => WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ) • v),
    Θπη, Θπη.cand.shiftZ fun _ => WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ) • vη),
    by norm_num, by norm_num, by norm_num, zero_le_one, hDτ, hD, hDητ, hDη, ?_, ?_, ?_, hs₁, hf₁,
    fun a => EventuallyEq.of_eq (h0₁ a), fun _ _ => EventuallyEq.rfl,
    fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl, fun _ _ _ => rfl, hs₂, hf₂,
    fun a => EventuallyEq.of_eq (h0₂ a), fun _ _ => EventuallyEq.rfl,
    fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl, fun _ _ _ => rfl, ?_⟩
  · exact MemLp.coeFn_toLp _
  · rw [hsum]
    exact MemLp.coeFn_toLp _
  · rw [hsum]
    exact MemLp.coeFn_toLp _
  · simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel hNpos.ne']
    exact one_pos

end Dissertation.Acceptance.B
