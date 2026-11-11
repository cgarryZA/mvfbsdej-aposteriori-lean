/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9ExtraTwoSided
import APosteriori.EstimatorScaling
import APosteriori.Acceptance.Sec8Riccati
import APosteriori.Acceptance.Sec8MMode

/-!
# §7.1.1 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec9_twosided_scaling` — `Dπ` and `Eπ` scale with `ε²`, and
  `sec9_twosided_scaling_hypotheses` — its hypotheses hold at the benchmark of Theorem 4.1 with a
  nonzero Brownian shift scaled by `1/2`.
* `APosteriori.Acceptance.sec9_sigma0_zero` — at `σ₀ = 0` the exact Brownian integrand vanishes,
  and `sec9_sigma0_zero_hypotheses` — its hypotheses hold at the base data with `σ₀ = 0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §7.1.1, the population quantities `Dπ` and `Eπ` scale with `ε²`. -/
theorem sec9_twosided_scaling : APosteriori.PaperSpec.sec9_twosided_scaling.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ₁
    Θε ε hπ hfπ hξ hX hY hZ hM
  have hD : Θε.Dpi Θπ.cand = ε ^ 2 * Θ₁.Dpi Θπ.cand :=
    HVecCand.Dpi_smul_sub Θπ.cand Θ₁ Θε hX hY hZ hM
  have hE := HVecCand.Epi_bench_smul_sub (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπ hfπ hξ Θ₁ Θε hX hY hZ hM
  refine ⟨hD, hE, fun hε => ?_⟩
  rw [hD, hE, mul_div_mul_left _ _ (pow_ne_zero 2 hε)]

/-- **The hypotheses of the amplitude independence hold, with a nonzero perturbation.** At an
exact solution of the benchmark of `sec4_hypotheses` (`G = 1`, `ā = c̄ = ḡ = 1/5`,
`κ_F = κ_B = 1`, `σ₀ = h₀ = 1/2`, `T = 1`), with its own initial value as the datum, the candidate
`Θ¹` whose Brownian integrand is shifted by `1` and the candidate `Θᵉ` whose Brownian integrand is
shifted by `1/2` satisfy `Θᵉ = Θπ + ε (Θ¹ − Θπ)` at `ε = 1/2`, and `Dπ(Θ¹) = 1`. -/
theorem sec9_twosided_scaling_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (ξ₀ : Fin 1 → Ω → ℝ)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
      (Θ₁ Θε : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1) (ε : ℝ),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
          (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a)
      ∧ (∀ a k, Θε.X a k =ᵐ[P] fun ω => (Θπ.fwd a).X k ω + ε * (Θ₁.X a k ω - (Θπ.fwd a).X k ω))
      ∧ (∀ c k, Θε.Y c k =ᵐ[P] fun ω => (Θπ.bwd c).Y k ω + ε * (Θ₁.Y c k ω - (Θπ.bwd c).Y k ω))
      ∧ (∀ c i, Θε.Z c i =ᵐ[P] fun ω =>
          (Θπ.bwd c).Z i ω + ε • (Θ₁.Z c i ω - (Θπ.bwd c).Z i ω))
      ∧ (∀ c k, Θε.M c k =ᵐ[P] fun ω => (Θπ.bwd c).M k ω + ε * (Θ₁.M c k ω - (Θπ.bwd c).M k ω))
      ∧ ε ^ 2 ≠ 1 ∧ Θ₁.Dpi Θπ.cand = 1 := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, C, N, _, hτ, Θπ, -, hC, hs, hf, -⟩ :=
    sec8_Mmode_hypotheses
  subst hC
  set ζ : Fin 1 → WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ))) :=
    fun _ => WithLp.toLp 2 (EuclideanSpace.single 0 1, 0) with hζ
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, N, inferInstance, hτ,
    fun a => (Θπ.fwd a).X 0, Θπ, Θπ.cand.shiftZ ζ, Θπ.cand.shiftZ ((1 / 2 : ℝ) • ζ), 1 / 2, hs, hf,
    fun _ => EventuallyEq.rfl, fun a k => Eventually.of_forall fun ω => ?_,
    fun c k => Eventually.of_forall fun ω => ?_, fun c i => Eventually.of_forall fun ω => ?_,
    fun c k => Eventually.of_forall fun ω => ?_, by norm_num, ?_⟩
  · change (Θπ.fwd a).X k ω
      = (Θπ.fwd a).X k ω + 1 / 2 * ((Θπ.fwd a).X k ω - (Θπ.fwd a).X k ω)
    ring
  · change (Θπ.bwd c).Y k ω
      = (Θπ.bwd c).Y k ω + 1 / 2 * ((Θπ.bwd c).Y k ω - (Θπ.bwd c).Y k ω)
    ring
  · change (Θπ.bwd c).Z i ω + ((1 / 2 : ℝ) • ζ) c = (Θπ.bwd c).Z i ω
      + (1 / 2 : ℝ) • (((Θπ.bwd c).Z i ω + ζ c) - (Θπ.bwd c).Z i ω)
    rw [add_sub_cancel_left, Pi.smul_apply]
  · change (Θπ.bwd c).M k ω
      = (Θπ.bwd c).M k ω + 1 / 2 * ((Θπ.bwd c).M k ω - (Θπ.bwd c).M k ω)
    ring
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h := (HVecCand.Dpi_Epi_bench_one_shiftZ zero_le_one
      (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hs hf
      (fun _ => EventuallyEq.rfl) ζ).1
    rw [h, Fin.sum_univ_one, hζ, HVecCand.norm_brownianShift_sq, PiLp.norm_single, norm_one,
      levyL2GridDriversEnl_τ]
    field_simp

/-- §7.1.1, at `σ₀ = 0` the exact Brownian integrand vanishes. -/
theorem sec9_sigma0_zero : APosteriori.PaperSpec.sec9_sigma0_zero.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n m G abar cbar Gbar β₁ β₂ h₀ Θ hβ₁ hβ₂
    hs hf i
  filter_upwards [(sec8_riccati_feedback_explicit.{u, v, w} 𝒢₀ ν P D h𝒢₀ hind₀ T N hτ G abar cbar
    Gbar β₁ β₂ 0 h₀ (riccatiMat G β₁ β₂ (T / N) N) Θ hβ₁ hβ₂ (riccatiMat_last _ _ _ _)
    (fun i => riccatiMat_castSucc _ _ _ i) hs hf i)] with ω hω
  intro c j
  have h := congrFun (congrFun hω.1 c) j
  simpa [Matrix.mul_apply] using h

/-- **The hypotheses of zero exogenous diffusion hold at the base data with `σ₀ = 0`.** Over a
probability space carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ` (one mark), with
`𝒢₀ = ⊥` and `T = 1`, for some number `N` of steps the linear benchmark at `n = m = 1`, `G = 1`,
`ā = c̄ = ḡ = 1/5`, `κ_F = κ_B = 1`, `σ₀ = 0`, `h₀ = 1/2` has an exact discrete solution. -/
theorem sec9_sigma0_zero_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θ.IsScheme
      ∧ Θ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
          (1 / 5) (1 / 5) 1 1 0
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 1 := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θ, hs, hf⟩ :=
    exists_benchSolution_of_measure (Measure.dirac (0 : ℝ)) (abar := 1 / 5) (cbar := 1 / 5)
      (Gbar := 1 / 5) 0
      (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      (by norm_num) (by norm_num)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θ, hs, hf⟩

end APosteriori.Acceptance
