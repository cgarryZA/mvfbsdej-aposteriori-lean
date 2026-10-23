/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9Matched
import APosteriori.ResidualShares
import APosteriori.EstimatorScaling
import APosteriori.HVecEnlTheorems
import APosteriori.Acceptance.Sec8MMode
import APosteriori.MonteCarloScaling

/-!
# §7.1.7 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec9_matched_shares` — the four residual terms of an integrand-only
  perturbation are `0`, `0`, `β₁² A`, `A`.
* `APosteriori.Acceptance.sec9_matched_predictions` — the predicted effectivities
  `1/1.09 ≃ 0.9174` and `1/5 = 0.2`.
* `APosteriori.Acceptance.sec9_matched_scaling` — on shared paths the Monte Carlo estimates
  `D̂π` and `Êπ` scale with `ε²`.
* `APosteriori.Acceptance.sec9_matched_M_only` — the four residual terms of an M-only
  perturbation are `0`, `0`, `0`, `E|M̂_N|²`.
* `APosteriori.Acceptance.sec9_matched_shares_hypotheses`,
  `APosteriori.Acceptance.sec9_matched_M_only_hypotheses` — at the benchmark of
  Theorem 4.1, an exact solution with a nonzero constant shift of its Brownian integrand, and an
  exact solution with its Gaussian initial datum and a nonzero admissible martingale
  perturbation.
* `APosteriori.Acceptance.sec9_matched_scaling_hypotheses` — on one path with a nonzero realised
  Brownian increment, the zero exact tuple of a benchmark with zero floors, a nonzero shift of its
  Brownian integrand and the same shift scaled by `1/2`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System
  LevyStochCalc.Driver

universe u v w

/-- §7.1.7, the residual shares of an integrand-only perturbation. -/
theorem sec9_matched_shares : APosteriori.PaperSpec.sec9_matched_shares.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ hπ hfπ
    hξ hX hY hM
  exact HVecCand.Epi_terms_bench_one (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπ hfπ hξ Θ hX hY hM

/-- §7.1.7, the predicted effectivities. -/
theorem sec9_matched_predictions : APosteriori.PaperSpec.sec9_matched_predictions := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [abs_lt]
  constructor <;> norm_num

/-- §7.1.7, the quadratic scaling of the Monte Carlo estimates on shared paths. -/
theorem sec9_matched_scaling : APosteriori.PaperSpec.sec9_matched_scaling.{v} := by
  intro E _ ν _ _ P N n m d _ T G abar cbar Gbar β₁ β₂ σ₀ h₀ incr ξ₀ mπ mπT Θπ Θ₁ Θε ε hπ hX hY
    hZ hM
  have hL : PathCand.LineComb Θπ Θ₁ Θε ε := ⟨hX, hY, hZ, hM⟩
  have hD := PathCand.trueError_lineComb hL (T / N)
  have hE := PathCand.cvEstimate_lineComb
    (PathCand.affineAtDirac_bench G abar cbar Gbar β₁ β₂ σ₀ h₀) hπ hL
  refine ⟨hD, hE, fun target ht hpos hε => ?_, fun hε => ?_⟩
  · rw [hD, hε, Real.sq_sqrt (div_nonneg ht hpos.le), div_mul_cancel₀ _ hpos.ne']
  · rw [hD, hE, mul_div_mul_left _ _ (pow_ne_zero 2 hε)]

/-- §7.1.7, the martingale channel contributes only to the backward cumulative residual. -/
theorem sec9_matched_M_only : APosteriori.PaperSpec.sec9_matched_M_only.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T _ N _ hτ C ξ₀ Θπ Θ hs hf hξ hM hX hY hZ
  obtain ⟨e0, eT, eX, eY⟩ := HVecCand.Epi_terms_of_eq_XYZ hs hf hξ Θ (funext hX) (funext hY)
    (funext hZ)
  refine ⟨e0, eT, eX, eY.trans (Finset.sum_congr rfl fun c _ => integral_congr_ae ?_)⟩
  filter_upwards [hM c (Fin.last N)] with ω hω
  change (Θ.M c (Fin.last N) ω - (Θπ.bwd c).M (Fin.last N) ω) ^ 2 = _
  rw [hω, Pi.zero_apply, sub_zero]

/-- **The hypotheses of `sec9_matched_shares` hold, with a nonzero perturbation.** At an exact
solution of the benchmark of `sec4_hypotheses`, with its own initial value as the datum, the
candidate whose Brownian integrand is shifted by `1` has the states and the martingale of the
exact solution and the perturbation energy `A = 1`. -/
theorem sec9_matched_shares_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (ξ₀ : Fin 1 → Ω → ℝ)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
          (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a)
      ∧ (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) ∧ (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ ∑ i, 1 / (N : ℝ) * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P = 1 := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, C, N, _, hτ, Θπ, -, hC, hs, hf, -⟩ :=
    sec8_Mmode_hypotheses
  subst hC
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, N, inferInstance, hτ,
    fun a => (Θπ.fwd a).X 0, Θπ,
    Θπ.cand.shiftZ fun _ => WithLp.toLp 2 (EuclideanSpace.single 0 1, 0), hs, hf,
    fun _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl,
    fun _ _ => EventuallyEq.rfl, ?_⟩
  have e := Θπ.cand.sum_integral_norm_shiftZ_sub
    (fun _ => (WithLp.toLp 2 (EuclideanSpace.single 0 1, 0) :
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ)))))
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  change ∑ i, (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ * _ = _
  refine e.trans ?_
  rw [HVecCand.norm_brownianShift_sq, PiLp.norm_single, norm_one]
  simp only [levyL2GridDriversEnl_τ, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one]
  exact mul_one_div_cancel hN.ne'

/-- The points of the tuple space are measurable. -/
local instance instMeasurableSingletonClassTupleH {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {n m d : ℕ} : MeasurableSingletonClass (TupleH ν n m d) :=
  inferInstance

/-- **The hypotheses of `sec9_matched_scaling` hold, with a nonzero perturbation direction.** On
one sample path of one step of length `τ = 1`, with the mark measure `δ₀`, the realised increment
`(z, u) ↦ z₀` of the Brownian component (`ΔW = 1`) and the linear benchmark with `G = 1`,
`ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1` and zero floors `σ₀ = h₀ = 0`: the zero tuple solves the scheme
from zero initial data at the zero means; the candidate `Θ¹` whose Brownian integrand is shifted
by `1` and the candidate `Θᵉ` whose Brownian integrand is shifted by `ε = 1/2` satisfy
`Θᵉ = Θπ + ε (Θ¹ − Θπ)` in every channel, with `ε² ≠ 1` and `D̂π(Θ¹) = 1`. -/
theorem sec9_matched_scaling_hypotheses :
    ∃ (incr : Fin 1 → Fin 1 →
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ))) →ₗ[ℝ] ℝ)
      (Θπ Θ₁ Θε : PathCand (Measure.dirac (0 : ℝ)) 1 1 1 1 1) (ε : ℝ),
      incr 0 0 (WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)) = 1
      ∧ Θπ.SolvesAt (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
          (1 / 5) (1 / 5) 1 1 0 0) 1 incr (fun _ _ => 0) (fun _ => MVFBSDEJ.Law.P2.dirac 0)
          (MVFBSDEJ.Law.P2.dirac 0)
      ∧ (∀ p a k, Θε.X p a k = Θπ.X p a k + ε * (Θ₁.X p a k - Θπ.X p a k))
      ∧ (∀ p c k, Θε.Y p c k = Θπ.Y p c k + ε * (Θ₁.Y p c k - Θπ.Y p c k))
      ∧ (∀ p c i, Θε.Z p c i = Θπ.Z p c i + ε • (Θ₁.Z p c i - Θπ.Z p c i))
      ∧ (∀ p c k, Θε.M p c k = Θπ.M p c k + ε * (Θ₁.M p c k - Θπ.M p c k))
      ∧ ε ^ 2 ≠ 1 ∧ Θ₁.trueError Θπ ((1 : ℝ) / (1 : ℕ)) = 1 := by
  set ζ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ))) :=
    WithLp.toLp 2 (EuclideanSpace.single 0 1, 0) with hζ
  set ι : WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ))) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap ∘ₗ
      LinearMap.fst ℝ _ _ ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap with hι
  set Θπ : PathCand (Measure.dirac (0 : ℝ)) 1 1 1 1 1 :=
    ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩ with hΘπ
  have hx : ∀ p k, Θπ.xAt p k = 0 := fun p k => by
    simp only [hΘπ, PathCand.xAt, ← Pi.zero_def, WithLp.toLp_zero]
  have hn : ∀ p i, Θπ.nodeState p i = 0 := fun p i => by
    simp only [PathCand.nodeState, hx]
    simp only [hΘπ, ← Pi.zero_def, WithLp.toLp_zero, map_zero, WithLp.zero_fst, WithLp.zero_snd]
    rfl
  refine ⟨fun _ _ => ι, Θπ, ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => ζ, fun _ _ _ => 0⟩,
    ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => (1 / 2 : ℝ) • ζ, fun _ _ _ => 0⟩, 1 / 2,
    by simp [hι, hζ], ⟨fun _ _ => rfl, fun p a i => ?_, fun p c i => ?_, fun p c => ?_,
      fun _ _ => rfl⟩, fun _ _ _ => by simp [hΘπ], fun _ _ _ => by simp [hΘπ],
    fun _ _ _ => by simp [hΘπ], fun _ _ _ => by simp [hΘπ], by norm_num, ?_⟩
  · simp only [PathCand.fwdIntegrand, hn]
    simp [benchCoeffs, tupleMean_dirac, hΘπ, Prod.mk_zero_zero, WithLp.toLp_zero]
  · simp only [hn]
    simp [benchCoeffs, tupleMean_dirac, hΘπ]
  · simp only [hx]
    simp [benchCoeffs, hΘπ, barycentre, MVFBSDEJ.Law.P2.dirac]
  · simp [PathCand.trueError, hΘπ, hζ]

/-- **The hypotheses of `sec9_matched_M_only` hold, with a nonzero perturbation.** At the
benchmark of `sec4_hypotheses` with its standard Gaussian initial datum `ξ₀`, on some grid, an exact
discrete solution following the benchmark coefficients with `X₀ = ξ₀` has vanishing martingale,
and a candidate with its states and integrands has positive terminal martingale energy. -/
theorem sec9_matched_M_only_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (ξ₀ : Fin 1 → Ω → ℝ)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
        (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
        (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ HasLaw (ξ₀ 0) (gaussianReal 0 1) P
      ∧ Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a)
      ∧ (∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0)
      ∧ (∀ a, Θ.X a = (Θπ.fwd a).X) ∧ (∀ c, Θ.Y c = (Θπ.bwd c).Y)
      ∧ (∀ c, Θ.Z c = (Θπ.bwd c).Z) ∧ 0 < ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, -, β₁, β₂, N₀, hC, hlaw, -, -, -, -, -, hN⟩ :=
    sec4_hypotheses
  obtain ⟨N, hN₀, hNpos⟩ : ∃ N : ℕ, N₀ ≤ N ∧ (0 : ℝ) < N :=
    ⟨N₀ + 1, Nat.le_succ N₀, by positivity⟩
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  obtain ⟨-, Θπ, hs, hf, hξ, -⟩ := hN N hτ hN₀
  have hM : ∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0 := by
    subst hC
    exact sec8_affine_M_zero.{0, 0, 0} 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos
      one_pos 1 one_pos N hτ 1 _ _ _ 1 1 _ _ Θπ zero_le_one zero_le_one hs hf
  set Θ := Θπ.cand.addAdmissibleM (fun _ => gridBrownianSqMart D (1 / N) N 0)
    (fun _ => memLp_gridBrownianSqMart hτ 0) (fun _ => stronglyMeasurable_gridBrownianSqMart 0)
    (fun _ => isAdmissible_gridBrownianSqMart h𝒢₀ hind₀ hτ 0) with hΘ
  have hX : ∀ a, Θ.X a = (Θπ.fwd a).X := fun _ => rfl
  have hY : ∀ c, Θ.Y c = (Θπ.bwd c).Y := fun _ => rfl
  have hZ : ∀ c, Θ.Z c = (Θπ.bwd c).Z := fun _ => rfl
  have hE := (sec8_Mmode.{0, 0, 0} 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos
    1 one_pos N hτ C Θπ Θ hs hf hM hX hY hZ).1
  have hD := HVecCand.Dpi_addAdmissibleM_levyL2GridDriversEnl (Θπ := Θπ)
    (fun _ => gridBrownianSqMart D (1 / N) N 0) (fun _ => memLp_gridBrownianSqMart hτ 0)
    (fun _ => stronglyMeasurable_gridBrownianSqMart 0)
    (fun _ => isAdmissible_gridBrownianSqMart h𝒢₀ hind₀ hτ 0)
  have hpos : 0 < ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P := by
    rw [← hE, hΘ, hD, Fin.sum_univ_one]
    exact integral_gridBrownianSqMart_last_sq_pos hτ 0
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, N, inferInstance, hτ,
    fun a ω => ξ₀ ω a, Θπ, Θ, hC, hlaw, hs, hf, hξ, hM, hX, hY, hZ, hpos⟩

end APosteriori.Acceptance
