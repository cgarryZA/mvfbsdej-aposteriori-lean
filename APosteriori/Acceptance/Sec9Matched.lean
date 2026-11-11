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
import APosteriori.HGridResidualPaths

/-!
# §7.1.1 and §7.1.4 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec9_matched_shares` — the four residual terms of an integrand-only
  perturbation are `0`, `0`, `κ_F² A`, `A`.
* `APosteriori.Acceptance.sec9_matched_residual_path` — for an integrand-only perturbation,
  `Cˣᵢ = −κ_F Cʸᵢ` almost surely.
* `APosteriori.Acceptance.sec9_matched_predictions` — the predicted effectivities
  `1/1.09 ≃ 0.917` and `1/5 = 0.2`.
* `APosteriori.Acceptance.sec9_matched_scaling` — on shared paths the Monte Carlo estimates
  `D̂π` and `Êπ` scale with `ε²`.
* `APosteriori.Acceptance.sec9_matched_shares_hypotheses` — at the benchmark of Theorem 4.1, an
  exact solution with a nonzero constant shift of its Brownian integrand.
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

/-- §7.1.4, the residual shares of an integrand-only perturbation. -/
theorem sec9_matched_shares : APosteriori.PaperSpec.sec9_matched_shares.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ hπ hfπ
    hξ hX hY hM
  exact HVecCand.Epi_terms_bench_one (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπ hfπ hξ Θ hX hY hM

namespace Sec9MatchedAux

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {N : ℕ} {D : HGridDrivers μ N H}

/-- The cumulative forward residual of a grid tuple is represented by its path
`X_{i+1} − X₀ − ∑_{j ≤ i} (τ bⱼ + Iⱼ sⱼ)`. -/
theorem coeFn_CX (Θ Θπ : HGridTuple D) (i : Fin N) :
    ((Θ.CX i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω => Θ.X i.succ ω - Θ.X 0 ω
      - cum (fun j => D.τ * Θ.b j ω + (D.step j).incrFun (Θ.sv j) ω) i.succ := by
  have hρ : ∀ j, (Θ.ρX j : Ω → ℝ) =ᵐ[μ] fun ω => Θ.X j.succ ω - Θ.X j.castSucc ω
      - (D.τ * Θ.b j ω + (D.step j).incrFun (Θ.sv j) ω) := fun j => by
    change ((Θ.Xv j.succ - Θ.Xv j.castSucc - D.τ • Θ.bv j - Θ.sIncr j : Lp ℝ 2 μ) : Ω → ℝ)
      =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub (Θ.Xv j.succ - Θ.Xv j.castSucc - D.τ • Θ.bv j) (Θ.sIncr j),
      Lp.coeFn_sub (Θ.Xv j.succ - Θ.Xv j.castSucc) (D.τ • Θ.bv j),
      Lp.coeFn_sub (Θ.Xv j.succ) (Θ.Xv j.castSucc), Lp.coeFn_smul D.τ (Θ.bv j),
      (Θ.memLp_X j.succ).coeFn_toLp, (Θ.memLp_X j.castSucc).coeFn_toLp,
      (Θ.memLp_b j).coeFn_toLp, (D.step j).coeFn_I_ae_eq_incrFun (Θ.sv j)]
      with ω h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul]
    simp only [HGridTuple.Xv, HGridTuple.bv, HGridTuple.sIncr] at h5 h6 h7 h8 ⊢
    rw [h5, h6, h7, h8]
    ring
  refine (coeFn_cum_of_ae_eq hρ i.succ).trans (Eventually.of_forall fun ω => ?_)
  simp only
  rw [cum_sub (fun j => Θ.X j.succ ω - Θ.X j.castSucc ω), cum_telescope (fun k => Θ.X k ω)]

/-- The cumulative backward residual of a grid tuple is represented by its path
`Y_{i+1} − Y₀ + ∑_{j ≤ i} (τ fⱼ − Iⱼ Zⱼ) − M_{i+1}`. -/
theorem coeFn_CY (Θ : HGridTuple D) (i : Fin N) :
    ((Θ.CY i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω => Θ.Y i.succ ω - Θ.Y 0 ω
      + cum (fun j => D.τ * Θ.f j ω - (D.step j).incrFun (Θ.Zv j) ω) i.succ
      - Θ.M i.succ ω := by
  have hρ : ∀ j, (Θ.ρY j : Ω → ℝ) =ᵐ[μ] fun ω => (Θ.Y j.succ ω - Θ.Y j.castSucc ω)
      + (D.τ * Θ.f j ω - (D.step j).incrFun (Θ.Zv j) ω)
      - (Θ.M j.succ ω - Θ.M j.castSucc ω) := fun j => by
    change ((Θ.Yv j.succ - Θ.Yv j.castSucc + D.τ • Θ.fv j - Θ.zIncr j - Θ.dMv j : Lp ℝ 2 μ)
      : Ω → ℝ) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub (Θ.Yv j.succ - Θ.Yv j.castSucc + D.τ • Θ.fv j - Θ.zIncr j)
        (Θ.dMv j),
      Lp.coeFn_sub (Θ.Yv j.succ - Θ.Yv j.castSucc + D.τ • Θ.fv j) (Θ.zIncr j),
      Lp.coeFn_add (Θ.Yv j.succ - Θ.Yv j.castSucc) (D.τ • Θ.fv j),
      Lp.coeFn_sub (Θ.Yv j.succ) (Θ.Yv j.castSucc), Lp.coeFn_smul D.τ (Θ.fv j),
      Lp.coeFn_sub (Θ.Mv j.succ) (Θ.Mv j.castSucc),
      (Θ.memLp_Y j.succ).coeFn_toLp, (Θ.memLp_Y j.castSucc).coeFn_toLp,
      (Θ.memLp_f j).coeFn_toLp, (D.step j).coeFn_I_ae_eq_incrFun (Θ.Zv j),
      (Θ.memLp_M j.succ).coeFn_toLp, (Θ.memLp_M j.castSucc).coeFn_toLp]
      with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.sub_apply, h5,
      Pi.smul_apply, smul_eq_mul]
    simp only [HGridTuple.dMv] at h6 ⊢
    rw [h6, Pi.sub_apply]
    simp only [HGridTuple.Yv, HGridTuple.fv,
      HGridTuple.zIncr, HGridTuple.Mv] at h7 h8 h9 h10 h11 h12 ⊢
    rw [h7, h8, h9, h10, h11, h12]
    ring
  refine (coeFn_cum_of_ae_eq hρ i.succ).trans ?_
  filter_upwards [Θ.M_zero] with ω h0
  rw [cum_sub (fun j => (Θ.Y j.succ ω - Θ.Y j.castSucc ω)
      + (D.τ * Θ.f j ω - (D.step j).incrFun (Θ.Zv j) ω)),
    cum_add (fun j => Θ.Y j.succ ω - Θ.Y j.castSucc ω), cum_telescope (fun k => Θ.Y k ω),
    cum_telescope (fun k => Θ.M k ω), h0, Pi.zero_apply, sub_zero]

end Sec9MatchedAux

/-- §7.1.4, the pathwise residuals of an integrand-only perturbation. -/
theorem sec9_matched_residual_path :
    APosteriori.PaperSpec.sec9_matched_residual_path.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ σ₀ h₀ Θπ Θ hπ hfπ
    hX hY hM i a
  set C := benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀ with hC
  have hT : 0 ≤ T := (pos_of_div_pos_natCast hτ).le
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ
  have hJ := APosteriori.Spec.jointBorel_bench (ν := ν) (G := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (abar := abar) (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  have hL : ∀ i < N, DiagonalLipschitzHAt (WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀) P
      (gridPt T N i)
      (max (benchLip (d := 1) ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar β₁ β₂)
        (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) Gbar)) C :=
    fun i _ => diagonalLipschitzHAt_bench (le_max_left _ _) _
  have hLT : TerminalLipschitz (WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀) P T
      (max (benchLip (d := 1) ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar β₁ β₂)
        (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) Gbar)) C.g :=
    terminalLipschitz_bench (le_max_right _ _)
  set Θf := Θ.follower hT hJ hD hL hLT with hΘf
  have hf : Θf.Follows C T := Θ.follows_follower hT hJ hD hL hLT
  have eX := HVecTuple.CX_fwdTuple_eq hf hfπ hπ hX hY a i
  have eY := HVecTuple.CY_bwdTuple_eq hf hfπ hπ hX hY hM a i
  have rX : Θ.resX C T i a =ᵐ[P] ((Θf.fwdTuple a).CX i : Ω → ℝ) := by
    refine EventuallyEq.trans ?_
      (Sec9MatchedAux.coeFn_CX (Θf.fwdTuple a) (Θπ.fwdTuple a) i).symm
    refine Eventually.of_forall fun ω => ?_
    have hs : ∀ j, ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step j).incrFun
        ((Θf.fwdTuple a).sv j)
        = (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (Θ.toTuple.evalS C T j a) := fun j =>
      (HGridDrivers.incr_eq _ j _ _).symm
    simp only [hs]
    rfl
  have rY : Θ.resY C T i a =ᵐ[P] ((Θf.bwdTuple a).CY i : Ω → ℝ) := by
    refine EventuallyEq.trans ?_ (Sec9MatchedAux.coeFn_CY (Θf.bwdTuple a) i).symm
    refine Eventually.of_forall fun ω => ?_
    have hz : ∀ j, ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step j).incrFun
        ((Θf.bwdTuple a).Zv j) = (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (Θ.Z a j) :=
      fun j =>
      (HGridDrivers.incr_eq _ j _ _).symm
    simp only [hz]
    rfl
  rw [eX] at rX
  rw [eY] at rY
  filter_upwards [rX, rY, Lp.coeFn_smul β₁ (cum ((Θf.bwdTuple a).dzIncr (Θπ.bwdTuple a)) i.succ),
    Lp.coeFn_smul (-1 : ℝ) (cum ((Θf.bwdTuple a).dzIncr (Θπ.bwdTuple a)) i.succ)]
    with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- §7.1.4, the predicted effectivities. -/
theorem sec9_matched_predictions : APosteriori.PaperSpec.sec9_matched_predictions := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [abs_lt]
  constructor <;> norm_num

/-- §7.1.1, the quadratic scaling of the Monte Carlo estimates on shared paths. -/
theorem sec9_matched_scaling : APosteriori.PaperSpec.sec9_matched_scaling.{v} := by
  intro E _ ν _ _ P N n m d _ T G abar cbar Gbar β₁ β₂ σ₀ h₀ incr ξ₀ mπ mπT Θπ Θ₁ Θε ε hπ hX hY
    hZ hM
  have hL : PathCand.LineComb Θπ Θ₁ Θε ε := ⟨hX, hY, hZ, hM⟩
  have hD := PathCand.trueError_lineComb hL (T / N)
  have hE := PathCand.cvEstimate_lineComb
    (PathCand.affineAtDirac_bench G abar cbar Gbar β₁ β₂ σ₀ h₀) hπ hL
  refine ⟨hD, hE, fun hε => ?_⟩
  rw [hD, hE, mul_div_mul_left _ _ (pow_ne_zero 2 hε)]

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

end APosteriori.Acceptance
