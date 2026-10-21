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

/-!
# §9.1.7 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.sec9_matched_shares` — the four residual terms of an integrand-only
  perturbation are `0`, `0`, `β₁² A`, `A`.
* `APosteriori.Acceptance.sec9_matched_predictions` — the predicted effectivities
  `1/1.09 ≃ 0.9174` and `1/5 = 0.2`.
* `APosteriori.Acceptance.sec9_matched_scaling` — `Dπ` and `Eπ` scale with `ε²`.
* `APosteriori.Acceptance.sec9_matched_M_only` — the four residual terms of an M-only
  perturbation are `0`, `0`, `0`, `E|M̂_N|²`.
* `APosteriori.Acceptance.sec9_matched_shares_hypotheses`,
  `APosteriori.Acceptance.sec9_matched_scaling_hypotheses`,
  `APosteriori.Acceptance.sec9_matched_M_only_hypotheses` — at the benchmark of
  Theorems 4.1–4.3, an exact solution with a nonzero constant shift of its Brownian integrand,
  the same shift scaled by `1/2`, and a nonzero admissible martingale perturbation.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System
  LevyStochCalc.Driver

universe u v w

/-- §9.1.7, the residual shares of an integrand-only perturbation. -/
theorem sec9_matched_shares : APosteriori.PaperSpec.sec9_matched_shares.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ hπ hfπ
    hξ hX hY hM
  exact HVecCand.Epi_terms_bench_one (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπ hfπ hξ Θ hX hY hM

/-- §9.1.7, the predicted effectivities. -/
theorem sec9_matched_predictions : APosteriori.PaperSpec.sec9_matched_predictions := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [abs_lt]
  constructor <;> norm_num

/-- §9.1.7, the quadratic scaling in `ε`. -/
theorem sec9_matched_scaling : APosteriori.PaperSpec.sec9_matched_scaling.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T N _ hτ G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ₁
    Θε ε hπ hfπ hξ hX hY hZ hM
  have hD := HVecCand.Dpi_smul_sub Θπ.cand Θ₁ Θε hX hY hZ hM
  have hE := HVecCand.Epi_bench_smul_sub (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπ hfπ hξ Θ₁ Θε hX hY hZ hM
  refine ⟨hD, hE, fun hε => ?_⟩
  rw [hD, hE, mul_div_mul_left _ _ (pow_ne_zero 2 hε)]

/-- §9.1.7, the martingale channel contributes only to the backward cumulative residual. -/
theorem sec9_matched_M_only : APosteriori.PaperSpec.sec9_matched_M_only.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T _ N _ hτ C Θπ Θ hs hf hM hX hY hZ
  obtain ⟨e0, eT, eX, eY⟩ := HVecCand.Epi_terms_of_eq_XYZ hs hf
    (ξ₀ := fun a => (Θπ.fwd a).X 0) (fun _ => EventuallyEq.rfl) Θ (funext hX) (funext hY)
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
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, C, N, _, hτ, Θπ, -, -, hC, hs, hf, -⟩ :=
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

/-- **The hypotheses of `sec9_matched_scaling` hold, with a nonzero perturbation direction.** At
an exact solution of the benchmark of `sec4_hypotheses`, the candidate `Θ¹` whose Brownian
integrand is shifted by `1` and the candidate `Θᵉ` whose Brownian integrand is shifted by `ε = 1/2`
satisfy `Θᵉ = Θπ + ε (Θ¹ − Θπ)` in every channel, with `ε² ≠ 1` and `Dπ(Θ¹) = 1`. -/
theorem sec9_matched_scaling_hypotheses :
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
      ∧ (∀ c i, Θε.Z c i =ᵐ[P] fun ω => (Θπ.bwd c).Z i ω + ε • (Θ₁.Z c i ω - (Θπ.bwd c).Z i ω))
      ∧ (∀ c k, Θε.M c k =ᵐ[P] fun ω => (Θπ.bwd c).M k ω + ε * (Θ₁.M c k ω - (Θπ.bwd c).M k ω))
      ∧ ε ^ 2 ≠ 1 ∧ Θ₁.Dpi Θπ.cand = 1 := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, C, N, _, hτ, Θπ, -, -, hC, hs, hf, -⟩ :=
    sec8_Mmode_hypotheses
  subst hC
  set ζ : Fin 1 → WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ))) :=
    fun _ => WithLp.toLp 2 (EuclideanSpace.single 0 1, 0) with hζ
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, N, inferInstance, hτ,
    fun a => (Θπ.fwd a).X 0, Θπ, Θπ.cand.shiftZ ζ, Θπ.cand.shiftZ fun c => (1 / 2 : ℝ) • ζ c,
    1 / 2, hs, hf, fun _ => EventuallyEq.rfl,
    fun a k => Eventually.of_forall fun ω => ?_, fun c k => Eventually.of_forall fun ω => ?_,
    fun c i => Eventually.of_forall fun ω => ?_, fun c k => Eventually.of_forall fun ω => ?_,
    by norm_num, ?_⟩
  · change (Θπ.fwd a).X k ω = (Θπ.fwd a).X k ω + _ * ((Θπ.fwd a).X k ω - (Θπ.fwd a).X k ω)
    ring
  · change (Θπ.bwd c).Y k ω = (Θπ.bwd c).Y k ω + _ * ((Θπ.bwd c).Y k ω - (Θπ.bwd c).Y k ω)
    ring
  · change (Θπ.bwd c).Z i ω + _ = (Θπ.bwd c).Z i ω + _ • ((Θπ.bwd c).Z i ω + ζ c
      - (Θπ.bwd c).Z i ω)
    rw [add_sub_cancel_left]
  · change (Θπ.bwd c).M k ω = (Θπ.bwd c).M k ω + _ * ((Θπ.bwd c).M k ω - (Θπ.bwd c).M k ω)
    ring
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [(HVecCand.Dpi_Epi_bench_one_shiftZ zero_le_one
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hs hf
    (ξ₀ := fun a => (Θπ.fwd a).X 0) (fun _ => EventuallyEq.rfl) ζ).1]
  simp only [hζ, HVecCand.norm_brownianShift_sq, PiLp.norm_single, norm_one,
    levyL2GridDriversEnl_τ, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_one, mul_one]
  exact mul_one_div_cancel hN.ne'

/-- **The hypotheses of `sec9_matched_M_only` hold, with a nonzero perturbation.** At the
benchmark of `sec4_hypotheses`, on some grid, an exact discrete solution following the benchmark
coefficients has vanishing martingale, and a candidate with its states and integrands has
positive terminal martingale energy. -/
theorem sec9_matched_M_only_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5)
        (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
        (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0)
      ∧ (∀ a, Θ.X a = (Θπ.fwd a).X) ∧ (∀ c, Θ.Y c = (Θπ.bwd c).Y)
      ∧ (∀ c, Θ.Z c = (Θπ.bwd c).Z) ∧ 0 < ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, C, N, _, hτ, Θπ, Θ, -, hC, hs, hf, hM, hX, hY, hZ,
    hpos, -⟩ := sec8_Mmode_hypotheses
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, N, inferInstance, hτ, Θπ, Θ,
    hC, hs, hf, hM, hX, hY, hZ, hpos⟩

end APosteriori.Acceptance
