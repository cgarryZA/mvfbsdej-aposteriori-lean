/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8
import Dissertation.Aposteriori.IntegrandEffectivity
import Dissertation.Aposteriori.HVecEnlTheorems
import Dissertation.Aposteriori.HVecBenchmark

/-!
# Section 8 of the a-posteriori paper: proofs

## Main statements

* `Dissertation.Acceptance.B.rem_exact_effectivity` — Remark 8.1, `Dπ = A`, `Eπ = (1 + β₁²) A`.
* `Dissertation.Acceptance.B.rem_exact_effectivity_ratio_corr` — the ratio `1 / (1 + β₁²)` for a
  nonzero perturbation.
* `Dissertation.Acceptance.B.rem_exact_effectivity_base` — the ratio `1/2` at `β₁ = 1`.
* `Dissertation.Acceptance.B.rem_exact_effectivity_driver` — the two sides for any grid increments
  isometric up to `τ` and orthogonal to the past.
* `Dissertation.Acceptance.B.bench_instance`, `rem_exact_effectivity_hypotheses`,
  `rem_exact_effectivity_driver_hypotheses` — an exact solution of the base benchmark of §8.1.1 at
  `n = m = d = 1`, and a nonzero constant shift of its Brownian integrand.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori LevyStochCalc.Driver

universe u v w

/-- Remark 8.1, the two sides. -/
theorem rem_exact_effectivity : PaperSpec.B.rem_exact_effectivity.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ hπ hfπ
    hξ hX hY hM
  exact HVecCand.Dpi_Epi_bench_one (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπ hfπ hξ Θ hX hY hM

/-- Remark 8.1, the ratio, for a nonzero perturbation. -/
theorem rem_exact_effectivity_ratio_corr :
    PaperSpec.B.rem_exact_effectivity_ratio_corr.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ hπ hfπ
    hξ hX hY hM hA
  obtain ⟨hD, hE⟩ := rem_exact_effectivity 𝒢₀ ν P D h𝒢₀ hind₀ T N hτ abar cbar Gbar β₁ β₂ σ₀ h₀
    ξ₀ Θπ Θ hπ hfπ hξ hX hY hM
  have h1 : 0 < 1 + β₁ ^ 2 := by positivity
  set A := ∑ i, T / N * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P
  clear_value A
  refine ⟨by rw [hE]; positivity, ?_⟩
  rw [hD, hE]
  have hA0 : A ≠ 0 := hA.ne'
  field_simp

/-- Remark 8.1 at the base coefficients `β₁ = 1`. -/
theorem rem_exact_effectivity_base : PaperSpec.B.rem_exact_effectivity_base.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N _ hτ abar cbar Gbar β₂ σ₀ h₀ ξ₀ Θπ Θ hπ hfπ
    hξ hX hY hM hA
  rw [(rem_exact_effectivity_ratio_corr 𝒢₀ ν P D h𝒢₀ hind₀ T N hτ abar cbar Gbar 1 β₂ σ₀ h₀ ξ₀
    Θπ Θ hπ hfπ hξ hX hY hM hA).2]
  norm_num

/-- **An exact solution of the base benchmark.** Over a probability space carrying a Lévy driver
with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`, for some number `N` of steps the
linear benchmark of §8.1.1 at `n = m = 1`, `G = 1`, `ā = 0`, `c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`,
`σ₀ = 0`, `h₀ = 0` has an exact discrete solution with initial datum `0`. -/
theorem bench_instance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5)
          (1 / 5) 1 1 0 0) 1
      ∧ ∀ a, (Θπ.fwd a).X 0 = fun _ => 0 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 := by
    rw [Matrix.rank_one, Fintype.card_fin, min_self]
  obtain ⟨hJ, hc, hN⟩ := Spec.bench_nodeHyps (ν := Measure.dirac (0 : ℝ))
    (ℱ := Dissertation.WellPosedness.Enlarged.enlJoint ⊥ D bot_le) (P := P) (T := 1)
    (G := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (abar := 0) (cbar := 1 / 5) (Gbar := 1 / 5)
    (β₁ := 1) (β₂ := 1) (σ₀ := 0) (h₀ := 0) (d := 1) one_pos hI one_pos zero_le_one
    (fun h => absurd h (lt_irrefl 1)) (by norm_num) (by norm_num)
  have hτ₀ := apostMesh_pos (L := max (benchLip (d := 1) (Measure.dirac (0 : ℝ))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1) (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 5))) hI one_ne_zero one_ne_zero zero_le_one hc
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max (benchLip (d := 1) (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1)
      (benchLipT (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5))) 1 1
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1))
    (min 1 (benchFloor (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) 1 1)))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hτ₀ hNpos).mp hN').le
  obtain ⟨Θπ, hs, hf, h0, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl ⊥ D bot_le
    hind₀ hτ hI one_ne_zero one_ne_zero hc (hN N) hJ hτs (ξ₀ := fun _ _ => (0 : ℝ))
    (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ, hs, hf, h0⟩

/-- **The hypotheses of Remark 8.1 hold, with a nonzero perturbation.** At the exact solution of
`bench_instance`, the candidate whose Brownian integrand is shifted by `1` has the states and the
martingale of the exact solution and the perturbation energy `A = 1`. -/
theorem rem_exact_effectivity_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1)
      (Θ : HVecCand (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5)
          (1 / 5) 1 1 0 0) 1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) ∧ (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ 0 < ∑ i, 1 / (N : ℝ) * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, hs, hf, h0⟩ := bench_instance
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ, Θπ,
    Θπ.cand.shiftZ fun _ => WithLp.toLp 2 (EuclideanSpace.single 0 1, 0), hs, hf,
    fun a => EventuallyEq.of_eq (h0 a), fun _ _ => EventuallyEq.rfl, fun _ _ => EventuallyEq.rfl,
    fun _ _ => EventuallyEq.rfl, ?_⟩
  have e := Θπ.cand.sum_integral_norm_shiftZ_sub
    (fun _ => (WithLp.toLp 2 (EuclideanSpace.single 0 1, 0) :
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ)))))
  have e' : ∑ i, (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).τ * ∑ c, ∫ ω,
      ‖(Θπ.cand.shiftZ fun _ => WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)).Z c i ω
        - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P = _ := e
  change ∑ i, (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N).τ * _ > 0
  rw [e', HVecCand.norm_brownianShift_sq, PiLp.norm_single, norm_one]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [levyL2GridDriversEnl_τ, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one]
  rw [mul_one_div_cancel hN.ne']
  exact one_pos

/-- Remark 8.1 for any grid increments isometric up to `τ` and orthogonal to the past. -/
theorem rem_exact_effectivity_driver : PaperSpec.B.rem_exact_effectivity_driver.{u, v} := by
  intro Ω mΩ P _ E _ ν _ _ ℱ T N _ D hT _ hD abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ Θπ Θ hπ hfπ hξ hX hY
    hM
  exact HVecCand.Dpi_Epi_bench_one hT hD hπ hfπ hξ Θ hX hY hM

/-- **The hypotheses of `rem_exact_effectivity_driver` hold, with a nonzero perturbation**: the
driver of `rem_exact_effectivity_hypotheses`, with the enlarged filtration. -/
theorem rem_exact_effectivity_driver_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (N : ℕ) (_ : NeZero N)
      (D : HGridDrivers P N
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ)))))
      (Θπ : HVecTuple D 1 1) (Θ : HVecCand D 1 1),
      D.τ = 1 / N ∧ D.LeFiltration ℱ 1 ∧ Θπ.IsScheme
      ∧ Θπ.Follows (benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5)
          (1 / 5) 1 1 0 0) 1
      ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] (fun _ _ => (0 : ℝ)) a)
      ∧ (∀ a k, Θ.X a k =ᵐ[P] (Θπ.fwd a).X k) ∧ (∀ c k, Θ.Y c k =ᵐ[P] (Θπ.bwd c).Y k)
      ∧ (∀ c k, Θ.M c k =ᵐ[P] (Θπ.bwd c).M k)
      ∧ 0 < ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - (Θπ.bwd c).Z i ω‖ ^ 2 ∂P := by
  obtain ⟨Ω, _, P, _, D, hind₀, N, _, hτ, Θπ, Θ, hs, hf, h0, hX, hY, hM, hA⟩ :=
    rem_exact_effectivity_hypotheses.{0}
  refine ⟨Ω, inferInstance, P, inferInstance,
    Dissertation.WellPosedness.Enlarged.enlJoint ⊥ D bot_le, N, inferInstance,
    levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N, Θπ, Θ, rfl,
    levyL2GridDriversEnl_leFiltration ⊥ D bot_le hind₀ hτ, hs, hf, h0, hX, hY, hM, hA⟩

end Dissertation.Acceptance.B
