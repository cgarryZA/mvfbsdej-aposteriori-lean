/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3ErrorNorm
import APosteriori.DpiNodeMax
import APosteriori.MModeEffectivity
import APosteriori.Acceptance.Sec4

/-!
# The true discrete error in the norm of the discrete solution space: proofs

## Main statements

* `APosteriori.Acceptance.def_Dpi_norm` — §3.2: the error (1.2) is `Dπ = ‖Θ̂ − Θ'‖²_{𝒮_π}`.
* `APosteriori.Acceptance.sec3_martingale_energy` — §3: `maxₖ ∑_c E|M_{c,k}|² = ∑_c E|M_{c,N}|²`.
* `APosteriori.Acceptance.def_Dpi_norm_hypotheses` — at the benchmark of Theorem 4.1, an
  exact discrete solution and a candidate whose martingale differs from it with positive
  terminal energy.
* `APosteriori.Acceptance.sec3_martingale_energy_hypotheses` — there, a candidate whose
  martingale has positive terminal energy.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver
  APosteriori.CoupledFBSDEJ

universe u v w

/-- §3.2, the true discrete error (1.2) in the norm of the discrete solution space. -/
theorem def_Dpi_norm : APosteriori.PaperSpec.def_Dpi_norm.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T N _ hτ Θ Θ'
  rw [HVecCand.Dpi_eq_fst_add_snd, HVecCand.sup_M_sub_sq_eq_last]
  rfl

/-- **The hypotheses of the norm identity of §3.2 hold at the benchmark of Theorem 4.1.** On the
instance of `sec4_hypotheses`, on a grid of `N ≥ 1` steps, there are an exact discrete solution
`Θπ` following the benchmark coefficients and a candidate `Θ` whose martingale differs from that
of `Θπ` with positive terminal energy. -/
theorem def_Dpi_norm_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ Θπ.IsScheme ∧ Θπ.Follows C 1
      ∧ 0 < ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂P := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, -, -, -, -, -, -,
    hN⟩ := sec4_hypotheses
  haveI : NeZero (N₀ + 1) := ⟨Nat.succ_ne_zero N₀⟩
  have hτ : 0 < (1 : ℝ) / ((N₀ + 1 : ℕ) : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr N₀.succ_pos)
  obtain ⟨-, Θπ, hs, hf, -, -⟩ := hN (N₀ + 1) hτ N₀.le_succ
  set Θ := Θπ.cand.addAdmissibleM (fun _ => gridBrownianSqMart D (1 / ((N₀ + 1 : ℕ) : ℝ))
      (N₀ + 1) 0) (fun _ => memLp_gridBrownianSqMart hτ 0)
    (fun _ => stronglyMeasurable_gridBrownianSqMart 0)
    (fun _ => isAdmissible_gridBrownianSqMart h𝒢₀ hind₀ hτ 0) with hΘ
  have hpos : 0 < ∑ c, ∫ ω, (Θ.M c (Fin.last (N₀ + 1)) ω
      - Θπ.cand.M c (Fin.last (N₀ + 1)) ω) ^ 2 ∂P := by
    have e : ∀ c ω, Θ.M c (Fin.last (N₀ + 1)) ω - Θπ.cand.M c (Fin.last (N₀ + 1)) ω
        = gridBrownianSqMart D (1 / ((N₀ + 1 : ℕ) : ℝ)) (N₀ + 1) 0 (Fin.last (N₀ + 1)) ω :=
      fun c ω => add_sub_cancel_left _ _
    simp only [e, Fin.sum_univ_one]
    exact integral_gridBrownianSqMart_last_sq_pos hτ 0
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, N₀ + 1, inferInstance, hτ,
    Θπ, Θ, hC, hs, hf, hpos⟩

/-- §3, the maximum over the nodes of the martingale energy of a candidate is its terminal
energy: the candidate with its martingale doubled differs from it by its martingale. -/
theorem sec3_martingale_energy : APosteriori.PaperSpec.sec3_martingale_energy.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T N _ hτ Θ
  have h := HVecCand.sup_M_sub_sq_eq_last
    (Θ.addM Θ.M Θ.memLp_M Θ.adapted_M Θ.M_zero Θ.M_mart Θ.M_orth) Θ
  simpa only [HVecCand.addM, Pi.add_apply, add_sub_cancel_right] using h

/-- **The hypotheses of the martingale energy identity of §3 hold with a nonzero martingale.** On
the instance of `sec4_hypotheses`, on a grid of `N ≥ 1` steps, some candidate has a martingale of
positive terminal energy: of a candidate and an exact discrete solution whose martingales differ
with positive terminal energy, one has positive terminal energy. -/
theorem sec3_martingale_energy_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      0 < ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω) ^ 2 ∂P := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, -, N, _, hτ, Θπ, Θ, -, -, -, hpos⟩ :=
    def_Dpi_norm_hypotheses
  have key : ∀ Θ' : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
      ¬ 0 < ∑ c, ∫ ω, (Θ'.M c (Fin.last N) ω) ^ 2 ∂P → Θ'.M 0 (Fin.last N) =ᵐ[P] 0 := by
    intro Θ' h
    simp only [Fin.sum_univ_one, not_lt] at h
    have h0 : ∫ ω, (Θ'.M 0 (Fin.last N) ω) ^ 2 ∂P = 0 :=
      le_antisymm h (integral_nonneg fun ω => sq_nonneg _)
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Θ'.M 0 (Fin.last N) ω))
      (Θ'.memLp_M 0 _).integrable_sq).mp h0
    filter_upwards [h1] with ω hω
    simpa using hω
  by_cases h1 : 0 < ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω) ^ 2 ∂P
  · exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, N, inferInstance, hτ, Θ, h1⟩
  by_cases h2 : 0 < ∑ c, ∫ ω, (Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂P
  · exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, N, inferInstance, hτ, Θπ.cand,
      h2⟩
  have e : ∫ ω, (Θ.M 0 (Fin.last N) ω - Θπ.cand.M 0 (Fin.last N) ω) ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [key Θ h1, key Θπ.cand h2] with ω e1 e2
    simp [e1, e2]
  simp only [Fin.sum_univ_one, e, lt_self_iff_false] at hpos

end APosteriori.Acceptance
