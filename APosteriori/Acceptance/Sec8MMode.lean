/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8MMode
import APosteriori.EpiCongr
import APosteriori.Acceptance.Sec4

/-!
# The orthogonal-martingale perturbation of §6.1.1: proofs

## Main statements

* `APosteriori.Acceptance.sec8_affine_M_zero` — the benchmark's exact martingale vanishes.
* `APosteriori.Acceptance.sec8_Mmode` — an M-only perturbation has `Dπ = Eπ`, both equal to its
  terminal martingale energy.
* `APosteriori.Acceptance.sec8_Mmode_hypotheses` — at the benchmark of Theorem 4.1, an exact
  solution with vanishing martingale and a candidate with its states and integrands and positive
  martingale energy.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
        MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver

universe u v w

/-- §6.1.1, the benchmark's exact martingale vanishes. -/
theorem sec8_affine_M_zero : APosteriori.PaperSpec.sec8_affine_M_zero.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T _ N _ hτ G abar cbar Gbar β₁ β₂ σ₀ h₀ Θπ
    hβ₁ hβ₂ hs hf c k
  exact HVecTuple.M_ae_eq_zero_of_benchCoeffs hβ₁ hβ₂ hs hf c k

/-- §6.1.1, the M-mode. -/
theorem sec8_Mmode : APosteriori.PaperSpec.sec8_Mmode.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T _ N _ hτ C Θπ Θ hs hf hM hX hY hZ
  have hX' : Θ.X = Θπ.cand.X := funext hX
  have hY' : Θ.Y = Θπ.cand.Y := funext hY
  have hZ' : Θ.Z = Θπ.cand.Z := funext hZ
  have e : ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂P
      = ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P :=
    Finset.sum_congr rfl fun c _ => integral_congr_ae (by
      filter_upwards [hM c (Fin.last N)] with ω hω
      change (Θ.M c (Fin.last N) ω - (Θπ.bwd c).M (Fin.last N) ω) ^ 2 = _
      rw [hω, Pi.zero_apply, sub_zero])
  exact ⟨(HVecCand.Dpi_eq_of_eq_XYZ hX' hY' hZ').trans e,
    (HVecCand.Epi_eq_of_eq_XYZ hs hf (ξ₀ := fun a => (Θπ.fwd a).X 0)
      (fun _ => EventuallyEq.rfl) Θ hX' hY' hZ').trans e⟩

/-- **The hypotheses of §6.1.1's M-mode statements hold at the benchmark of Theorem 4.1.**
On the instance of `sec4_hypotheses`, on some grid, an exact discrete solution following the
benchmark coefficients has vanishing martingale, and a candidate with its states and integrands has
positive terminal martingale energy. -/
theorem sec8_Mmode_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
      (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ c k, (Θπ.bwd c).M k =ᵐ[P] 0)
      ∧ (∀ a, Θ.X a = (Θπ.fwd a).X) ∧ (∀ c, Θ.Y c = (Θπ.bwd c).Y)
      ∧ (∀ c, Θ.Z c = (Θπ.bwd c).Z) ∧ 0 < ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, -, β₁, β₂, N₀, hC, -, -, -, -, -, -, hN⟩ :=
    sec4_hypotheses
  obtain ⟨N, hN₀, hNpos⟩ : ∃ N : ℕ, N₀ ≤ N ∧ (0 : ℝ) < N :=
    ⟨N₀ + 1, Nat.le_succ N₀, by positivity⟩
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  obtain ⟨-, Θπ, hs, hf, -, -⟩ := hN N hτ hN₀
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
  have hpos' : 0 < ∑ c, ∫ ω, Θ.M c (Fin.last N) ω ^ 2 ∂P := by
    rw [← hE, hΘ, hD, Fin.sum_univ_one]
    exact integral_gridBrownianSqMart_last_sq_pos hτ 0
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, N, inferInstance, hτ, Θπ, Θ, hC,
    hs, hf, hM, hX, hY, hZ, hpos'⟩

end APosteriori.Acceptance
