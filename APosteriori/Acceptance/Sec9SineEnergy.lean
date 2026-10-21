/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9SineEnergy
import APosteriori.BenchmarkSineCondEnergy

/-!
# §9.1.5 of the a-posteriori paper: the conditional energy of the orthogonal martingale, proofs

## Main statements

* `APosteriori.Acceptance.fig_mmart_conditional_energy` — the conditional energy given the
  state, its closed form, its period `π/k`, and when it varies.
* `APosteriori.Acceptance.fig_mmart_conditional_energy_hypotheses` — an exact discrete
  solution of the benchmark at `a = 1`, `ε = 3/10`, `k = 2`, `β₂ = 1/2`, `σ₀ = 1/2`, `h₀ = 0`,
  where `ε ≠ 0` and `E[Rᵢ²] ≠ 0` at every step, so the conditional energy varies.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.CoupledFBSDEJ
  LevyStochCalc.Driver

universe u v w

/-- Figure 4, the conditional energy of the orthogonal martingale of the sine-terminal
benchmark. -/
theorem fig_mmart_conditional_energy : APosteriori.PaperSpec.fig_mmart_conditional_energy.{u, v, w}
    := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T _ β₂ a ε k σ₀ h₀ N _ hτ Θ hk hS hF i v Ψ
  refine ⟨HVecTuple.condExp_dM_sq_of_sineCoeffs hS hF i,
    fun x => integral_sineDMbar_const_sq D σ₀ h₀ ε k hτ x i, fun x => ?_,
    exists_integral_sineDMbar_const_sq_ne_iff D σ₀ h₀ ε k hτ hk i⟩
  simp only [v, sineDMbar_const_add_pi_div D σ₀ h₀ ε T hk, neg_sq]

/-- **The hypotheses hold, at an instance where the conditional energy varies.** Over a
probability space carrying a Lévy driver with `d = 1` and `ν = δ₀`, with `𝒢₀ = ⊥` and `T = 1`,
the sine-terminal benchmark at `β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 1/2`, `h₀ = 0`
(so `α = a − εk = 0.4`, the value of §8.1.3) has an exact discrete solution on a grid; there
`k ≠ 0`, `ε ≠ 0`, and the one-step remainder has `E[Rᵢ²] ≠ 0` at every step. -/
theorem fig_mmart_conditional_energy_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N)
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      (2 : ℝ) ≠ 0 ∧ Θ.IsScheme
      ∧ Θ.Follows (sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2)) 0) 1
      ∧ (3 / 10 : ℝ) ≠ 0
      ∧ ∀ i : Fin N, ∫ ω, sineCellRem D (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2))
          (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ))) 2 (1 / N) i ω ^ 2 ∂P
          ≠ 0 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hα : (0 : ℝ) < 1 - |(3 / 10 : ℝ)| * |(2 : ℝ)| := by norm_num [abs_of_pos]
  have hβ₂ : (0 : ℝ) < 1 / 2 := by norm_num
  have hτ₀ := Spec.apostMesh_sine_pos (T := 1) zero_le_one hα hβ₂
    (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2)) 1 (1 - |(3 / 10 : ℝ)| * |(2 : ℝ)|) 0 (1 / 2))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs : (1 : ℝ) / N ≤ apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2)) 1 (1 - |(3 / 10 : ℝ)| * |(2 : ℝ)|) 0 (1 / 2) :=
    ((one_div_lt hτ₀ hNpos).mp hN).le
  obtain ⟨Θπ, hs, hf, -, -⟩ := Spec.wellPosed_two_sided_sine D bot_le hind₀ hτ hα hβ₂
    (σ₀ := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2)) (h₀ := 0)
    (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0) hτs
  refine ⟨Ω, ⊥, inferInstance, P, inferInstance, D, bot_le, hind₀, N, inferInstance, hτ, Θπ,
    two_ne_zero, hs, hf, by norm_num, fun i => ?_⟩
  exact integral_sineCellRem_sq_ne_zero_of_jump_zero D _ 2 hτ i (by simp) two_ne_zero

end APosteriori.Acceptance
