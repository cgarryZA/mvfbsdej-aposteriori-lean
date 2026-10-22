/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.Sec8
import APosteriori.Acceptance.Sec4
import APosteriori.Acceptance.AppAContinuation
import APosteriori.Acceptance.AppALinearBase
import APosteriori.PaperSpec.AppA

/-!
# Appendix A.3: the hypotheses of the completeness statements can be met

## Main statements

* `APosteriori.Acceptance.app_wp_complete_hypotheses` — a probability space carrying grid
  drivers on `ℝ ⊕₂ L²(δ₀)`.
* `APosteriori.Acceptance.app_wp_full_tuple_complete_hypotheses` — on those drivers, a
  sequence of candidates that is Cauchy for `Dπ` (a constant one).
* `APosteriori.Acceptance.app_wp_finite_continuation_hypotheses` — the well-posedness of the
  homotopy levels of the linear benchmark holds at `λ = 0` and passes from `λ` to `λ + c'` for
  every step up to `c⋆ > 0`.
-/

open MeasureTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori

/-- **The hypotheses of `app_wp_complete` can be met**: a probability space carrying grid drivers
on `ℝ ⊕₂ L²(δ₀)`. -/
theorem app_wp_complete_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : ℕ),
      Nonempty (HGridDrivers P N
        (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ))))) := by
  obtain ⟨Ω, _, P, _, -, N, _, D, -⟩ := rem_exact_effectivity_driver_hypotheses
  exact ⟨Ω, inferInstance, P, inferInstance, N, ⟨D⟩⟩

/-- **The hypotheses of `app_wp_full_tuple_complete` can be met**: on grid drivers on
`ℝ ⊕₂ L²(δ₀)`, a constant sequence of candidates is Cauchy for `Dπ`. -/
theorem app_wp_full_tuple_complete_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : ℕ)
      (D : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 (Measure.dirac (0 : ℝ)))))
      (f : ℕ → HVecCand D 1 1),
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ j : ℕ, K ≤ j → (f i).Dpi (f j) < ε := by
  obtain ⟨Ω, _, P, _, -, N, _, D, -, Θ, -⟩ := rem_exact_effectivity_driver_hypotheses
  exact ⟨Ω, inferInstance, P, inferInstance, N, D, fun _ => Θ,
    fun ε hε => ⟨0, fun _ _ _ _ => by simpa using hε⟩⟩

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Enlarged APosteriori.Spec LevyStochCalc.Driver
  ProbabilityTheory in
/-- **The hypotheses of the iteration of Lemma A.1 hold for the well-posedness of the homotopy
levels.** On the instance of `sec4_hypotheses` (the linear benchmark, `T = 1`), on a grid of `N`
steps: for the levels `C_λ = (1 − λ) C_lin + λ C` from the linear generator `C_lin` with the
constants `β₁, β₂` of Assumption 2.5, the well-posedness `APosteriori.PaperSpec.GridWP` of `C_0`
holds (Appendix A.3(ii)) and, for a step `c⋆ > 0`, the well-posedness of `C_λ`, `λ ∈ [0, 1]`, gives
that of `C_{λ + c'}` for every `c' ∈ (0, min(c⋆, 1 − λ)]` (Lemma A.1). -/
theorem app_wp_finite_continuation_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (β₁ β₂ c : ℝ) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ 0 < c
      ∧ APosteriori.PaperSpec.GridWP (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
          ((linearGenerator (1 : Matrix (Fin 1) (Fin 1) ℝ) β₁ β₂ :
            Coeffs (Measure.dirac (0 : ℝ)) 1 1 1).interp C 0) 1
      ∧ ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        APosteriori.PaperSpec.GridWP (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
          ((linearGenerator (1 : Matrix (Fin 1) (Fin 1) ℝ) β₁ β₂ :
            Coeffs (Measure.dirac (0 : ℝ)) 1 1 1).interp C lam) 1 →
        ∀ c' : ℝ, 0 < c' → c' ≤ min c (1 - lam) →
          APosteriori.PaperSpec.GridWP (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
            ((linearGenerator (1 : Matrix (Fin 1) (Fin 1) ℝ) β₁ β₂ :
              Coeffs (Measure.dirac (0 : ℝ)) 1 1 1).interp C (lam + c')) 1 := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, -, hJ, h22, h23, hG, h25,
    hN⟩ := sec4_hypotheses
  obtain ⟨τ₀, K, hcont⟩ := lem_contstep.{0, 0, 0}
  obtain ⟨Kb, hbase⟩ := app_wp_linear_base.{0, 0, 0}
  obtain ⟨hτ₀, hK, hLhom, hstep⟩ := hcont 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀
    one_pos one_pos 1 one_pos L α β₁ β₂ 1 C ξ₀ hJ h22 h23 hG h25
  obtain ⟨-, hlin⟩ := hbase 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos 1
    one_pos 1 β₁ β₂ h25.constants.β₁_nonneg h25.constants.β₂_nonneg
  set t₀ := τ₀ L 1 ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹
    α β₁ β₂ (compare 1 1) with ht₀
  set g := ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * Real.sqrt (β₁ * β₂) with hg
  have hg0 : 0 ≤ g := by positivity
  obtain ⟨N, hN'⟩ := exists_nat_gt (max (max (N₀ : ℝ) 1) (max (1 / t₀) g))
  have hN1 : (1 : ℝ) < N := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hN')
  have hNpos : (0 : ℝ) < N := one_pos.trans hN1
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hN₀ : N₀ ≤ N := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hN'.le
  have hτt₀ : (1 : ℝ) / N < t₀ := by
    have h1 : 1 / t₀ < N := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hN')
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hτ₀] at h1
    linarith
  have hτ1 : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]
    exact hN1.le
  have hτg : (1 : ℝ) / N * ‖GX (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * Real.sqrt (β₁ * β₂) ≤ 1 := by
    have h1 : g < N := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hN')
    rw [mul_assoc, ← hg, div_mul_eq_mul_div, one_mul, div_le_one hNpos]
    exact h1.le
  obtain ⟨h31, -⟩ := hN N hτ hN₀
  obtain ⟨-, hc⟩ := hstep N hτ h31 hτt₀
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, β₁, β₂, _, N,
    inferInstance, hτ, hC, ?_, ?_, fun lam hlam hw c' hc' hle => hc lam hlam hw c' hc' hle⟩
  · exact one_div_pos.mpr (mul_pos (mul_pos two_pos hK) hLhom)
  · rw [Coeffs.interp_zero]
    exact (hlin N hτ hτ1 hτg).1

end APosteriori.Acceptance
