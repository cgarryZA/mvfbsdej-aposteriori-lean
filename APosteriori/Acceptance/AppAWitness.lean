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
* `APosteriori.Acceptance.app_wp_hom_source_lip_hypotheses` — the hypotheses of (A.14) hold
  together on a grid of the linear benchmark, which carries candidates.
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
constants `β₁, β₂` of (A4), the well-posedness `APosteriori.PaperSpec.GridWP` of `C_0`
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
  obtain ⟨⟨τs, Cs, hP⟩, ⟨Lhom, hH⟩, hall⟩ := lem_contstep.{0, 0, 0}
  have h := hall τs Cs hP Lhom hH 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos
    1 one_pos L α β₁ β₂ 1 C ξ₀ hJ h22 h23 hG h25
  have hLhom := (hH 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos 1 one_pos L α
    β₁ β₂ 1 C ξ₀ hJ h22 h23 hG h25).1
  dsimp only at h hLhom
  obtain ⟨hτ₀, hstep⟩ := h
  generalize ht₀ : τs _ _ _ _ (min 1 α) β₁ β₂ (compare 1 1) = t₀ at hτ₀ hstep
  generalize hK : Real.sqrt (Cs _ _ _ _ (min 1 α) β₁ β₂ (compare 1 1)) = K at hstep
  generalize hLh : Lhom _ 1 = Lh at hLhom hstep
  have hK0 : 0 ≤ K := hK ▸ Real.sqrt_nonneg _
  have hKL : 0 ≤ 2 * K * Lh := mul_nonneg (mul_nonneg zero_le_two hK0) hLhom.le
  obtain ⟨N, hN'⟩ := exists_nat_gt (max (max (N₀ : ℝ) 1) (1 / t₀))
  have hN1 : (1 : ℝ) < N := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hN')
  have hNpos : (0 : ℝ) < N := one_pos.trans hN1
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hN₀ : N₀ ≤ N := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hN'.le
  have hτt₀ : (1 : ℝ) / N < t₀ := by
    have h1 : 1 / t₀ < N := (le_max_right _ _).trans_lt hN'
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hτ₀] at h1
    linarith
  obtain ⟨h31, -⟩ := hN N hτ hN₀
  obtain ⟨-, hc⟩ := hstep N hτ h31 hτt₀
  have hpos : 0 < 2 * K * Lh + 1 := by linarith
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, β₁, β₂,
    1 / (2 * K * Lh + 1), N, inferInstance, hτ, hC, one_div_pos.mpr hpos, ?_,
    fun lam hlam hw c' hc' hle => ?_⟩
  · rw [Coeffs.interp_zero]
    exact gridWP_linearGenerator 𝒢₀ D h𝒢₀ hind₀ hτ 1 h25.constants.β₁_nonneg
      h25.constants.β₂_nonneg
  have hc'c : c' * (2 * K * Lh + 1) ≤ 1 := (le_div_iff₀ hpos).mp (hle.trans (min_le_left _ _))
  have hKc : 2 * K * Lh * c' ≤ 1 := by nlinarith
  intro s ξ hξ hξm
  exact hc lam hlam c' hc' (hle.trans (min_le_right _ _)) hKc ξ hξ hξm
    (fun s' => hw s' ξ hξ hξm) s


open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Enlarged APosteriori.Spec LevyStochCalc.Driver
  ProbabilityTheory in
/-- **The hypotheses of (A.14) hold together.** On the instance of `sec4_hypotheses` (the linear
benchmark, `T = 1`), on a grid of `N` steps: the joint Borel measurability of §2.2, (A1), (A2) and
(A4) with constants `L, α, β₁, β₂`, the full rank of `G = 1`, Convention 3.1 on the
grid, and `𝒮_π` on the grid has an element. -/
theorem app_wp_hom_source_lip_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (N : ℕ) (_ : NeZero N) (hτ : 0 < (1 : ℝ) / N),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C
      ∧ Convention31 (enlJoint 𝒢₀ D h𝒢₀) P 1 N 1 L β₁ β₂ C
      ∧ Nonempty (HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1) := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, -, hJ, h22, h23, hG, h25,
    hN⟩ := sec4_hypotheses
  haveI : NeZero (N₀ + 1) := ⟨Nat.succ_ne_zero N₀⟩
  have hτ : 0 < (1 : ℝ) / ((N₀ + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨h31, Θ, -⟩ := hN (N₀ + 1) hτ (Nat.le_succ N₀)
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀ + 1,
    inferInstance, hτ, hC, hJ, h22, h23, hG, h25, h31, ⟨Θ.cand⟩⟩

end APosteriori.Acceptance
