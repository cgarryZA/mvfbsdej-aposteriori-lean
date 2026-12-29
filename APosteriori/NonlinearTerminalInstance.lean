/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkInfActivity
import APosteriori.NonlinearTerminal

/-!
# An instance of the scalar feedback system with a nonlinear terminal condition

## Main statements

* `h0Inf_ne_zero` — the jump floor `χ_∞ h` of the infinite-activity benchmark is nonzero for
  `h ≠ 0`.
* `kinkTerminal` — the terminal map `x ↦ x + max x 0`; it is nondecreasing, `2`-Lipschitz and not
  affine.
* `exists_nlTerm_instance` — over the infinite measure `ν_∞` and for this terminal map, the system
  has a solution in the class `𝒮`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
  MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver

/-- The jump floor `χ_∞ h` is nonzero for `Λ > 0` and `h ≠ 0`. -/
theorem h0Inf_ne_zero {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {h : EuclideanSpace ℝ (Fin n)} (hh : h ≠ 0) :
    h0Inf Λ h ≠ 0 := by
  intro h0
  have hmem : ∀ᵐ e ∂nuInf Λ, e ∈ Set.Ioc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hz : h0Inf Λ h =ᵐ[nuInf Λ] 0 := by
    rw [h0]
    exact Lp.coeFn_zero _ _ _
  have hF : ∀ᵐ _e ∂nuInf Λ, False := by
    filter_upwards [hmem, hz, coeFn_h0Inf Λ h] with e he h1 h2
    have h3 : chiInf e • h = 0 := h2.symm.trans h1
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have hs : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' two_pos]
        norm_num
      have hs0 := Real.sqrt_nonneg 2
      have hc := Real.neg_one_le_cos (Real.pi * e)
      have h5 : 0 < 1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e) := by nlinarith
      exact (mul_pos he.1 h5).ne' h4
    · exact hh h4
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hF
  have := nuInf_univ hΛ
  simp [hF] at this

/-- The terminal map `x ↦ x + max x 0`. -/
def kinkTerminal (x : ℝ) : ℝ := x + max x 0

/-- The terminal map `x ↦ x + max x 0` is nondecreasing. -/
theorem monotone_kinkTerminal : Monotone kinkTerminal := fun _ _ h =>
  add_le_add h (max_le_max h le_rfl)

/-- The terminal map `x ↦ x + max x 0` is `2`-Lipschitz. -/
theorem lipschitzWith_kinkTerminal : LipschitzWith 2 kinkTerminal := by
  have h := (LipschitzWith.id (α := ℝ)).add ((LipschitzWith.id (α := ℝ)).max_const 0)
  rwa [one_add_one_eq_two] at h

/-- The terminal map `x ↦ x + max x 0` is not affine. -/
theorem kinkTerminal_not_affine : ¬ ∃ a b : ℝ, ∀ x, kinkTerminal x = a * x + b := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  norm_num [kinkTerminal] at h0 h1 h2
  linarith

/-- **An instance with a nonaffine terminal map and infinite activity.** For every diffusion floor
`σ₀`, some probability space carries a Lévy driver with `d = 1` and the infinite measure `ν_∞` at
`Λ = 1`, on which the scalar feedback system at `κ = 1`, `T = 1`, `g(x) = x + max x 0`,
`h₀ = χ_∞` and `X₀ = 0` has a solution in the class `𝒮` over the enlarged filtration. -/
theorem exists_nlTerm_instance (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (nuInf 1))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
      (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
      (U : Fin 1 → ℝ → Ω → ℝ → ℝ) (γ : Fin 1 → ℝ → Ω → ℝ → ℝ),
      SolutionSEnl D bot_le hind₀ 1
        (nlTermCoeffs (nuInf 1) 1 kinkTerminal σ₀ (h0Inf 1 (EuclideanSpace.single 0 1)))
        (fun _ _ => 0) X Y Z U γ := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (nuInf 1)
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨X, Y, Z, U, γ, h⟩ := (Spec.exists_solutionSEnl_unique_nlTerm (σ₀ := σ₀)
    (h₀ := h0Inf 1 (EuclideanSpace.single 0 1)) D bot_le hind₀ one_pos one_pos one_pos
    lipschitzWith_kinkTerminal monotone_kinkTerminal (ξ₀ := fun _ => 0)
    stronglyMeasurable_const (memLp_const 0)).1
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, X, Y, Z, U, γ, h⟩

end APosteriori
