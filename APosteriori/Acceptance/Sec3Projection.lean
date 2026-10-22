/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3Projection
import LevyStochCalc.Driver.Existence

/-!
# The one-step Kunita–Watanabe projection of §3: proofs

## Main statements

* `APosteriori.Acceptance.lem_kw` — Lemma 3.4: existence and uniqueness of the decomposition,
  the Brownian formula and the weak jump formula, which determines the jump integrand.
* `APosteriori.Acceptance.sec3_kw_unique` — the decomposition is unique up to null sets.
* `APosteriori.Acceptance.sec3_orthogonal_witness` — `(ΔWᵢʲ)² − τ` is a nonzero admissible
  increment of energy `2τ²`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver
  APosteriori.CoupledFBSDEJ

universe u v w

/-- Lemma 3.4, the one-step Kunita–Watanabe projection, coordinatewise. -/
theorem lem_kw : APosteriori.PaperSpec.lem_kw.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ τ hτ N i R hR hRm hR0
  choose Z U ΔM h using fun c => exists_isKWDecomp D h𝒢₀ hind₀ hτ i (hR c) (hRm c) (hR0 c)
  exact ⟨Z, U, ΔM, h, fun Z' U' ΔM' h' c => (h c).unique (h' c),
    fun c j => (h c).Z_ae_eq (hR c) j, fun c a ha ham => (h c).condExp_mul_gridJump (hR c) ha ham,
    fun c U' hU' hU'm hw => ((h c).ae_eq_of_forall_condExp_mul_gridJump (hR c) hU' hU'm hw).symm⟩

/-- **The hypotheses of Lemma 3.4 hold for a non-trivial increment.** Over a probability space
carrying a Lévy driver with `d = 1`, `ν = δ₀` and `𝒢₀ = ⊥`, at `τ = 1` and the first step,
`R = (ΔW₀)² − τ` is square integrable, measurable at `t₁` and conditionally centred at `t₀`. -/
theorem lem_kw_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (_ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P),
      MemLp (gridBrownianSq D 1 ((0 : Fin 1) : ℕ) 0) 2 P
      ∧ StronglyMeasurable[enlJoint ⊥ D bot_le (gridNode 1 ((0 : Fin 1) + 1))]
          (gridBrownianSq D 1 ((0 : Fin 1) : ℕ) 0)
      ∧ P[gridBrownianSq D 1 ((0 : Fin 1) : ℕ) 0 | enlJoint ⊥ D bot_le (gridNode 1 (0 : Fin 1))]
          =ᵐ[P] 0 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, memLp_gridBrownianSq one_pos _ 0,
    stronglyMeasurable_gridBrownianSq bot_le one_pos (n := 1) 0 0,
    condExp_gridBrownianSq bot_le hind₀ one_pos (n := 1) 0 0⟩

/-- §3, the backward decomposition is unique up to null sets. -/
theorem sec3_kw_unique : APosteriori.PaperSpec.sec3_kw_unique.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ τ hτ N i R Z Z' U U' ΔM ΔM' h h'
  exact h.unique h'

/-- **The hypotheses of the uniqueness hold**: on the instance of `lem_kw_hypotheses`, the
increment `(ΔW₀)² − τ` has a Kunita–Watanabe decomposition. -/
theorem sec3_kw_unique_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
      (Z : Ω → EuclideanSpace ℝ (Fin 1)) (U : Ω → Lp ℝ 2 (Measure.dirac (0 : ℝ))) (ΔM : Ω → ℝ),
      IsKWDecomp D bot_le hind₀ one_pos (0 : Fin 1) (gridBrownianSq D 1 ((0 : Fin 1) : ℕ) 0) Z U
        ΔM := by
  obtain ⟨Ω, _, P, _, D, hind₀, hR, hRm, hR0⟩ := lem_kw_hypotheses
  obtain ⟨Z, U, ΔM, h⟩ := exists_isKWDecomp D bot_le hind₀ one_pos (0 : Fin 1) hR hRm hR0
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, Z, U, ΔM, h⟩

/-- §3, the increment `(ΔWᵢʲ)² − τ` is an admissible orthogonal increment of energy `2τ²`. -/
theorem sec3_orthogonal_witness : APosteriori.PaperSpec.sec3_orthogonal_witness.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ τ hτ N i j
  have e : ∀ ω, gridDW D τ i j ω ^ 2 - τ = gridBrownianSq D τ i j ω := fun ω => by
    simp only [gridBrownianSq, sq]
  simp_rw [e]
  exact ⟨isAdmissibleIncr_gridBrownianSq h𝒢₀ hind₀ hτ i j, integral_gridBrownianSq_sq hτ i j,
    not_ae_eq_zero_gridBrownianSq hτ i j⟩

/-- **The hypotheses of the orthogonal witness hold**: some probability space carries a Lévy
driver with `d = 1` and `ν = δ_∗`, independent of `𝒢₀ = ⊥`, and at `τ = 1` and `N = 1` there are a
step `i` and a coordinate `j`. -/
theorem sec3_orthogonal_witness_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac ())),
      Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P ∧ (0 : ℝ) < 1
        ∧ Nonempty (Fin 1 × Fin 1) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 Unit (Measure.dirac ())
  exact ⟨Ω, inferInstance, P, inferInstance, D, indep_bot_left _, one_pos, ⟨(0, 0)⟩⟩

end APosteriori.Acceptance
