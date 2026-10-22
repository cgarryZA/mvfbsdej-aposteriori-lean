/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3Increments
import APosteriori.IncrementCovariances

/-!
# The increment identities of Definition 3.3: proofs

## Main statements

* `APosteriori.Acceptance.def_incr_identities` — the five increment identities of
  Definition 3.3.
* `APosteriori.Acceptance.def_incr_identities_hypotheses` — a probability space carrying a
  Lévy driver, an independent initial σ-algebra, a grid with `τ = T / N > 0` and a nonzero
  square-integrable mark profile measurable at `t₀`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc.Driver
  APosteriori.CoupledFBSDEJ

universe u v w

/-- Definition 3.3, the increment identities. -/
theorem def_incr_identities : APosteriori.PaperSpec.def_incr_identities.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ d P _ D h𝒢₀ hind₀ T N hτ i
  exact ⟨fun j => condExp_gridDW D h𝒢₀ hind₀ hτ i j,
    fun ha ham => condExp_gridJump D h𝒢₀ hind₀ hτ i ha ham,
    fun j _ ha ham => condExp_gridDW_mul_gridJump D h𝒢₀ hind₀ hτ i j ha ham,
    fun j k => condExp_gridDW_mul_gridDW D h𝒢₀ hind₀ hτ i j k,
    fun ha ham ha' ham' => condExp_gridJump_mul_gridJump D h𝒢₀ hind₀ hτ i ha ham ha' ham'⟩

/-- **The hypotheses of the increment identities hold.** Over a probability space carrying a
Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥`, the grid `T = N = 1` has
`τ = T / N > 0`, and the constant mark profile `1 ∈ L²(δ₀)`, of norm one, is square integrable
and measurable at `t₀`. -/
theorem def_incr_identities_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (_ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
      (_ : (0 : ℝ) < 1 / ((1 : ℕ) : ℝ)) (a : Ω → Lp ℝ 2 (Measure.dirac (0 : ℝ))),
      MemLp a 2 P
      ∧ StronglyMeasurable[enlJoint ⊥ D bot_le (gridNode (1 / ((1 : ℕ) : ℝ)) ((0 : Fin 1) : ℕ))]
          a
      ∧ ∀ ω, ‖a ω‖ = 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, by norm_num,
    fun _ => Lp.const 2 (Measure.dirac (0 : ℝ)) (1 : ℝ), memLp_const _, stronglyMeasurable_const,
    fun _ => ?_⟩
  rw [Lp.norm_const' _ _ _ (by norm_num) ENNReal.ofNat_ne_top]
  simp

end APosteriori.Acceptance
