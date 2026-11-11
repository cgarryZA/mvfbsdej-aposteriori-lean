/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Regret
import APosteriori.InventoryRegret
import APosteriori.HVecEnlExistence

/-!
# §6.2.4 of the a-posteriori paper: proofs of the regret identity and the minimiser

## Main statements

* `APosteriori.Acceptance.sec8_regret_identity` — Proposition 6.2(i).
* `APosteriori.Acceptance.sec8_particles_minimiser` — `u⋆` is the minimiser of `J_{π,p}`.
* `APosteriori.Acceptance.sec8_regret_hypotheses` — the hypotheses of both hold at the reported
  data on the reported grid, for two particles.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ LevyStochCalc.Driver
  MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- Proposition 6.2(i). -/
theorem sec8_regret_identity : APosteriori.PaperSpec.sec8_regret_identity.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ p _ D h𝒢₀ hind₀ T N _ hτ c X₀ hR hQ hQbar hQT hQbarT _ hX₀ hX₀m u
    hu hu2
  have hX₀m' : ∀ a, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] (X₀ a) :=
    fun a => by
      rw [levyL2GridDriversEnl_ℱ_zero]
      exact (hX₀m a).mono (le_enlJoint_zero (𝒢₀ := 𝒢₀) D h𝒢₀)
  rw [regret_eq_sum hR hQ hQbar hQT hQbarT hX₀ hX₀m' hu hu2]
  simp only [ctrlGap, sq_abs]
  rfl

/-- §6.2.4, the minimiser of the discretised cost. -/
theorem sec8_particles_minimiser : APosteriori.PaperSpec.sec8_particles_minimiser.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ p _ D h𝒢₀ hind₀ T N hτ c X₀ hR hQ hQbar hQT hQbarT hX₀ hX₀m
  have hX₀m' : ∀ a, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] (X₀ a) :=
    fun a => by
      rw [levyL2GridDriversEnl_ℱ_zero]
      exact (hX₀m a).mono (le_enlJoint_zero (𝒢₀ := 𝒢₀) D h𝒢₀)
  refine ⟨fun i ω a => ?_, isAdaptedCtrl_optCtrl hX₀m', isL2Ctrl_optCtrl hX₀,
    fun u hu => costJENN_optCtrl_le hR hQ hQbar hQT hQbarT hX₀ hX₀m' hu,
    fun u hu h => optCtrl_unique hR hQ hQbar hQT hQbarT hX₀ hX₀m' hu h⟩
  rw [ctrlState_optCtrl]
  rfl

/-- **The hypotheses of Proposition 6.2 hold at the reported data.** Over a probability space
carrying a Lévy driver for two particles with jump intensity `δ₀` (`ν(E) = 1`) and the trivial
initial σ-algebra, on the reported grid `T = 1`, `N = 40` and at the reported parameters
(`InvData.reported`): `R > 0`, the costs are nonnegative, `Pᵢ, Πᵢ ≥ 0` and `φᵢ, φ̄ᵢ ∈ [0, 1]` at
every node, the initial datum `X₀ = 1/2` (the reported mean) is square integrable and
measurable, and the zero control is adapted and square integrable. -/
theorem sec8_regret_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 2 (particleMarks (Measure.dirac (0 : ℝ)) 2))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
      (hτ : (0 : ℝ) < 1 / (40 : ℕ)),
      0 < InvData.reported.R ∧ 0 ≤ InvData.reported.Q ∧ 0 ≤ InvData.reported.Qbar
      ∧ 0 ≤ InvData.reported.QT ∧ 0 ≤ InvData.reported.QbarT
      ∧ (∀ i : Fin (40 + 1), 0 ≤ InvData.reported.Pr (1 / (40 : ℕ)) 40 i
        ∧ 0 ≤ InvData.reported.Pb (1 / (40 : ℕ)) 40 i
        ∧ 0 ≤ 1 - 1 / (40 : ℕ) * (InvData.reported.κ
          + InvData.reported.Pr (1 / (40 : ℕ)) 40 i / InvData.reported.R)
        ∧ 1 - 1 / (40 : ℕ) * (InvData.reported.κ
          + InvData.reported.Pr (1 / (40 : ℕ)) 40 i / InvData.reported.R) ≤ 1
        ∧ 0 ≤ 1 - 1 / (40 : ℕ) * (InvData.reported.κ + InvData.reported.abar
          + InvData.reported.Pb (1 / (40 : ℕ)) 40 i / InvData.reported.R)
        ∧ 1 - 1 / (40 : ℕ) * (InvData.reported.κ + InvData.reported.abar
          + InvData.reported.Pb (1 / (40 : ℕ)) 40 i / InvData.reported.R) ≤ 1)
      ∧ (∀ _ : Fin 2, MemLp (fun _ : Ω => (1 / 2 : ℝ)) 2 P)
      ∧ (∀ _ : Fin 2, StronglyMeasurable[⊥] (fun _ : Ω => (1 / 2 : ℝ)))
      ∧ IsAdaptedCtrl (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ 40)
          (fun _ _ _ => (0 : ℝ))
      ∧ IsL2Ctrl P (N := 40) (p := 2) (fun _ _ _ => (0 : ℝ)) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P),
      Nonempty (LevyDriver.{0, 0, 0} P 2 (particleMarks (Measure.dirac (0 : ℝ)) 2)) :=
    LevyDriver.exists 2 (Fin 2 × ℝ) (particleMarks (Measure.dirac (0 : ℝ)) 2)
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hτ : (0 : ℝ) < 1 / (40 : ℕ) := by norm_num
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, hτ, by norm_num [InvData.reported],
    by norm_num [InvData.reported], by norm_num [InvData.reported],
    by norm_num [InvData.reported], by norm_num [InvData.reported], fun i => ?_,
    fun _ => memLp_const _, fun _ => stronglyMeasurable_const,
    fun _ _ => stronglyMeasurable_const, fun _ _ => memLp_const _⟩
  exact regret_hypotheses_of InvData.reported (by norm_num [InvData.reported])
    (by norm_num [InvData.reported]) (by norm_num [InvData.reported])
    (by norm_num [InvData.reported]) (by norm_num [InvData.reported])
    (by norm_num [InvData.reported]) (by norm_num [InvData.reported]) (by norm_num)
    (by norm_num [InvData.reported]) (by norm_num [InvData.reported]) i

end APosteriori.Acceptance
