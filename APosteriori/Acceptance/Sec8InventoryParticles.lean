/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InventoryParticles
import APosteriori.InventoryParticlesReference
import APosteriori.HVecEnlExistence

/-!
# §6.2.4 of the a-posteriori paper: proof of the Euler solution of the particle FBSDE

## Main statements

* `APosteriori.Acceptance.sec8_particles_euler` — the Euler solution of the particle FBSDE.
* `APosteriori.Acceptance.sec8_particles_euler_hypotheses` — its hypotheses hold at the reported
  data on the reported grid, for two particles.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ LevyStochCalc.Driver
  MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- §6.2.4, the Euler solution of the particle FBSDE. -/
theorem sec8_particles_euler : APosteriori.PaperSpec.sec8_particles_euler.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ p _ D h𝒢₀ hind₀ T N hτ c X₀ hR hQ hQbar hQT hQbarT hκ hκa hX₀
    hX₀m
  have hX₀m' : ∀ a, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] (X₀ a) :=
    fun a => by
      rw [levyL2GridDriversEnl_ℱ_zero]
      exact (hX₀m a).mono (le_enlJoint_zero (𝒢₀ := 𝒢₀) D h𝒢₀)
  refine ⟨⟨ParticleRef.tuple _ c X₀ hX₀ hX₀m',
    ParticleRef.isScheme_tuple hR hQ hQbar hQT hQbarT hκ hκa hX₀ hX₀m',
    ParticleRef.follows_tuple hX₀ hX₀m', ParticleRef.tuple_fwd_X_zero hX₀ hX₀m'⟩,
    fun Θ hs hf => ⟨fun k c' => ?_, fun i c' =>
      HVecTuple.Z_apply_ae_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf i c',
      fun k c' => HVecTuple.M_ae_eq_zero_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf c' k,
      fun Θ' hs' hf' h0 => HVecTuple.ae_eq_of_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf hs'
        hf' h0⟩⟩
  filter_upwards [HVecTuple.Y_ae_eq_particle hR hQ hQbar hQT hQbarT hκ hκa hs hf k] with ω h
  exact h c'

/-- **The hypotheses of the Euler solution hold at the reported data.** Over a probability space
carrying a Lévy driver for two particles with jump intensity `δ₀` (`ν(E) = 1`) and the trivial
initial σ-algebra, on the reported grid `T = 1`, `N = 40` and at the reported parameters:
`R > 0`, the costs are nonnegative, `1 + κτ > 0`, `1 + (κ + ā)τ > 0`, and the initial datum
`X₀ = 1/2` (the reported mean) is square integrable and measurable. -/
theorem sec8_particles_euler_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 2 (particleMarks (Measure.dirac (0 : ℝ)) 2))
      (_ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P),
      0 < InvData.reported.R ∧ 0 ≤ InvData.reported.Q ∧ 0 ≤ InvData.reported.Qbar
      ∧ 0 ≤ InvData.reported.QT ∧ 0 ≤ InvData.reported.QbarT
      ∧ 0 < 1 + InvData.reported.κ * (1 / (40 : ℕ))
      ∧ 0 < 1 + (InvData.reported.κ + InvData.reported.abar) * (1 / (40 : ℕ))
      ∧ (∀ _ : Fin 2, MemLp (fun _ : Ω => (1 / 2 : ℝ)) 2 P)
      ∧ (∀ _ : Fin 2, StronglyMeasurable[⊥] (fun _ : Ω => (1 / 2 : ℝ))) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P),
      Nonempty (LevyDriver.{0, 0, 0} P 2 (particleMarks (Measure.dirac (0 : ℝ)) 2)) :=
    LevyDriver.exists 2 (Fin 2 × ℝ) (particleMarks (Measure.dirac (0 : ℝ)) 2)
  exact ⟨Ω, inferInstance, P, inferInstance, D, indep_bot_left _, by norm_num [InvData.reported],
    by norm_num [InvData.reported], by norm_num [InvData.reported],
    by norm_num [InvData.reported], by norm_num [InvData.reported],
    by norm_num [InvData.reported], by norm_num [InvData.reported],
    fun _ => memLp_const _, fun _ => stronglyMeasurable_const⟩

end APosteriori.Acceptance
