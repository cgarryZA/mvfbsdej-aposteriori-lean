/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9ExtraFloor
import APosteriori.HVecEnlTheorems
import APosteriori.Acceptance.Sec8MMode

/-!
# §7.2.1 of the a-posteriori paper, the martingale floor of the true error: proofs

## Main statements

* `APosteriori.Acceptance.sec9_martingale_floor` — with `M̂ = 0`, `Dπ ≥ 𝔼|M_N|²`, and
  `sec9_martingale_floor_hypotheses` — its hypothesis holds for a candidate with zero martingale
  against a reference with a nonzero terminal martingale.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §7.2.1, with `M̂ = 0` the true error is at least the terminal energy of the reference
martingale. -/
theorem sec9_martingale_floor : APosteriori.PaperSpec.sec9_martingale_floor.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N hτ n m Θ Θ' hM
  have hX := Finset.le_sup' (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P)
    (Finset.mem_univ 0)
  have hY := Finset.le_sup' (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P)
    (Finset.mem_univ 0)
  have hX0 : 0 ≤ ∑ a, ∫ ω, (Θ.X a 0 ω - Θ'.X a 0 ω) ^ 2 ∂P :=
    Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _
  have hY0 : 0 ≤ ∑ c, ∫ ω, (Θ.Y c 0 ω - Θ'.Y c 0 ω) ^ 2 ∂P :=
    Finset.sum_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _
  have hZ : 0 ≤ ∑ i, (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ
      * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ => mul_nonneg (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ_nonneg
      (Finset.sum_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _)
  have hMN : ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P
      = ∑ c, ∫ ω, Θ'.M c (Fin.last N) ω ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun c _ => integral_congr_ae ?_
    filter_upwards [hM c] with ω hω
    rw [hω, Pi.zero_apply]
    ring
  unfold HVecCand.Dpi
  rw [hMN]
  linarith

/-- **The hypothesis of the martingale floor holds with a positive floor.** At the benchmark of
`sec8_Mmode_hypotheses`, the candidate with the states and integrands of the exact solution and a
nonzero admissible martingale serves as the reference, and the exact solution, whose martingale
vanishes, as the candidate with `M̂ = 0`; the floor `𝔼|M_N|²` is positive. -/
theorem sec9_martingale_floor_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (N : ℕ)
      (hτ : 0 < (1 : ℝ) / N) (Θ Θ' : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
      (∀ c, Θ.M c (Fin.last N) =ᵐ[P] 0) ∧ 0 < ∑ c, ∫ ω, Θ'.M c (Fin.last N) ω ^ 2 ∂P := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, -, N, _, hτ, Θπ, Θ, -, -, -, hM, -, -, -, hpos⟩ :=
    sec8_Mmode_hypotheses
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, N, hτ, Θπ.cand, Θ,
    fun c => hM c _, hpos⟩

end APosteriori.Acceptance
