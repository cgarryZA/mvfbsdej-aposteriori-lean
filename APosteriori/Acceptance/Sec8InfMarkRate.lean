/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InfMarkRate
import APosteriori.InfMarkRate

/-!
# §6.1.5 of the a-posteriori paper: proofs for the rate of the simulated marks

## Main statements

* `APosteriori.Acceptance.sec8_infmark_rate` — the marks `e > η` have mass and mean rate
  `Λ (η⁻¹ − 1)`, which is `999` at `Λ = 1`, `η = 10⁻³`.
* `APosteriori.Acceptance.sec8_infmark_rate_hypotheses` — its hypotheses hold at the printed
  `Λ = 1`, `η = 10⁻³`, over a probability space carrying a Poisson random measure of intensity
  `dt ⊗ ν`.
-/

open MeasureTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori

universe u w

/-- §6.1.5, the rate of the simulated marks. -/
theorem sec8_infmark_rate : APosteriori.PaperSpec.sec8_infmark_rate.{u, w} := by
  have h999 : (1 : ℝ) * ((1 / 1000 : ℝ)⁻¹ - 1) = 999 := by norm_num
  refine ⟨fun Λ η hΛ hη hη1 => ⟨intervalIntegral_div_sq Λ hη hη1, nuInf_Ioi hΛ.le hη hη1,
    fun P _ N s t hs hst => lintegral_count_Ioc_prod_Ioi_nuInf N hΛ.le hη hη1 hs hst⟩, ?_, h999,
    ?_⟩
  · rw [intervalIntegral_div_sq 1 (by norm_num) (by norm_num), h999]
  · rw [nuInf_Ioi zero_le_one (by norm_num) (by norm_num), h999]
    norm_num

/-- **The hypotheses of the rate statement hold at the printed `Λ = 1`, `η = 10⁻³`**, and some
probability space carries a Poisson random measure of intensity `dt ⊗ ν` for `ν = e⁻² de` on
`(0, 1]`, with the time interval `(0, 1]`. -/
theorem sec8_infmark_rate_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
        Nonempty (LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P (nuInf 1)) :=
  ⟨by norm_num, by norm_num, by norm_num, le_rfl, zero_le_one,
    LevyStochCalc.Poisson.PoissonRandomMeasure.exists_of_sigmaFinite ℝ (nuInf 1)⟩

end APosteriori.Acceptance
