/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2StateLaw
import APosteriori.StateLawTransfer

/-!
# The state-law case of §2.3: proofs

## Main statements

* `APosteriori.Acceptance.sec2_state_law_marginal` — the `X`-marginal is nonexpansive for
  `W₂`, takes the law of a tuple to the law of its forward component, and fixes the origin.
* `APosteriori.Acceptance.sec2_state_law_eval` — the lifted coefficients read at a tuple law
  are the state-law ones read at the state law.
* `APosteriori.Acceptance.sec2_state_law_transfer` — the state-law assumptions give
  Assumptions 2.2, 2.3, C.1 and 6.4, the joint Borel measurability of §2.3 and the nodewise bound
  for the tuple-law coefficients, with the same constants.
-/

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori

universe u v

/-- §2, the state marginal of a law. -/
theorem sec2_state_law_marginal : APosteriori.PaperSpec.sec2_state_law_marginal.{u, v} := by
  intro Ω _ P _ E _ ν _ _ n m d
  exact ⟨w2P_margX_le_w2H, fun Θ hΘ => margX_lawP2 hΘ, margX_dirac 0⟩

open MeasureTheory in
/-- **The hypotheses of `sec2_state_law_marginal` can be met**: `δ₀` on `ℝ` is a probability
measure, σ-finite, on a countably generated space. -/
theorem sec2_state_law_marginal_hypotheses :
    IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧ SigmaFinite (Measure.dirac (0 : ℝ)) ∧
      MeasurableSpace.CountablyGenerated ℝ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

open MeasureTheory in
/-- **The hypotheses of `sec2_state_law_eval` can be met**: on `(ℝ, δ₀)` with marks `(ℝ, δ₀)`,
the zero tuple is square integrable. -/
theorem sec2_state_law_eval_hypotheses :
    IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧ SigmaFinite (Measure.dirac (0 : ℝ)) ∧
      MemLp (fun _ : ℝ =>
        (0 : MVFBSDEJ.WellPosedness.System.TupleH (Measure.dirac (0 : ℝ)) 1 1 1)) 2
        (Measure.dirac (0 : ℝ)) :=
  ⟨inferInstance, inferInstance, memLp_const 0⟩

/-- §2.3, the lifted coefficients read at a tuple law are the state-law ones at the state law. -/
theorem sec2_state_law_eval : APosteriori.PaperSpec.sec2_state_law_eval.{u, v} := by
  intro Ω _ P _ E _ ν _ _ n m d b σ h f g Θ hΘ t θ
  simp only [ofStateLaw, margX_lawP2 hΘ, and_self]

open MeasureTheory APosteriori.Spec MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System in
/-- §2.3, the state-law assumptions lift to the tuple-law coefficients with the same constants. -/
theorem sec2_state_law_transfer : APosteriori.PaperSpec.sec2_state_law_transfer.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T L Lμ b σ h f g hL hLμ
  exact ⟨originValues_ofStateLaw_iff, jointBorel_ofStateLaw, assumption23_ofStateLaw hL,
    fun t hS => hS.lipInteriorAt hL, assumptionC1_ofStateLaw hLμ, coeffTimeRegular_ofStateLaw⟩

/-- **The hypotheses of the transfer hold** at `L = L_μ = 0`. -/
theorem sec2_state_law_transfer_hypotheses : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 :=
  ⟨le_rfl, le_rfl⟩

end APosteriori.Acceptance
