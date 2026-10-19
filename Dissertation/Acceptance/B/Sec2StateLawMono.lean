/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec2StateLawMono
import Dissertation.Aposteriori.StateLawPairing

/-!
# State-law specialisation: monotonicity, proofs

## Main statements

* `Dissertation.Acceptance.B.sec2_state_law_mono` — the lift of the interior inequality of
  Assumption 2.5, Assumption 2.5 and the node conditions of Convention 3.1.
* `Dissertation.Acceptance.B.sec2_state_law_mono_hypotheses` — the zero state-law coefficients
  meet the node hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.Aposteriori Dissertation.Aposteriori.Spec Dissertation.Law

universe u v

/-- §2, monotonicity in the state-law case. -/
theorem sec2_state_law_mono : PaperSpec.B.sec2_state_law_mono.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T N L α β₁ β₂ G b σ h f g
  refine ⟨fun t => mono27At_ofStateLaw_iff, ⟨fun hA => ⟨hA.terminal, ?_, hA.constants⟩,
    fun hS => ⟨hS.terminal, ?_, hS.constants⟩⟩, fun hL hN => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · exact hA.interior.mono fun t ht => mono27At_ofStateLaw_iff.mp ht
  · exact hS.interior.mono fun t ht => mono27At_ofStateLaw_iff.mpr ht
  · exact (hN i hi).1.lipInteriorAt hL
  · exact mono27At_ofStateLaw_iff.mpr (hN i hi).2

/-- **The node hypotheses of the state-law monotonicity transfer can be met**: on every filtered
probability space, for the state-law coefficients `b̃ = σ̃ = h̃ = f̃ = 0`, the state-law Lipschitz
bound holds with `L = 0` and the interior inequality of Assumption 2.5 in the state-law case holds
with `G = 1` and `β₁ = β₂ = 0`, at every time. -/
theorem sec2_state_law_mono_hypotheses {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ) :
    StateLawLipschitzAt ℱ P t 0
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)))
        (fun _ _ _ => (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ))))
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1)))
      ∧ PaperSpec.B.StateLawMono27At ℱ P t (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)))
        (fun _ _ _ => (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac (0 : ℝ))))
        (fun _ _ _ => (0 : EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨fun Θ Θ' _ _ _ _ => Eventually.of_forall fun ω => by simp, fun p _ p' _ => ?_⟩
  simp [PaperSpec.B.stateLawPairing]

end Dissertation.Acceptance.B
