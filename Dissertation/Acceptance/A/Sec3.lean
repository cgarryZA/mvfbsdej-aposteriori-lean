/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.A.Sec3
import Dissertation.WellPosedness.Existence.GlobalEnl
import Dissertation.WellPosedness.Spec.Bridge22
import Dissertation.WellPosedness.Spec.Bridge25
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Dissertation.WellPosedness.System.JumpLeftEnergy
import Dissertation.WellPosedness.Spec.Thm35
import Dissertation.WellPosedness.Existence.CadlagVersion
import Dissertation.WellPosedness.Robustness.Regular
import Dissertation.WellPosedness.Spec.Thm33
import Dissertation.Acceptance.A.Solution

/-!
# Section 3 of the well-posedness paper: proof of Theorem 3.5

## Main statements

* `Dissertation.Acceptance.A.thm_cwp` — Theorem 3.5, existence and uniqueness.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.Acceptance.A

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Existence
  Dissertation.WellPosedness.Stability Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.Enlarged

universe u v w

/-- Theorem 3.5, existence and uniqueness. -/
theorem thm_cwp : PaperSpec.A.thm_cwp.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm hd T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  refine ⟨?_, ?_⟩
  · have hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → ∀ t : ℝ,
        MeasurableSet[enlJoint 𝒢₀ D h𝒢₀ t] s := by
      intro s hs h0 t
      have h0' := measurableSet_enlJoint_of_null D h𝒢₀ hs h0
      rcases le_total 0 t with ht | ht
      · exact (enlJoint 𝒢₀ D h𝒢₀).mono ht _ h0'
      · exact enlJoint_le_of_nonpos D h𝒢₀ ht _ h0'
    obtain ⟨X, Y, Z, U, γ, h, -⟩ :=
      exists_paperSolutionEnl_unique_of_assumptions D h𝒢₀ hind₀ hn hm hd hT hJ h22 h23 hG h25
    obtain ⟨X', Y', h', hX', hY', -⟩ :=
      h.exists_cadlag_version hT.le (jointBorel_iff.mp hJ).1.toCoeffBorel hnull
    exact ⟨X', Y', Z, U, solution_of_paperSolutionEnl hT.le h' hX' hY'⟩
  · rintro X₁ X₂ Y₁ Y₂ Z₁ Z₂ U₁ U₂ ⟨⟨⟨γ₁, h₁⟩, -, -⟩, -, -⟩ ⟨⟨⟨γ₂, h₂⟩, -, -⟩, -, -⟩
    exact PaperWeakSolutionIntEnl.uniqueness_of_assumptions D h𝒢₀ hind₀ hn hm hd hT hJ h23 hG
      h25 _ X₁ X₂ Y₁ Y₂ Z₁ Z₂ U₁ U₂ γ₁ γ₂ h₁ h₂

end Dissertation.Acceptance.A
