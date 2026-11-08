/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Conv31Benchmarks
import APosteriori.Spec.TimeIndependentNodes
import APosteriori.Acceptance.AppDAdmissibility
import APosteriori.Acceptance.AppDBenchAdmiss
import APosteriori.Acceptance.Sec8NonlinearMean

/-!
# Convention 3.1, the benchmark hypotheses at every time: proofs

The benchmark is time-independent on `[0, T]`. Its admissibility over the constant filtration
`ℱ_T` gives Assumptions 2.3 and 2.5 over `ℱ` and their interior conditions at every
`t ∈ [0, T]` (`APosteriori.Spec.lipInteriorAt_of_timeIndependent`,
`APosteriori.Spec.mono27At_of_timeIndependent`).

## Main statements

* `APosteriori.Acceptance.rem_joint_admiss_every_t`
-/

open MeasureTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
        MVFBSDEJ.Law APosteriori.Law

universe u v

/-- Convention 3.1, the linear benchmark family satisfies its hypotheses at every time. -/
theorem rem_joint_admiss_every_t : APosteriori.PaperSpec.rem_joint_admiss_every_t.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T hn hm hT G abar cbar Gbar β₁ β₂ σ₀ h₀ hG hβ₁ hβ₂ hβ₂m
    hGbar hdet
  obtain ⟨-, h23, h25, -⟩ := rem_joint_admiss (Filtration.const ℝ (ℱ T) (ℱ.le T)) P ν n m d
    T hn hm hT G abar cbar Gbar β₁ β₂ σ₀ h₀ hG hβ₁ hβ₂ hβ₂m hGbar hdet
  have hti := timeIndependent_bench (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨h23.of_const_of_timeIndependent hT hti, h25.of_const_of_timeIndependent hT hti,
    fun t ht => ⟨lipInteriorAt_of_timeIndependent hT hti h23.interior ht,
      mono27At_of_timeIndependent hT hti h25.interior ht⟩⟩

end APosteriori.Acceptance
