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

Each benchmark is time-independent on `[0, T]`. Its admissibility over the constant filtration
`ℱ_T` gives Assumptions 2.3 and 2.5 over `ℱ` and their interior conditions at every
`t ∈ [0, T]` (`APosteriori.Spec.lipInteriorAt_of_timeIndependent`,
`APosteriori.Spec.mono27At_of_timeIndependent`).

## Main statements

* `APosteriori.Acceptance.rem_joint_admiss_every_t`
* `APosteriori.Acceptance.app_inventory_admissible_every_t`
* `APosteriori.Acceptance.sec8_fulllaw_admiss_every_t`
* `APosteriori.Acceptance.sec8_sine_admiss_every_t`
* `APosteriori.Acceptance.sec8_nonlinmean_admiss_every_t`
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
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T hn hm hT G abar cbar Gbar β₁ β₂ σ₀ h₀ hG hβ₁ hβ₂ hβ₂m hcbar
    hGbar hdet
  obtain ⟨-, -, -, h23, h25, -⟩ := rem_joint_admiss (Filtration.const ℝ (ℱ T) (ℱ.le T)) P ν n m d
    T hn hm hT G abar cbar Gbar β₁ β₂ σ₀ h₀ hG hβ₁ hβ₂ hβ₂m hcbar hGbar hdet 0
    stronglyMeasurable_const MemLp.zero
  have hti := timeIndependent_bench (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨h23.of_const_of_timeIndependent hT hti, h25.of_const_of_timeIndependent hT hti,
    fun t ht => ⟨lipInteriorAt_of_timeIndependent hT hti h23.interior ht,
      mono27At_of_timeIndependent hT hti h25.interior ht⟩⟩

/-- Convention 3.1, the inventory benchmark satisfies its hypotheses at every time. -/
theorem app_inventory_admissible_every_t :
    APosteriori.PaperSpec.app_inventory_admissible_every_t.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n d T κ abar R Q Qbar QT QbarT σ₀ h₀ hn hT hR hQ hQbar hQT hQbarT
  obtain ⟨-, -, h23, h25, -⟩ := app_inventory_admissible (Filtration.const ℝ (ℱ T) (ℱ.le T)) P ν
    n d T κ abar R Q Qbar QT QbarT σ₀ h₀ 0 hn hT hR hQ hQbar hQT hQbarT stronglyMeasurable_const
    MemLp.zero
  have hti := timeIndependent_inventory (ν := ν) (κ := κ) (abar := abar) (R := R) (Q := Q)
    (Qbar := Qbar) (QT := QT) (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨h23.of_const_of_timeIndependent hT hti, h25.of_const_of_timeIndependent hT hti,
    fun t ht => ⟨lipInteriorAt_of_timeIndependent hT hti h23.interior ht,
      mono27At_of_timeIndependent hT hti h25.interior ht⟩⟩

/-- Convention 3.1, the full-tuple-law variant satisfies its hypotheses at every time. -/
theorem sec8_fulllaw_admiss_every_t : APosteriori.PaperSpec.sec8_fulllaw_admiss_every_t.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T β₁ β₂ lX lY lZ lU σ₀ h₀ hT hβ₁ hβ₂ hνE hPD
  obtain ⟨-, -, h23, ⟨b₁, b₂, hb₁, hb₂, h25, -⟩, -⟩ :=
    sec8_fulllaw_admiss (Filtration.const ℝ (ℱ T) (ℱ.le T)) P ν T β₁ β₂ lX lY lZ lU σ₀ h₀ 0 hT
      hβ₁ hβ₂ hνE hPD stronglyMeasurable_const MemLp.zero
  have hti := timeIndependent_correctedFullTuple (ν := ν) (β₁ := β₁) (β₂ := β₂) (lX := lX)
    (lY := lY) (lZ := lZ) (lU := lU) (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨h23.of_const_of_timeIndependent hT hti, b₁, b₂, hb₁, hb₂,
    h25.of_const_of_timeIndependent hT hti,
    fun t ht => ⟨lipInteriorAt_of_timeIndependent hT hti h23.interior ht,
      mono27At_of_timeIndependent hT hti h25.interior ht⟩⟩

/-- Convention 3.1, the sine-terminal benchmark satisfies its hypotheses at every time. -/
theorem sec8_sine_admiss_every_t : APosteriori.PaperSpec.sec8_sine_admiss_every_t.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T β₂ a ε k σ₀ h₀ hT hε hk hα hβ₂
  obtain ⟨-, -, h23, h25, -⟩ := sec8_sine_admiss (Filtration.const ℝ (ℱ T) (ℱ.le T)) P ν T β₂ a
    ε k σ₀ h₀ 0 hT hε hk hα hβ₂ stronglyMeasurable_const MemLp.zero
  have hti := timeIndependent_sine (ν := ν) (β₂ := β₂) (a := a) (ε := ε) (k := k) (σ₀ := σ₀)
    (h₀ := h₀) T
  exact ⟨h23.of_const_of_timeIndependent hT hti, h25.of_const_of_timeIndependent hT hti,
    fun t ht => ⟨lipInteriorAt_of_timeIndependent hT hti h23.interior ht,
      mono27At_of_timeIndependent hT hti h25.interior ht⟩⟩

/-- Convention 3.1, the benchmark with nonlinear mean dependence satisfies its hypotheses at every
time. -/
theorem sec8_nonlinmean_admiss_every_t :
    APosteriori.PaperSpec.sec8_nonlinmean_admiss_every_t.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T lam hT hlam
  obtain ⟨-, -, h23, h25, -, hti, -⟩ := nonlinMean_assumptionsB
    (ℱ := Filtration.const ℝ (ℱ T) (ℱ.le T)) (P := P) (ν := ν) hT hlam
    (ξ₀ := 0) stronglyMeasurable_const MemLp.zero
  exact ⟨h23.of_const_of_timeIndependent hT hti, h25.of_const_of_timeIndependent hT hti,
    fun t ht => ⟨lipInteriorAt_of_timeIndependent hT hti h23.interior ht,
      mono27At_of_timeIndependent hT hti h25.interior ht⟩⟩

end APosteriori.Acceptance
