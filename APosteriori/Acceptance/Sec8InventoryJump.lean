/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InventoryJump
import APosteriori.InventoryJump
import APosteriori.Acceptance.Sec8Inventory

/-!
# §6.2.4 of the a-posteriori paper: proofs for the jump integrand of the inventory benchmark

## Main statements

* `APosteriori.Acceptance.sec8_inventory_jump_nonzero` — the jump integrand of every exact
  discrete solution of the inventory benchmark is nonzero at every step.
* `APosteriori.Acceptance.sec8_inventory_jump_nonzero_hypotheses` — its hypotheses hold at
  the reported costs on the grid `N = 40`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori MVFBSDEJ.Acceptance APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §6.2.4, the jump integrand of the inventory benchmark is nonzero. -/
theorem sec8_inventory_jump_nonzero : APosteriori.PaperSpec.sec8_inventory_jump_nonzero.{u, v, w} :=
    by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n κ abar R Q Qbar QT QbarT σ₀ h₀ Θ hR hQ
    hQbar hQT hQbarT hκ hmesh hh hs hf i
  exact HVecTuple.jump_ne_zero_inventory hR hQ hQT hκ hτ hmesh hh hs hf i

/-- **The hypotheses of the nonzero jump integrand hold at the reported costs.** Over a
probability space carrying a Lévy driver with `d = 1` and a single mark of mass `ν(E) = 1`
(`ν = δ₀` on `ℝ`), with `𝒢₀ = ⊥`, `T = 1` and the grid `N = 40`: the costs `Q = 1`, `Q̄ = 4/5`,
`Q_T = 9/10`, `Q̄_T = 7/10`, with `κ = 1/2`, `ā = 3/10`, `R = 1`, meet the sign conditions, the
step has `1 + κτ > 0` and `κτ = 1/80 < 1`, the jump floor `h₀ = 3/10` is nonzero, and with
`σ₀ = 2/5` the inventory
benchmark has an exact discrete solution (started at `X₀ = 1/2`). -/
theorem sec8_inventory_jump_nonzero_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (_ : NeZero (40 : ℕ))
      (hτ : 0 < (1 : ℝ) / ((40 : ℕ) : ℝ))
      (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ 40) 1 1),
      (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 4 / 5 ∧ (0 : ℝ) < 9 / 10 ∧ (0 : ℝ) ≤ 7 / 10
      ∧ (0 : ℝ) < 1 + 1 / 2 * ((1 : ℝ) / ((40 : ℕ) : ℝ))
      ∧ (1 / 2 * ((1 : ℝ) / ((40 : ℕ) : ℝ)) < 1
        ∨ (1 / 2 * ((1 : ℝ) / ((40 : ℕ) : ℝ)) ≤ 1 ∧ (0 : ℝ) < 1))
      ∧ Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10 : ℝ)) ≠ 0
      ∧ Θ.IsScheme
      ∧ Θ.Follows (inventoryCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) (3 / 10) 1 1 (4 / 5) (9 / 10)
          (7 / 10) (EuclideanSpace.single (0, 0) (2 / 5))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  haveI hN : NeZero (40 : ℕ) := ⟨by norm_num⟩
  have hτ : 0 < (1 : ℝ) / ((40 : ℕ) : ℝ) := by norm_num
  have hne : Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10 : ℝ))
      ≠ 0 := by
    intro h
    have h' := congrArg norm h
    rw [Lp.norm_const' _ _ _ two_ne_zero ENNReal.ofNat_ne_top, norm_zero] at h'
    norm_num at h'
  obtain ⟨Θ, hs, hf, -, -⟩ := sec8_inventory_wellposed ⊥ _ P D bot_le hind₀ 1 40 hτ
    (1 / 2) (3 / 10) 1 1 (4 / 5) (9 / 10) (7 / 10) (EuclideanSpace.single (0, 0) (2 / 5))
    (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))
    (fun _ _ => 1 / 2) one_pos zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (fun _ => memLp_const _) (fun _ => stronglyMeasurable_const)
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, hN, hτ, Θ, one_pos, zero_le_one,
    by norm_num, by norm_num, by norm_num, by positivity, Or.inl (by norm_num), hne, hs, hf⟩

end APosteriori.Acceptance
