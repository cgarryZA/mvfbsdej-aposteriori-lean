/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppARiccati
import APosteriori.BenchmarkDiscreteFeedback
import APosteriori.HVecEnlTheorems

/-!
# The Riccati recursions of Appendix A.3: proofs

## Main statements

* `APosteriori.Acceptance.app_wp_scalar_riccati` — the scalar recursion in a singular
  direction: nonnegative, with denominators at least one, and bounded by `(1 + β₂(T − tᵢ))σ`.
* `APosteriori.Acceptance.app_wp_matrix_riccati` — the matrix recursion: the inverted block is
  positive definite with eigenvalues at least one, and `‖Pᵢ‖ ≤ (1 + β₂T)‖G‖`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System
  LevyStochCalc.Driver

/-- Appendix A.3, the scalar Riccati recursion in a singular direction. -/
theorem app_wp_scalar_riccati : APosteriori.PaperSpec.app_wp_scalar_riccati := by
  intro β₁ β₂ σ T hβ₁ hβ₂ hσ hT N _ r hN hrec
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hτ : 0 < T / N := div_pos hT hNpos
  have hnn : ∀ k, 0 ≤ r k := fun k => by
    induction k using Fin.reverseInduction with
    | last => rw [hN]; exact hσ.le
    | cast i ih => rw [hrec i]; positivity
  have hden : ∀ i : Fin N, 1 ≤ 1 + β₁ * (T / N) * σ * r i.succ := fun i =>
    le_add_of_nonneg_right (by have := hnn i.succ; positivity)
  have hstep : ∀ i : Fin N, r i.castSucc ≤ r i.succ + β₂ * (T / N) * σ := fun i => by
    rw [hrec i]
    exact div_le_self (by have := hnn i.succ; positivity) (hden i)
  refine ⟨hnn, hden, hstep, fun k => ?_⟩
  induction k using Fin.reverseInduction with
  | last =>
    rw [hN, Fin.val_last, mul_div_cancel₀ T hNpos.ne', sub_self, mul_zero, add_zero, one_mul]
  | cast i ih =>
    rw [Fin.val_succ] at ih
    rw [Fin.val_castSucc]
    push_cast at ih
    have := hstep i
    nlinarith

/-- **The hypotheses of the scalar recursion hold** at `β₁ = β₂ = σ = T = 1` on every grid: the
recursion started at `r_N = 1` exists. -/
theorem app_wp_scalar_riccati_hypotheses (N : ℕ) [NeZero N] :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ ∃ r : Fin (N + 1) → ℝ, r (Fin.last N) = 1 ∧
      ∀ i : Fin N, r i.castSucc
        = (r i.succ + 1 * (1 / N) * 1) / (1 + 1 * (1 / N) * 1 * r i.succ) :=
  ⟨zero_le_one, one_pos,
    Fin.reverseInduction 1 fun _ x => (x + 1 * (1 / N) * 1) / (1 + 1 * (1 / N) * 1 * x),
    Fin.reverseInduction_last, fun i => Fin.reverseInduction_castSucc i⟩

/-- Appendix A.3, the matrix Riccati recursion. -/
theorem app_wp_matrix_riccati : APosteriori.PaperSpec.app_wp_matrix_riccati := by
  intro n m G β₁ β₂ T hβ₁ hβ₂ hT N _
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 Unit (Measure.dirac ())
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hτ : 0 < T / N := div_pos hT hNpos
  have hc : 0 ≤ β₁ * (T / N) := mul_nonneg hβ₁ hτ.le
  let DD := levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N
  refine ⟨riccatiMat G β₁ β₂ (T / N) N, riccatiMat_last _ _ _ _,
    fun i => riccatiMat_castSucc _ _ _ i, fun i => ⟨?_, ?_, fun x hx => ?_⟩, fun k => ?_⟩
  · exact HLinearBase.posSemidef_riccatiMat_mul_transpose DD hβ₁ hβ₂ i.succ
  · exact Matrix.PosDef.one.add_posSemidef
      ((HLinearBase.posSemidef_riccatiMat_mul_transpose DD hβ₁ hβ₂ i.succ).smul hc)
  · exact HLinearBase.one_le_of_mem_spectrum_one_add_smul_riccatiMat DD hβ₁ hβ₂ hc i.succ hx
  · exact HLinearBase.norm_GX_riccatiMat_le DD hβ₁ hβ₂
      (le_of_eq (mul_div_cancel₀ T hNpos.ne')) k

/-- **The hypotheses of the matrix recursion hold** at `β₁ = β₂ = T = 1`. -/
theorem app_wp_matrix_riccati_hypotheses : (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 := by norm_num

end APosteriori.Acceptance
