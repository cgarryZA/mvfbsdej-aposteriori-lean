/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppARankFloor
import Mathlib.Tactic.Linarith

/-!
# Appendix A.1 of the a-posteriori paper: the coercivity floor, proofs

## Main statements

* `APosteriori.Acceptance.app_rank_floor` — the floor `μ⋆` is positive in every rank case.
* `APosteriori.Acceptance.app_rank_floor_hypotheses` — the constants of Remark D.1's rank row
  in the three rank regimes of §7.1.2, and the square-case constants of the inventory benchmark
  of Appendix D, where `β₁ = 0`.
-/

namespace APosteriori.Acceptance
open APosteriori APosteriori.Acceptance

/-- Appendix A.1, the coercivity floor `μ⋆`. -/
theorem app_rank_floor : APosteriori.PaperSpec.app_rank_floor := by
  intro n m α β₁ β₂ hα hβ₁ hβ₂ h1 h2 hlt hgt
  have hsq : 0 < max β₁ (min α β₂) := by
    rcases hβ₁.lt_or_eq with h | h
    · exact lt_max_of_lt_left h
    · have hα' : 0 < α := by linarith
      have hβ₂' : 0 < β₂ := by linarith
      exact lt_max_of_lt_right (lt_min hα' hβ₂')
  refine ⟨?_, fun h => (hgt h).1, fun _ hle => ?_⟩
  · split_ifs with h h'
    · exact hlt h
    · exact lt_min (hgt h').1 (hgt h').2
    · exact hsq
  · have hmin : 0 < min α β₂ := by
      rw [max_eq_right hle] at hsq
      exact hsq
    exact lt_of_lt_of_le hmin (min_le_left _ _)

/-- The hypotheses of the floor hold at `α = β₁ = β₂ = 1` (Remark D.1, the rank row) in the three
rank regimes `(n, m) = (2, 1), (2, 2), (1, 2)` of §7.1.2, and at the square-case constants
`α = 0.7`, `β₁ = 0`, `β₂ = 0.8` of the inventory benchmark (`n = m = 1`, Appendix D), which use
the floor `min{α, β₂}`. -/
theorem app_rank_floor_hypotheses :
    (∀ nm : ℕ × ℕ, nm ∈ [(2, 1), (2, 2), (1, 2)] →
      (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 + 1 ∧ (0 : ℝ) < 1 + 1 ∧
        (nm.2 < nm.1 → (0 : ℝ) < 1) ∧ (nm.1 < nm.2 → (0 : ℝ) < 1 ∧ (0 : ℝ) < 1)) ∧
    ((0 : ℝ) ≤ 7 / 10 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 4 / 5 ∧ (0 : ℝ) < 7 / 10 + 0 ∧
      (0 : ℝ) < 0 + 4 / 5 ∧ (1 < 1 → (0 : ℝ) < 0) ∧ (1 < 1 → (0 : ℝ) < 7 / 10 ∧ (0 : ℝ) < 4 / 5)
      ∧ (0 : ℝ) ≤ min (7 / 10) (4 / 5)) := by
  refine ⟨fun nm _ => ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => by norm_num, fun _ => ⟨by norm_num, by norm_num⟩⟩, ?_⟩
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, fun h => absurd h
    (lt_irrefl 1), fun h => absurd h (lt_irrefl 1), by norm_num⟩

end APosteriori.Acceptance
