/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppARankCases
import MVFBSDEJ.WellPosedness.System.FullRank
import APosteriori.Acceptance.AppDCertificates

/-!
# Appendix A.1 of the a-posteriori paper: the rank cases, proofs

## Main statements

* `APosteriori.Acceptance.app_rank_cases` — Case A or Case B holds in every rank regime.
* `APosteriori.Acceptance.app_rank_cases_hypotheses` — the matrices of the vector rank cases
  of Remark D.1 at `α = β₁ = β₂ = 1` in the three rank regimes of §7.1.2, and the square case
  `G = 1` at the constants `α = 0.7`, `β₁ = 0`, `β₂ = 0.8` of the inventory benchmark of
  Appendix D.
-/

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

/-- Appendix A.1, the rank cases. -/
theorem app_rank_cases : APosteriori.PaperSpec.app_rank_cases := by
  intro m n _ _ G hG α β₁ β₂ _ hβ₁ _ h1 h2 hlt hgt
  have hadj : m ≤ n → Function.Injective (ContinuousLinearMap.adjoint (GX G)) := fun h => by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    have hc := gCoerciveBackward_of_rank hG h y
    rw [hy, norm_zero] at hc
    have hy0 : ‖y‖ ^ 2 ≤ 0 := by simpa using hc
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hy0 (sq_nonneg _)))
  have hfwd : n ≤ m → Function.Injective (GX G) := fun h => by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have hc := gCoerciveForward_of_rank hG h x
    rw [hx, norm_zero] at hc
    have hx0 : ‖x‖ ^ 2 ≤ 0 := by simpa using hc
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hx0 (sq_nonneg _)))
  refine ⟨fun h => hadj h.le, fun h => hfwd h.le, ?_⟩
  rcases lt_trichotomy m n with h | h | h
  · exact Or.inl ⟨h.le, hlt h, hadj h.le⟩
  · rcases hβ₁.lt_or_eq with hb | hb
    · exact Or.inl ⟨h.le, hb, hadj h.le⟩
    · exact Or.inr ⟨h.ge, by linarith, by linarith, hfwd h.ge⟩
  · exact Or.inr ⟨h.le, (hgt h).1, (hgt h).2, hfwd h.le⟩

/-- **The hypotheses hold in each rank regime.** The rank-case matrices `G = (1 1/2)`
(`m = 1 < n = 2`), `G = ((1, 0.3), (0.2, 1))` (`m = n = 2`) and `G = (1, 1/2)ᵀ` (`m = 2 > n = 1`)
of the vector rank cases of Remark D.1 have full rank, and `α = β₁ = β₂ = 1` meet the sign and
rank conditions of Assumption 2.5 in each regime; at `G = 1` (`m = n = 1`) so do the constants
`α = 0.7`, `β₁ = 0`, `β₂ = 0.8` of the inventory benchmark, for which Case B is the case that
holds. -/
theorem app_rank_cases_hypotheses :
    let signs : ℕ → ℕ → ℝ → ℝ → ℝ → Prop := fun m n α β₁ β₂ =>
      0 ≤ α ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ 0 < α + β₁ ∧ 0 < β₁ + β₂ ∧ (m < n → 0 < β₁) ∧
        (n < m → 0 < α ∧ 0 < β₂)
    ((0 : ℕ) < 1 ∧ (0 : ℕ) < 2 ∧ (!![(1 : ℝ), 1 / 2]).rank = min 1 2 ∧ signs 1 2 1 1 1)
    ∧ ((0 : ℕ) < 2 ∧ (!![(1 : ℝ), 3 / 10; 1 / 5, 1]).rank = min 2 2 ∧ signs 2 2 1 1 1)
    ∧ ((0 : ℕ) < 2 ∧ (0 : ℕ) < 1 ∧ (!![(1 : ℝ); 1 / 2]).rank = min 2 1 ∧ signs 2 1 1 1 1)
    ∧ ((0 : ℕ) < 1 ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
        ∧ signs 1 1 (7 / 10) 0 (4 / 5)) := by
  intro signs
  obtain ⟨hw, hs, ht, -⟩ := tab_certcard_rank_geometry
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by
    rw [Matrix.rank_one]
    simp
  refine ⟨⟨by norm_num, by norm_num, hw.trans (by norm_num), ?_⟩,
    ⟨by norm_num, hs.trans (by norm_num), ?_⟩,
    ⟨by norm_num, by norm_num, ht.trans (by norm_num), ?_⟩,
    ⟨by norm_num, h1.trans (by norm_num), ?_⟩⟩ <;> norm_num [signs]

end APosteriori.Acceptance
