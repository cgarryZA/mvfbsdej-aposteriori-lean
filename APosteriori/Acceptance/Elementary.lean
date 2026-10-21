/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3Projection
import APosteriori.PaperSpec.AppA
import APosteriori.PaperSpec.Sec8NIG
import APosteriori.PaperSpec.AppDCertificates
import APosteriori.PaperSpec.Sec8InventoryOptimality
import APosteriori.PaperSpec.AppC
import APosteriori.PaperSpec.Sec2StateLaw
import APosteriori.PaperSpec.Sec2
import MVFBSDEJ.Acceptance.Sec2
import MVFBSDEJ.Acceptance.Sec2Remarks
import MVFBSDEJ.Acceptance.Sec2Basics

/-!
# The elementary statements of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.lem_rankdich` — Lemma A.1.
* `APosteriori.Acceptance.app_wp_finite_continuation` — finitely many steps reach `1`.
* `APosteriori.Acceptance.sec8_nig_profile` — the four-type profile has norm one.
* `APosteriori.Acceptance.app_inventory_reported_constants` — the inventory floors.
* `APosteriori.Acceptance.sec8_inventory_hamiltonian` — the Hamiltonian minimiser.
* `APosteriori.Acceptance.sec2_additive_branch`, `sec2_nojump_pairing` — the additive-jump
  branch and the no-jump reduction.
* `APosteriori.Acceptance.lem_law`, `sec2_prp_enlargement` — Lemma 2.6 and §2.1, from the
  well-posedness paper.
* `APosteriori.Acceptance.sec2_single_null_set` — one null set of times for both interior
  conditions.
-/

open MeasureTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori MVFBSDEJ.Acceptance APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec

universe u v w

/-- Lemma A.1 (square-case admissibility). -/
theorem lem_rankdich : APosteriori.PaperSpec.lem_rankdich := by
  intro α β₁ β₂ hα hβ₁ hβ₂ h1 h2
  rcases hβ₁.lt_or_eq with h | h
  · exact ⟨Or.inl h, lt_max_of_lt_left h⟩
  · have hα' : 0 < α := by linarith
    have hβ₂' : 0 < β₂ := by linarith
    exact ⟨Or.inr ⟨h.symm, hα', hβ₂', lt_min hα' hβ₂'⟩, lt_max_of_lt_right (lt_min hα' hβ₂')⟩

/-- The hypotheses of Lemma A.1 hold at the base constants `α = β₁ = β₂ = 1`. -/
theorem lem_rankdich_hypotheses :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 + 1 ∧ (0 : ℝ) < 1 + 1 := by
  norm_num

/-- Appendix A.3: iterating the continuation step from `0` in steps of `c` reaches `1` in
`⌈1/c⌉` steps. -/
theorem app_wp_finite_continuation : APosteriori.PaperSpec.app_wp_finite_continuation := by
  intro c hc WP h0 hstep
  have hstepi : ∀ i : ℕ, i < ⌈1 / c⌉₊ → (i : ℝ) * c < 1 ∧
      0 < min 1 ((i + 1 : ℕ) * c) - min 1 (i * c) ∧
        min 1 ((i + 1 : ℕ) * c) - min 1 (i * c) ≤ c := by
    intro i hi
    have hi' : (i : ℝ) < 1 / c := Nat.lt_ceil.mp hi
    have hic : (i : ℝ) * c < 1 := by rwa [lt_div_iff₀ hc] at hi'
    have hcast : ((i + 1 : ℕ) : ℝ) * c = (i : ℝ) * c + c := by push_cast; ring
    rw [min_eq_right hic.le, hcast]
    refine ⟨hic, sub_pos.mpr (lt_min hic (by linarith)), ?_⟩
    have := min_le_right (1 : ℝ) ((i : ℝ) * c + c)
    linarith
  have hlast : min 1 (⌈1 / c⌉₊ * c) = (1 : ℝ) := by
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 1 ≤ (⌈1 / c⌉₊ : ℝ) * c := by rwa [div_le_iff₀ hc] at h1
    exact min_eq_left h2
  have hWP : ∀ i : ℕ, i ≤ ⌈1 / c⌉₊ → WP (min 1 (i * c)) := by
    intro i
    induction i with
    | zero => intro; simpa using h0
    | succ i ih =>
      intro hi
      obtain ⟨hic, hpos, hle⟩ := hstepi i hi
      have hw := hstep (min 1 (i * c)) ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
        (ih (Nat.le_of_succ_le hi)) _ hpos (le_min hle (by
          have := min_le_left (1 : ℝ) (((i + 1 : ℕ) : ℝ) * c)
          linarith))
      rwa [add_sub_cancel] at hw
  refine ⟨?_, hWP, fun i hi => (hstepi i hi).2, hlast⟩
  have := hWP _ le_rfl
  rwa [hlast] at this

/-- §8.1.6: the printed four-type profile has norm one and a zero fourth coordinate. -/
theorem sec8_nig_profile : APosteriori.PaperSpec.sec8_nig_profile := by
  have hs : (0 : ℝ) ≤ 1.65 := by norm_num
  simp only [APosteriori.PaperSpec.sec8_nig_profile, Fin.sum_univ_four, div_pow, Real.sq_sqrt hs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-- Appendix D.2: the reported inventory floors. -/
theorem app_inventory_reported_constants : APosteriori.PaperSpec.app_inventory_reported_constants :=
    by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [GX_one]
  exact Function.injective_id

/-- §8.2.4: the Hamiltonian minimiser. -/
theorem sec8_inventory_hamiltonian : APosteriori.PaperSpec.sec8_inventory_hamiltonian := by
  intro R y hR u
  have hid : R * u ^ 2 + 2 * y * u - (R * (-y / R) ^ 2 + 2 * y * (-y / R))
      = R * (u + y / R) ^ 2 := by
    field_simp
    ring
  refine ⟨hid, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : R * (u + y / R) ^ 2 ≤ 0 := by linarith
    have hsq : (u + y / R) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hR) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    rw [neg_div]
    linarith
  · subst h
    exact le_rfl

/-- The hypothesis of the Hamiltonian statement holds at the reported `R = 1`. -/
theorem sec8_inventory_hamiltonian_hypotheses : (0 : ℝ) < 1 := one_pos

/-- §2, the additive-jump branch. -/
theorem sec2_additive_branch : APosteriori.PaperSpec.sec2_additive_branch.{u, v, w} :=
  MVFBSDEJ.Acceptance.rem_beta1_dich

/-- §2, at zero intensity the jump term of the pairing vanishes. -/
theorem sec2_nojump_pairing : APosteriori.PaperSpec.sec2_nojump_pairing.{v} := by
  intro E _ n m d G C t θ θ' μ μ'
  rw [pairing27, integral_zero_measure, add_zero]

/-- **The hypothesis of `sec2_nojump_pairing` can be met**: a mark space. -/
theorem sec2_nojump_pairing_hypotheses : Nonempty (MeasurableSpace Unit) :=
  ⟨inferInstance⟩

/-- Lemma 2.6 (law coupling by synchronous realisation). -/
theorem lem_law : APosteriori.PaperSpec.lem_law.{u, v} :=
  ⟨MVFBSDEJ.Acceptance.eq_coupling, MVFBSDEJ.Acceptance.eq_couplingT⟩

/-- §2.1, separability and the predictable representation on the enlarged basis. -/
theorem sec2_prp_enlargement : APosteriori.PaperSpec.sec2_prp_enlargement.{u, v, w} :=
  ⟨MVFBSDEJ.Acceptance.sec2_separable, MVFBSDEJ.Acceptance.sec2_prp⟩

/-- §2, one null set of times for the interior conditions of Assumptions 2.3 and 2.5. -/
theorem sec2_single_null_set : APosteriori.PaperSpec.sec2_single_null_set.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T L α β₁ β₂ G C h23 h25
  obtain ⟨S, hS, hSm, hS0⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (h23.interior.and h25.interior))
  refine ⟨S ∩ Set.Icc 0 T, hSm.inter measurableSet_Icc, ?_, fun t ht htS => ?_⟩
  · rwa [Measure.restrict_apply hSm] at hS0
  · by_contra hn
    exact htS ⟨hS hn, ht⟩

end APosteriori.Acceptance
