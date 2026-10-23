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

* `APosteriori.Acceptance.app_wp_scalar_map` — the monotonicity threshold and the invariant
  intervals of the scalar Riccati map.
* `APosteriori.Acceptance.not_app_wp_scalar_map_strict_printed` — at `β₁β₂τ²σ² = 1` the scalar map
  is constant, so the threshold fails with "increasing" read strictly.
* `APosteriori.Acceptance.app_wp_scalar_fixed` — the fixed point `√(β₂/β₁)` of the scalar map.
* `APosteriori.Acceptance.app_wp_scalar_riccati` — the scalar recursion in a singular
  direction: nonnegative, zero on a zero singular value, and bounded under the mesh condition.
* `APosteriori.Acceptance.app_wp_matrix_riccati` — the matrix recursion: the inverted block is
  positive definite with eigenvalues at least one, and `‖Pᵢ‖ ≤ K_P` under the mesh condition.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System
  LevyStochCalc.Driver

/-- Appendix A.3, the scalar Riccati map. -/
theorem app_wp_scalar_map : APosteriori.PaperSpec.app_wp_scalar_map := by
  intro β₁ β₂ σ τ hβ₁ hβ₂ hσ hτ
  have hden : ∀ x : ℝ, 0 ≤ x → 0 < 1 + β₁ * τ * σ * x := fun x hx => by positivity
  refine ⟨⟨fun h => ?_, fun h x hx y hy hxy => ?_⟩, fun K hK h hK' x hx => ⟨?_, ?_⟩⟩
  · have h01 := h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
    dsimp only at h01
    rw [zero_add, mul_zero, add_zero, div_one, le_div_iff₀ (hden 1 zero_le_one)] at h01
    nlinarith
  · simp only [Set.mem_Ici] at hx hy
    dsimp only
    rw [div_le_div_iff₀ (hden x hx) (hden y hy)]
    have e : (y + β₂ * τ * σ) * (1 + β₁ * τ * σ * x) - (x + β₂ * τ * σ) * (1 + β₁ * τ * σ * y)
        = (y - x) * (1 - β₁ * β₂ * τ ^ 2 * σ ^ 2) := by ring
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h)]
  · have := hx.1
    dsimp only
    positivity
  · have hm : β₁ * β₂ * (τ * σ) ^ 2 ≤ 1 := by
      calc β₁ * β₂ * (τ * σ) ^ 2 = β₁ * β₂ * τ ^ 2 * σ ^ 2 := by ring
        _ ≤ 1 := h
    simpa only [mul_assoc] using
      riccati_map_le hβ₁ (mul_nonneg hτ.le hσ) hm hx.1 hx.2 hK'

/-- **The hypotheses of the scalar map hold** at `β₁ = β₂ = σ = 1` and `τ = 1/10`, with the
monotonicity condition `β₁β₂τ²σ² ≤ 1` and the invariant interval `[0, 1]`, `β₂ ≤ β₁ · 1²`. -/
theorem app_wp_scalar_map_hypotheses :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 10 ∧ 1 * 1 * (1 / 10 : ℝ) ^ 2 * 1 ^ 2 ≤ 1
      ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 * 1 ^ 2 := by
  norm_num

/-- At `β₁ = β₂ = σ = τ = 1` the scalar map is the constant `1` on `[0, ∞)` while
`β₁β₂τ²σ² = 1`, so it is not strictly increasing there. -/
theorem not_app_wp_scalar_map_strict_printed :
    ¬ APosteriori.PaperSpec.app_wp_scalar_map_strict_printed := by
  intro h
  have h1 := (h 1 1 1 1 zero_le_one zero_le_one zero_le_one one_pos).2 (by norm_num)
  have h01 := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_lt_one
  norm_num at h01

/-- Appendix A.3, the fixed point of the scalar Riccati map. -/
theorem app_wp_scalar_fixed : APosteriori.PaperSpec.app_wp_scalar_fixed := by
  intro β₁ β₂ σ τ hβ₁ hβ₂ hσ hτ
  set s := Real.sqrt (β₂ / β₁) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : β₁ * s ^ 2 = β₂ := by
    rw [hs, Real.sq_sqrt (div_nonneg hβ₂ hβ₁.le)]; field_simp
  have hτσ : 0 ≤ τ * σ := mul_nonneg hτ.le hσ
  have hden : ∀ x : ℝ, 0 ≤ x → 0 < 1 + β₁ * τ * σ * x := fun x hx => by positivity
  refine ⟨?_, fun x hx => ?_, fun hσp x hx => ?_⟩
  · rw [div_eq_iff (hden s hs0).ne']
    linear_combination (-(τ * σ)) * hss
  · have hx0 : 0 ≤ x := hs0.trans hx
    rw [div_le_iff₀ (hden x hx0)]
    have hx2 : s ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hs0 hx 2
    nlinarith [mul_le_mul_of_nonneg_left hx2 (mul_nonneg hβ₁.le hτσ)]
  · rw [div_eq_iff (hden x hx).ne']
    have hτσp : 0 < τ * σ := mul_pos hτ hσp
    constructor
    · intro h
      have h2 : β₁ * x ^ 2 = β₁ * s ^ 2 := by
        have : τ * σ * (β₁ * x ^ 2 - β₂) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 this with h0 | h0
        · exact absurd h0 hτσp.ne'
        · linarith
      have hxs : x ^ 2 = s ^ 2 := mul_left_cancel₀ hβ₁.ne' h2
      exact (pow_left_inj₀ hx hs0 two_ne_zero).1 hxs
    · rintro rfl
      linear_combination (-(τ * σ)) * hss

/-- **The hypotheses of the fixed point hold** at `β₁ = β₂ = σ = 1` and `τ = 1/10`. -/
theorem app_wp_scalar_fixed_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 10 := by
  norm_num

/-- Appendix A.3, the scalar Riccati recursion in a singular direction. -/
theorem app_wp_scalar_riccati : APosteriori.PaperSpec.app_wp_scalar_riccati := by
  intro β₁ β₂ σ T hβ₁ hβ₂ hσ hT N _ r hN hrec
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hτ : 0 < T / N := div_pos hT hNpos
  have hnn : ∀ k, 0 ≤ r k := fun k => by
    induction k using Fin.reverseInduction with
    | last => rw [hN]; exact hσ
    | cast i ih => rw [hrec i]; positivity
  refine ⟨hnn, fun i => le_add_of_nonneg_right (by have := hnn i.succ; positivity),
    fun h0 k => ?_, fun hm k => ?_⟩
  · subst h0
    induction k using Fin.reverseInduction with
    | last => exact hN
    | cast i ih => rw [hrec i, ih]; simp
  · split_ifs with hβ
    · set K := max σ (Real.sqrt (β₂ / β₁))
      have hK2 : β₂ / β₁ ≤ K ^ 2 := by
        calc β₂ / β₁ = Real.sqrt (β₂ / β₁) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
      have hK : β₂ ≤ β₁ * K ^ 2 := by
        rw [div_le_iff₀ hβ] at hK2
        linarith
      have hmesh : β₁ * β₂ * (T / N * σ) ^ 2 ≤ 1 := by
        have h2 := pow_le_pow_left₀ (by positivity) hm 2
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hβ₁ hβ₂), one_pow] at h2
        calc β₁ * β₂ * (T / N * σ) ^ 2 = (T / N * σ) ^ 2 * (β₁ * β₂) := by ring
          _ ≤ 1 := h2
      induction k using Fin.reverseInduction with
      | last => rw [hN]; exact le_max_left _ _
      | cast i ih =>
        rw [hrec i]
        simpa only [mul_assoc] using
          riccati_map_le hβ₁ (mul_nonneg hτ.le hσ) hmesh (hnn i.succ) ih hK
    · have hβ0 : β₁ = 0 := le_antisymm (not_lt.mp hβ) hβ₁
      have hb : ∀ k : Fin (N + 1), r k ≤ σ + β₂ * (T / N) * σ * ((N : ℝ) - (k : ℕ)) := by
        intro k
        induction k using Fin.reverseInduction with
        | last => rw [hN, Fin.val_last, sub_self, mul_zero, add_zero]
        | cast i ih =>
          rw [hrec i, hβ0, zero_mul, zero_mul, zero_mul, add_zero, div_one]
          rw [Fin.val_succ] at ih
          rw [Fin.val_castSucc]
          push_cast at ih
          linarith
      have e1 : β₂ * (T / N) * σ * (N : ℝ) = β₂ * σ * T := by
        rw [show β₂ * (T / N) * σ * (N : ℝ) = β₂ * σ * (T / N * N) by ring,
          div_mul_cancel₀ T hNpos.ne']
      have h3 : 0 ≤ β₂ * (T / N) * σ * ((k : ℕ) : ℝ) := by positivity
      have := hb k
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
    fun i => riccatiMat_castSucc _ _ _ i, fun i => ⟨?_, ?_, fun x hx => ?_⟩, fun hm k => ?_⟩
  · exact HLinearBase.posSemidef_riccatiMat_mul_transpose DD hβ₁ hβ₂ i.succ
  · exact Matrix.PosDef.one.add_posSemidef
      ((HLinearBase.posSemidef_riccatiMat_mul_transpose DD hβ₁ hβ₂ i.succ).smul hc)
  · exact HLinearBase.one_le_of_mem_spectrum_one_add_smul_riccatiMat DD hβ₁ hβ₂ hc i.succ hx
  · exact HLinearBase.norm_GX_riccatiMat_le DD hβ₁ hβ₂ hm
      (le_of_eq (mul_div_cancel₀ T hNpos.ne')) k

/-- **The hypotheses of the matrix recursion hold** at `β₁ = β₂ = T = 1`. -/
theorem app_wp_matrix_riccati_hypotheses : (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 := by norm_num

end APosteriori.Acceptance
