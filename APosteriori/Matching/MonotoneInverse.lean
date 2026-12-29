/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The inverse of a strongly monotone Lipschitz map

A Lipschitz map `Φ` of a Hilbert space with `‖x - x'‖² ≤ ⟪Φ x - Φ x', x - x'⟫` is a bijection with
`1`-Lipschitz inverse.
-/

open scoped NNReal

namespace APosteriori

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **A strongly monotone Lipschitz map of a Hilbert space has a `1`-Lipschitz inverse.** -/
theorem exists_lipschitz_inverse {Φ : H → H} {K : ℝ≥0} (hK : LipschitzWith K Φ)
    (hm : ∀ x x', ‖x - x'‖ ^ 2 ≤ inner ℝ (Φ x - Φ x') (x - x')) :
    ∃ χ : H → H, LipschitzWith 1 χ ∧ (∀ y, Φ (χ y) = y) ∧ ∀ x, χ (Φ x) = x := by
  have hexp : ∀ x x', ‖x - x'‖ ≤ ‖Φ x - Φ x'‖ := fun x x' => by
    rcases eq_or_lt_of_le (norm_nonneg (x - x')) with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · have h1 := (hm x x').trans (real_inner_le_norm _ _)
      rw [pow_two] at h1
      exact le_of_mul_le_mul_right h1 h0
  have hsurj : ∀ y, ∃ x, Φ x = y := by
    intro y
    set ρ : ℝ := 1 / ((K : ℝ) ^ 2 + 1) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, div_le_one (by positivity)]
      nlinarith [sq_nonneg (K : ℝ)]
    have hρK : ρ * ((K : ℝ) ^ 2 + 1) = 1 := by rw [hρ]; field_simp
    have hq : √(1 - ρ) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith
    have hc : ContractingWith (Real.toNNReal √(1 - ρ)) fun x => x - ρ • (Φ x - y) := by
      refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]; exact hq,
        LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      have e : x - ρ • (Φ x - y) - (x' - ρ • (Φ x' - y)) = (x - x') - ρ • (Φ x - Φ x') := by
        simp only [smul_sub]; abel
      rw [e]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have h1 := hK.dist_le_mul x x'
      rw [dist_eq_norm, dist_eq_norm] at h1
      have h2 : ‖Φ x - Φ x'‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖x - x'‖ ^ 2 := by
        rw [← mul_pow]; gcongr
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ0.le, mul_pow,
        real_inner_comm]
      have h3 := mul_le_mul_of_nonneg_left (hm x x') hρ0.le
      have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)
      have h5 : ρ ^ 2 * ((K : ℝ) ^ 2 * ‖x - x'‖ ^ 2) ≤ ρ * ‖x - x'‖ ^ 2 := by
        have : ρ ^ 2 * ((K : ℝ) ^ 2 * ‖x - x'‖ ^ 2)
            = ρ * (1 - ρ) * ‖x - x'‖ ^ 2 := by
          linear_combination ρ * ‖x - x'‖ ^ 2 * hρK
        rw [this]
        nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖x - x'‖)]
      linarith
    refine ⟨hc.fixedPoint, ?_⟩
    have := hc.fixedPoint_isFixedPt
    rw [Function.IsFixedPt, sub_eq_self, smul_eq_zero] at this
    exact sub_eq_zero.1 (this.resolve_left hρ0.ne')
  choose χ hχ using hsurj
  refine ⟨χ, LipschitzWith.of_dist_le_mul fun y y' => ?_, hχ, fun x => ?_⟩
  · have := hexp (χ y) (χ y')
    rwa [hχ, hχ, ← dist_eq_norm, ← dist_eq_norm, ← one_mul (dist y y')] at this
  · have := hexp (χ (Φ x)) x
    rw [hχ, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end APosteriori
