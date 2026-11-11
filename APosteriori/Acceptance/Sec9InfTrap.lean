/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec9InfTrap
import APosteriori.InfMarkFeatures
import APosteriori.Acceptance.Sec8InfMark

/-!
# §7.1.2 of the a-posteriori paper: the full-measure norm of an off-profile perturbation, proofs

With `ν(de) = Λ e⁻² de` on `(0, 1]` the weight `e²` cancels, so
`Σ(η)₂₂ = Λ ∫_0^η 2 cos²(2πe) de = Λ ∫_0^η (1 + cos(4πe)) de = Λ (η + sin(4πη)/(4π))`. At
`η = 0.05` the factor is `Λ / (Λ − Σ(η)₂₂) = 1 / (0.95 − sin(π/5)/(4π))`, and
`x − x³/6 < sin x < x` at `x = π/5` places it in `(1.105, 1.115)`.

## Main statements

* `APosteriori.Acceptance.setIntegral_Ioc_weightedFeature_two_sq` —
  `Σ(η)₂₂ = Λ (η + sin(4πη)/(4π))`.
* `APosteriori.Acceptance.sec9_inftrap_factor` — the clause of §7.1.2.
* `APosteriori.Acceptance.sec9_inftrap_factor_hypotheses` — its hypotheses hold, with a nonzero
  perturbation.
-/

open MeasureTheory Set

namespace APosteriori.Acceptance
open APosteriori APosteriori.Acceptance

universe u

/-- **`Σ(η)₂₂ = Λ (η + sin(4πη)/(4π))`** for `Λ ≥ 0` and `0 ≤ η ≤ 1`. -/
theorem setIntegral_Ioc_weightedFeature_two_sq {Λ η : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) :
    ∫ e in Ioc 0 η, weightedFeature 2 e * weightedFeature 2 e ∂nuInf Λ
      = Λ * (η + Real.sin (4 * Real.pi * η) / (4 * Real.pi)) := by
  rw [setIntegral_weightedFeature_mul hΛ measurableSet_Ioc, Ioc_inter_Ioc, max_self,
    min_eq_left hη1, ← intervalIntegral.integral_of_le hη]
  have hφ : ∀ e : ℝ, cosBasis 2 e * cosBasis 2 e = 1 + Real.cos (4 * Real.pi * e) := fun e => by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hc : Real.cos (4 * Real.pi * e) = 2 * Real.cos (2 * Real.pi * e) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      ring_nf
    simp only [cosBasis, OfNat.ofNat_ne_zero, if_false, Nat.cast_ofNat]
    rw [hc]
    linear_combination Real.cos (2 * Real.pi * e) ^ 2 * h2
  simp only [hφ]
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hc : Continuous fun x : ℝ => Real.cos (4 * Real.pi * x) := by fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_mul_left (f := Real.cos) hpi,
    integral_cos]
  simp only [mul_zero, Real.sin_zero, sub_zero, smul_eq_mul, mul_one]
  field_simp

/-- `|1 / (0.95 − sin(π/5)/(4π)) − 1.11| < 0.005`. -/
theorem abs_inftrap_factor_sub_lt :
    |1 / (0.95 - Real.sin (Real.pi / 5) / (4 * Real.pi)) - 1.11| < (0.005 : ℝ) := by
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hx0 : 0 < Real.pi / 5 := by positivity
  have hs1 := Real.sin_lt hx0
  have hs2 := Real.sin_gt_sub_cube hx0
  have h4π : 0 < 4 * Real.pi := by positivity
  set s := Real.sin (Real.pi / 5) with hs
  have hq1 : s / (4 * Real.pi) < 0.05 := by
    rw [div_lt_iff₀ h4π]
    linarith
  have hq2 : 0.046 < s / (4 * Real.pi) := by
    rw [lt_div_iff₀ h4π]
    nlinarith [mul_pos (mul_pos Real.pi_pos Real.pi_pos) Real.pi_pos]
  have hy0 : 0 < 0.95 - s / (4 * Real.pi) := by linarith
  rw [abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hy0]
    nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ hy0]
    nlinarith

/-- §7.1.2, the factor between the full and the truncated norm at `η = 0.05`. -/
theorem sec9_inftrap_factor : APosteriori.PaperSpec.sec9_inftrap_factor.{u} := by
  intro Ω _ P Λ hΛ N τ a Dfull Dtrunc hfull htrunc
  have hσ : markGram (nuInf Λ) (Ioc 0 0.05) 4 2 2
      = Λ * (0.05 + Real.sin (4 * Real.pi * 0.05) / (4 * Real.pi)) :=
    setIntegral_Ioc_weightedFeature_two_sq hΛ.le (by norm_num) (by norm_num)
  obtain ⟨hf, ht, hpos, -, -, -⟩ := sec8_infmark_offprofile P Λ 0.05 hΛ (by norm_num)
    (by norm_num) 2 N τ a (markGram (nuInf Λ) (Ioc 0 0.05) 4 2 2) _ Dfull Dtrunc
    (by simp only [markGram, Matrix.of_apply, sq]; rfl) rfl hfull htrunc
  have harg : 4 * Real.pi * 0.05 = Real.pi / 5 := by ring
  refine ⟨hσ, ?_, ?_, abs_inftrap_factor_sub_lt⟩
  · rw [hf, ht]
    field_simp
  · rw [hσ, harg]
    have hy : 0 < 0.95 - Real.sin (Real.pi / 5) / (4 * Real.pi) := by
      have h4π : 0 < 4 * Real.pi := by positivity
      have hs1 := Real.sin_le (by positivity : 0 ≤ Real.pi / 5)
      have hq : Real.sin (Real.pi / 5) / (4 * Real.pi) ≤ 0.05 := by
        rw [div_le_iff₀ h4π]
        linarith
      linarith
    rw [show Λ - Λ * (0.05 + Real.sin (Real.pi / 5) / (4 * Real.pi))
        = Λ * (0.95 - Real.sin (Real.pi / 5) / (4 * Real.pi)) by ring]
    field_simp

/-- **The hypotheses of the factor hold, with a nonzero perturbation**: `Λ = 1 > 0`,
and one step of length `1` with the coefficient `a = 1` on a one-point probability space has
`∑ᵢ τ E aᵢ² = 1 > 0`. -/
theorem sec9_inftrap_factor_hypotheses :
    (0 : ℝ) < 1 ∧ 0 < ∑ _i : Fin 1, (1 : ℝ) * ∫ _ω, (1 : ℝ) ^ 2 ∂(Measure.dirac ()) := by
  refine ⟨by norm_num, ?_⟩
  simp

end APosteriori.Acceptance
