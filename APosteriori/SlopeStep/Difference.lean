/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeStep.Step
import LevyStochCalc.Probability.GaussianTilt
import LevyStochCalc.Probability.GaussianVariableStep

/-!
# Differences of successive implicit Gaussian steps

Let `W ↦ U ↦ V` be two implicit steps with step `τ`, `s₀ = m τ / 2`, and `b` a bound of
`(H_{s₀} W)''`. The increments of the fields are propagated by a signed Gaussian kernel of mass
`1 + O(b⁴ τ²)`, and the curvature at the scale `√τ` is controlled by the increments.

## Main statements

* `abs_step_sub_step_le` — `|V - U|` from `|U - W|`.
* `abs_gaussD2_le_of_step` — `|(H_{s₀} U)''| ≤ (26 / m) K` if `|V - U| ≤ K τ`.
* `abs_gaussD2_step_le` — `|(H_{s₀} V)''|` from `|(H_{s₀} U)''|` and `|V - U|`.
-/

namespace APosteriori.Slope

open Set MeasureTheory ProbabilityTheory LevyStochCalc.Probability
open scoped NNReal

variable {T : ℝ} {S : SlopeCoeff T} {h h' τ b K : ℝ}
  {W W' U U' V V' p r e q r₁ e₁ : ℝ → ℝ}

/-- **The increment of the second step from the increment of the first.** -/
theorem abs_step_sub_step_le (hh : h ∈ Icc 0 T) (hh' : h' ∈ Icc 0 T) (hhh : |h - h'| ≤ τ)
    (hτ : 0 < τ) (hW : IsSlopeField W W') (hU : IsSlopeField U U')
    (H₁ : IsStepOf S h' τ W W' U U' q r₁ e₁) (H₂ : IsStepOf S h τ U U' V V' p r e)
    (hb : ∀ y, |gaussD2 (S.baseVar τ) W y| ≤ b) (hs : S.stepC * b * √τ ≤ 1 / 2)
    (hK : ∀ y, |U y - W y| ≤ K * τ) (y : ℝ) :
    |V y - U y| ≤ K * τ * (1 + 6 * (b * S.C / S.m) ^ 4 * τ ^ 2) + S.C * b * τ ^ 2 := by
  have hp := H₂.p_mem y
  have hq := H₁.p_mem y
  have hm := S.m_pos
  have hC := S.C_nonneg
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  have hK0 : 0 ≤ K * τ := (abs_nonneg _).trans (hK 0)
  have hs0 := S.baseVar_ne_zero hτ
  have hv : S.var h τ (p y) ≠ 0 := S.var_ne_zero hh hτ hp
  have hv' : S.var h' τ (q y) ≠ 0 := S.var_ne_zero hh' hτ hq
  have cv := S.coe_var hh hτ hp
  have cv' := S.coe_var hh' hτ hq
  have pV := H₂.V_eq y
  have pU := H₁.V_eq y
  have pp := H₂.p_eq_gaussD1 hh hτ hU y
  have pq := H₁.p_eq_gaussD1 hh' hτ hW y
  have b2 := S.two_mul_baseVar_le hh hτ hp
  have b2' := S.two_mul_baseVar_le hh' hτ hq
  have b1 := S.baseVar_le hh hτ hp
  have b1' := S.baseVar_le hh' hτ hq
  have hsτ := S.coe_var_le hh hτ hp
  have hsm : S.m * τ ≤ (S.var h τ (p y) : ℝ) := by
    rw [cv]; nlinarith [(S.Sg_mem h hh _ hp).1]
  set s := S.var h τ (p y) with hs_def
  set s' := S.var h' τ (q y) with hs'_def
  -- the two mean values in the variance
  obtain ⟨t₁, ht₁, -, m₁⟩ := exists_gaussAvg_sub_eq hW.growth hv hv' y
  obtain ⟨t₂, ht₂, -, m₂⟩ := exists_gaussAvg_sub_eq hW.growth' hv hv' y
  have hρ₁ : |gaussD2 t₁ W y| ≤ b :=
    abs_gaussD2_le_of_le_var hW.growth hs0 hb ((le_min b1 b1').trans ht₁) y
  -- the difference quotient of the variance rate
  obtain ⟨σ, hσ, hσe⟩ : ∃ σ, |σ| ≤ S.C ∧ S.Sg h' (p y) - S.Sg h' (q y) = σ * (p y - q y) := by
    have hL := S.Sg_lip h' hh' _ hp _ hq
    rcases eq_or_ne (p y) (q y) with heq | hne
    · exact ⟨0, by simpa using hC, by simp [heq]⟩
    · have h0 : p y - q y ≠ 0 := sub_ne_zero.2 hne
      refine ⟨(S.Sg h' (p y) - S.Sg h' (q y)) / (p y - q y), ?_, (div_mul_cancel₀ _ h0).symm⟩
      rw [abs_div, div_le_iff₀ (abs_pos.2 h0)]
      exact hL
  have hη : |τ / 2 * σ * gaussD2 t₂ W' y| ≤ 1 / 2 :=
    (abs_half_mul_gaussD2_le hτ hW hb hσ ((le_min b2 b2').trans ht₂) y).trans hs
  have hc : |S.Sg h (p y) - S.Sg h' (p y)| ≤ S.C * τ :=
    (S.Sg_lip_time h hh h' hh' _ hp).trans (mul_le_mul_of_nonneg_left hhh hC)
  set ρ₁ := gaussD2 t₁ W y
  set ρ₂ := gaussD2 t₂ W' y
  set c := S.Sg h (p y) - S.Sg h' (p y) with hc_def
  set η := τ / 2 * σ * ρ₂ with hη_def
  have hη1 : 1 / 2 ≤ 1 - η := by linarith [(abs_le.1 hη).2]
  have hη0 : 0 < 1 - η := by linarith
  have hdg : HasLinearGrowth fun x => U x - W x := hU.growth.sub hW.growth
  set D := gaussD1 s (fun x => U x - W x) y with hD
  have eD : p y - q y = D + 1 / 2 * ((s : ℝ) - s') * ρ₂ := by
    rw [hD, gaussD1_sub hU.growth hW.growth, ← pp, hW.gaussD1_eq hv, ← m₂, ← hW.gaussD1_eq hv',
      ← pq]
    ring
  have eδ : ((s : ℝ) - s') * (1 - η) = τ * c + τ * σ * D := by
    have : (s : ℝ) - s' = τ * c + τ * (σ * (p y - q y)) := by rw [cv, cv', ← hσe, hc_def]; ring
    rw [eD] at this
    linear_combination this
  set κ := 1 / 2 * ρ₁ * (τ * σ) / (1 - η) / s with hκ
  have hspos : (0 : ℝ) < s := (mul_pos hm hτ).trans_le hsm
  have main : V y - U y = ∫ w, (1 + κ * w) * (U (y + w) - W (y + w)) ∂gaussianReal 0 s
      + 1 / 2 * ρ₁ * (τ * c) / (1 - η) := by
    rw [integral_one_add_mul_mul_eq (F := fun x => U x - W x) hdg κ hv y, ← hD,
      gaussAvg_sub hU.growth hW.growth, pV, pU, hκ]
    have h1 : (s : ℝ) - s' = (τ * c + τ * σ * D) / (1 - η) := (eq_div_iff hη0.ne').2 eδ
    rw [h1] at m₁
    have h2 : 1 / 2 * ρ₁ * (τ * σ) / (1 - η) / s * s * D = 1 / 2 * ρ₁ * (τ * σ) / (1 - η) * D := by
      rw [div_mul_cancel₀ _ hspos.ne']
    rw [h2]
    linear_combination m₁
  clear_value κ D η c ρ₁ ρ₂ s s'
  have half : ∀ {x : ℝ}, |1 / 2 * ρ₁ * (τ * x) / (1 - η)| ≤ b * (τ * |x|) := by
    intro x
    rw [abs_div, abs_of_pos hη0, div_le_iff₀ hη0, abs_mul, abs_mul, abs_mul, abs_of_pos hτ,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |ρ₁| * (τ * |x|) ≤ b * (τ * |x|) := by gcongr
    have h2 : 0 ≤ b * (τ * |x|) := by positivity
    linarith [mul_le_mul_of_nonneg_left hη1 h2]
  have hκb : |κ| ≤ b * S.C / S.m := by
    rw [hκ, abs_div, abs_of_pos hspos, div_le_div_iff₀ hspos hm]
    calc _ ≤ b * (τ * |σ|) * S.m := mul_le_mul_of_nonneg_right half hm.le
      _ ≤ b * (τ * S.C) * S.m := by gcongr
      _ = b * S.C * (S.m * τ) := by ring
      _ ≤ b * S.C * s := by gcongr
  have hκ4 : κ ^ 4 ≤ (b * S.C / S.m) ^ 4 := by
    rw [← (show Even 4 by decide).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hκb 4
  have hs2 : (s : ℝ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ s.coe_nonneg hsτ 2
  have t1 := abs_integral_one_add_mul_mul_le (F := fun x => U x - W x) hK κ s y
  have t2 : K * τ * (1 + 6 * κ ^ 4 * (s : ℝ) ^ 2) ≤
      K * τ * (1 + 6 * (b * S.C / S.m) ^ 4 * τ ^ 2) := by gcongr
  have t3 : b * (τ * |c|) ≤ S.C * b * τ ^ 2 := by
    calc b * (τ * |c|) ≤ b * (τ * (S.C * τ)) := by gcongr
      _ = _ := by ring
  rw [main]
  exact (abs_add_le _ _).trans (add_le_add (t1.trans t2) (half.trans t3))

/-- **The curvature of a field from the increment of its step.** -/
theorem abs_gaussD2_le_of_step (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hU : IsSlopeField U U')
    (H : IsStepOf S h τ U U' V V' p r e) (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b)
    (hs : 17 * (S.stepC * b * √τ) ≤ 1 / 2) (hK : ∀ y, |V y - U y| ≤ K * τ) (y : ℝ) :
    |gaussD2 (S.baseVar τ) U y| ≤ 26 / S.m * K := by
  have hm := S.m_pos
  have hs0 := S.baseVar_ne_zero hτ
  have hlub := isLUB_abs_gaussD2_of_lipschitz hU.lipschitz hs0
  set β := ⨆ x, |gaussD2 (S.baseVar τ) U x|
  have hβ : ∀ x, |gaussD2 (S.baseVar τ) U x| ≤ β := fun x => hlub.1 ⟨x, rfl⟩
  have hβb : β ≤ b := hlub.2 (by rintro _ ⟨x, rfl⟩; exact hb x)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0)
  have hr := H.abs_r_le hh hτ hU hβ
  have key := gaussD2_sup_le_of_step (s := fun x => S.var h τ (p x)) (k := K * τ)
    (Λ := 2 * S.C * τ * β) hU.growth hs0
    (fun x => S.two_mul_baseVar_le hh hτ (H.p_mem x)) (fun x y => H.abs_var_sub_le hh hτ hr x y)
    (fun x => by rw [← H.V_eq]; exact hK x) hlub
  have e1 : K * τ / (S.baseVar τ : ℝ) = 2 / S.m * K := by
    rw [S.coe_baseVar hτ]; field_simp
  have e2 : 2 * S.C * τ * β * β / √(S.baseVar τ : ℝ) = 4 * β * (S.stepC * β * √τ) := by
    rw [← S.half_mul_div_sqrt_baseVar hτ]; ring
  rw [e1, e2] at key
  have h1 : S.stepC * β * √τ ≤ S.stepC * b * √τ := by
    have := S.stepC_nonneg
    gcongr
  have h2 : β * (S.stepC * β * √τ) ≤ β * (1 / 34) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ0
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    exact nonneg_of_mul_nonneg_left this hτ
  have h3 : 0 ≤ 2 / S.m * K := by positivity
  have h4 : 26 / S.m * K = 13 * (2 / S.m * K) := by ring
  rw [h4]
  linarith [hβ y]

/-- **The curvature of a step** from the curvature of the field and the increment. -/
theorem abs_gaussD2_step_le (hτ : 0 < τ) (hU : IsSlopeField U U') (hV : IsSlopeField V V')
    (hb : ∀ y, |gaussD2 (S.baseVar τ) U y| ≤ b) (hK : ∀ y, |V y - U y| ≤ K * τ) (y : ℝ) :
    |gaussD2 (S.baseVar τ) V y| ≤ b + 3 / S.m * K := by
  have hm := S.m_pos
  have h1 := abs_gaussD2_le (S.baseVar_ne_zero hτ) hK y
  rw [gaussD2_sub hV.growth hU.growth, S.coe_baseVar hτ] at h1
  have h2 : 3 / 2 * (K * τ / (S.m * τ / 2)) = 3 / S.m * K := by field_simp
  rw [h2] at h1
  have h3 := abs_sub_abs_le_abs_sub (gaussD2 (S.baseVar τ) V y) (gaussD2 (S.baseVar τ) U y)
  linarith [hb y]

/-- The increment of the step of a field with an `ℓ`-Lipschitz derivative. -/
theorem abs_step_sub_le_of_lipschitz (hh : h ∈ Icc 0 T) (hτ : 0 < τ) (hU : IsSlopeField U U')
    (H : IsStepOf S h τ U U' V V' p r e) {ℓ : ℝ≥0} (hℓ : LipschitzWith ℓ U') (y : ℝ) :
    |V y - U y| ≤ ℓ * τ := by
  rw [H.V_eq]
  refine (abs_gaussAvg_sub_le_of_lipschitz_deriv hU.lipschitz hU.deriv hℓ _ y).trans ?_
  have h1 := S.coe_var_le hh hτ (H.p_mem y)
  have h2 : (0 : ℝ) ≤ S.var h τ (p y) := NNReal.coe_nonneg _
  nlinarith [ℓ.coe_nonneg, mul_le_mul_of_nonneg_right h1 ℓ.coe_nonneg,
    mul_nonneg h2 ℓ.coe_nonneg]

end APosteriori.Slope
