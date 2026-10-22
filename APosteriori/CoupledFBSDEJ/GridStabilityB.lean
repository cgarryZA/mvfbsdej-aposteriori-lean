/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridReliability

/-!
# The closure and the constants of stability on the `(α, β₂)`-branch

On the second branch of the monotonicity condition (Case B of Appendix A.1) the terminal
coercivity `α > 0` and the interior forward coercivity `β₂ > 0` control the forward error by the
weighted energy, and the closure of Proposition 3.5 bounds that energy by a multiple of the data
once the closure quantity `κ_B` is at most `1/2`. The real arithmetic of this closure and its
explicit constants, with `a = α⁻¹` and `b = β₂⁻¹`.

## Main definitions

* `stabBaY`, `stabBbY`, `stabBaV`, `stabBbV`, `stabBaW`, `stabBbW`, `stabBaX`, `stabBbX`,
  `stabBaM`, `stabBbM`, `stabκB`, `stabCdB` — the coefficients of the closure.
* `stabConstB` — the stability constant of Proposition 3.5 on the `(α, β₂)`-branch.

## Main statements

* `stability_closureB_energy` — the energy closure of the branch, as real arithmetic.
* `stabConstB_nonneg` — the stability constant of the branch is nonnegative, as are the
  coefficients of the closure.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {N d : ℕ}

section ClosureB

/-- The energy closure on the `(α, β₂)`-branch, as real arithmetic: from the weighted energy bound
`E ≤ c₁ X + c₂ W + c₃ Y + c₄ d`, the bounds `X ≤ a_X E + b_X d`, `W ≤ a_W E + b_W d`,
`Y ≤ a_Y E + b_Y d`, and the smallness `c₁ a_X + c₂ a_W + c₃ a_Y ≤ 1/2`, the energy is bounded
by a multiple of the data `d`. -/
theorem stability_closureB_energy {E X Y W d aX bX aY bY aW bW c₁ c₂ c₃ c₄ : ℝ}
    (hE0 : 0 ≤ E) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hEG : E ≤ c₁ * X + c₂ * W + c₃ * Y + c₄ * d)
    (hX : X ≤ aX * E + bX * d) (hW : W ≤ aW * E + bW * d) (hY : Y ≤ aY * E + bY * d)
    (hκ : c₁ * aX + c₂ * aW + c₃ * aY ≤ 1 / 2) :
    E ≤ 2 * (c₁ * bX + c₂ * bW + c₃ * bY + c₄) * d := by
  have h1 := mul_le_mul_of_nonneg_left hX hc₁
  have h2 := mul_le_mul_of_nonneg_left hW hc₂
  have h3 := mul_le_mul_of_nonneg_left hY hc₃
  have h4 := mul_le_mul_of_nonneg_right hκ hE0
  linarith

end ClosureB

/-! ### The stability constants on the `(α, β₂)`-branch -/

/-- The coefficient `a_Y = K_B (2 L a + 2 C_θ θ b)` of the closure on the `(α, β₂)`-branch, with
`a = α⁻¹` and `b = β₂⁻¹`. -/
noncomputable def stabBaY (L θ KB a b : ℝ) : ℝ := KB * (2 * L * a + 2 * Cθ L θ * θ * b)

/-- The coefficient `b_Y = K_B (2 + 2 C_θ)` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBbY (L θ KB : ℝ) : ℝ := KB * (2 + 2 * Cθ L θ)

/-- The coefficient `a_V = 2 (2 L a + θ b) + 2 C_θ T a_Y` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBaV (T L θ KB a b : ℝ) : ℝ :=
  2 * (2 * L * a + θ * b) + 2 * Cθ L θ * T * stabBaY L θ KB a b

/-- The coefficient `b_V = 2 C_θ T b_Y + 6` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBbV (T L θ KB : ℝ) : ℝ := 2 * Cθ L θ * T * stabBbY L θ KB + 6

/-- The coefficient `a_W = T a_Y + a_V` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBaW (T L θ KB a b : ℝ) : ℝ := T * stabBaY L θ KB a b + stabBaV T L θ KB a b

/-- The coefficient `b_W = T b_Y + b_V` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBbW (T L θ KB : ℝ) : ℝ := T * stabBbY L θ KB + stabBbV T L θ KB

/-- The coefficient `a_X = A₃ a_W` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBaX (τ T L θ KF KB a b : ℝ) : ℝ := stabA₃ τ L KF * stabBaW T L θ KB a b

/-- The coefficient `b_X = A₃ b_W + B₃` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBbX (τ T L θ KF KB : ℝ) : ℝ :=
  stabA₃ τ L KF * stabBbW T L θ KB + stabB₃ τ L KF

/-- The coefficient `a_M = 2 L a + θ b + C_θ T a_Y` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBaM (T L θ KB a b : ℝ) : ℝ :=
  2 * L * a + θ * b + Cθ L θ * T * stabBaY L θ KB a b

/-- The coefficient `b_M = C_θ T b_Y + 3` of the closure on the `(α, β₂)`-branch. -/
noncomputable def stabBbM (T L θ KB : ℝ) : ℝ := Cθ L θ * T * stabBbY L θ KB + 3

/-- The smallness quantity `κ_B = c₁ a_X + c₂ a_W + ε a_Y` of the closure on the
`(α, β₂)`-branch. -/
noncomputable def stabκB (τ T L θ ε KF KB a b : ℝ) : ℝ :=
  stabc₁ τ T L ε * stabBaX τ T L θ KF KB a b + stabc₂ τ L ε * stabBaW T L θ KB a b
    + ε * stabBaY L θ KB a b

/-- The data coefficient `Cd_B = c₁ b_X + c₂ b_W + ε b_Y + c₄` of the closure on the
`(α, β₂)`-branch. -/
noncomputable def stabCdB (τ T L θ ε KF KB : ℝ) : ℝ :=
  stabc₁ τ T L ε * stabBbX τ T L θ KF KB + stabc₂ τ L ε * stabBbW T L θ KB
    + ε * stabBbY L θ KB + stabc₄ τ ε

/-- The stability constant of Proposition 3.5 on the `(α, β₂)`-branch:
`C_stab,B = 2 (a_X + a_Y + a_V + a_M) Cd_B + b_X + b_Y + b_V + b_M`. -/
noncomputable def stabConstB (τ T L θ ε KF KB a b : ℝ) : ℝ :=
  (stabBaX τ T L θ KF KB a b + stabBaY L θ KB a b + stabBaV T L θ KB a b + stabBaM T L θ KB a b)
      * (2 * stabCdB τ T L θ ε KF KB)
    + stabBbX τ T L θ KF KB + stabBbY L θ KB + stabBbV T L θ KB + stabBbM T L θ KB

section ConstNonneg

variable {τ T L θ KF KB a b : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : 0 < θ)
  (hKF : 0 ≤ KF) (hKB : 0 ≤ KB) (ha : 0 ≤ a) (hb : 0 ≤ b)
include hL hθ

theorem Cθ_nonneg : 0 ≤ Cθ L θ := by
  unfold Cθ; have : 0 ≤ (L + 1) / θ := div_nonneg (by linarith) hθ.le; linarith

include hKB ha hb in
theorem stabBaY_nonneg : 0 ≤ stabBaY L θ KB a b := by
  unfold stabBaY
  have := Cθ_nonneg hL hθ
  exact mul_nonneg hKB (add_nonneg (by positivity) (by positivity))

include hKB in
theorem stabBbY_nonneg : 0 ≤ stabBbY L θ KB := by
  unfold stabBbY
  have := Cθ_nonneg hL hθ
  exact mul_nonneg hKB (by positivity)

include hT hKB ha hb in
theorem stabBaV_nonneg : 0 ≤ stabBaV T L θ KB a b := by
  unfold stabBaV
  have := Cθ_nonneg hL hθ
  have := stabBaY_nonneg hL hθ hKB ha hb
  positivity

include hT hKB in
theorem stabBbV_nonneg : 0 ≤ stabBbV T L θ KB := by
  unfold stabBbV
  have := Cθ_nonneg hL hθ
  have := stabBbY_nonneg hL hθ hKB
  positivity

include hT hKB ha hb in
theorem stabBaW_nonneg : 0 ≤ stabBaW T L θ KB a b := by
  unfold stabBaW
  have := stabBaY_nonneg hL hθ hKB ha hb
  have := stabBaV_nonneg hT hL hθ hKB ha hb
  positivity

include hT hKB in
theorem stabBbW_nonneg : 0 ≤ stabBbW T L θ KB := by
  unfold stabBbW
  have := stabBbY_nonneg hL hθ hKB
  have := stabBbV_nonneg hT hL hθ hKB
  positivity

omit hθ in
include hτ hKF in
theorem stabA₃_nonneg : 0 ≤ stabA₃ τ L KF := by
  unfold stabA₃ CF; positivity

omit hθ in
include hτ hKF in
theorem stabB₃_nonneg : 0 ≤ stabB₃ τ L KF := by
  unfold stabB₃ CF; positivity

include hτ hT hKF hKB ha hb in
theorem stabBaX_nonneg : 0 ≤ stabBaX τ T L θ KF KB a b := by
  unfold stabBaX
  exact mul_nonneg (stabA₃_nonneg hτ hL hKF) (stabBaW_nonneg hT hL hθ hKB ha hb)

include hτ hT hKF hKB in
theorem stabBbX_nonneg : 0 ≤ stabBbX τ T L θ KF KB := by
  unfold stabBbX
  exact add_nonneg (mul_nonneg (stabA₃_nonneg hτ hL hKF) (stabBbW_nonneg hT hL hθ hKB))
    (stabB₃_nonneg hτ hL hKF)

include hT hKB ha hb in
theorem stabBaM_nonneg : 0 ≤ stabBaM T L θ KB a b := by
  unfold stabBaM
  have := Cθ_nonneg hL hθ
  have := stabBaY_nonneg hL hθ hKB ha hb
  positivity

include hT hKB in
theorem stabBbM_nonneg : 0 ≤ stabBbM T L θ KB := by
  unfold stabBbM
  have := Cθ_nonneg hL hθ
  have := stabBbY_nonneg hL hθ hKB
  positivity

end ConstNonneg

namespace GridTuple
open APosteriori

/-- The stability constant of the `(α, β₂)`-branch is nonnegative. -/
theorem _root_.APosteriori.CoupledFBSDEJ.stabConstB_nonneg {τ T L θ ε KF KB a b : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : 0 < θ) (hε : 0 < ε) (hKF : 0 ≤ KF)
    (hKB : 0 ≤ KB) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ stabConstB τ T L θ ε KF KB a b := by
  have hc₁ : 0 ≤ stabc₁ τ T L ε := by unfold stabc₁; positivity
  have hc₂ : 0 ≤ stabc₂ τ L ε := by unfold stabc₂; positivity
  have hc₄ : 0 ≤ stabc₄ τ ε := by unfold stabc₄; positivity
  have hCd : 0 ≤ stabCdB τ T L θ ε KF KB := by
    unfold stabCdB
    have := stabBbX_nonneg hτ hT hL hθ hKF hKB
    have := stabBbW_nonneg hT hL hθ hKB
    have := stabBbY_nonneg hL hθ hKB
    positivity
  unfold stabConstB
  have := stabBaX_nonneg hτ hT hL hθ hKF hKB ha hb
  have := stabBaY_nonneg hL hθ hKB ha hb
  have := stabBaV_nonneg hT hL hθ hKB ha hb
  have := stabBaM_nonneg hT hL hθ hKB ha hb
  have := stabBbX_nonneg hτ hT hL hθ hKF hKB
  have := stabBbY_nonneg hL hθ hKB
  have := stabBbV_nonneg hT hL hθ hKB
  have := stabBbM_nonneg hT hL hθ hKB
  positivity

end GridTuple

end APosteriori.CoupledFBSDEJ
