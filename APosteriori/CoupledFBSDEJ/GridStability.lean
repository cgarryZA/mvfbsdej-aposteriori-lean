/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridEfficiency

/-!
# The arithmetic and the constants of coefficient-perturbation stability

The real-variable steps of coefficient-perturbation stability (Proposition 3.5) on the
`β₁`-branch: Young's inequality, for the inner product and with a split; the telescoping of
differences over the grid; the forward per-step arithmetic, which turns the Pythagorean expansion
and the Lipschitz bounds into the `(1 + C_F τ)`-recursion behind the forward estimate (A.6); and
the closure, which combines the weighted energy bound, its coercivity and the forward and backward
Grönwall bounds, under a smallness condition, into a bound of every component by a multiple of the
data. The constants of the closure and the stability constant `C_stab` are explicit.

## Main definitions

* `CF`, `Cθ` — the forward and backward growth constants.
* `stabA₃`, `stabB₃`, `stabA₄`, `stabB₄`, `stabc₁`, `stabc₂`, `stabc₄`, `stabCd`, `stabκ`,
  `stabcX`, `stabcY` — the coefficients of the closure.
* `stabConst` — the stability constant of Proposition 3.5 (Case A).

## Main statements

* `abs_inner_le_young`, `two_mul_le_div_add` — Young's inequality.
* `sum_succ_sub_castSucc` — telescoping over the grid.
* `forward_arith` — the forward per-step arithmetic.
* `stability_closure` — the real arithmetic of the closure.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {N d : ℕ}

/-! ### Telescoping, monotonicity and the Young estimates -/

section Young

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Young's inequality for the inner product: `|⟨x, y⟩| ≤ ε ‖x‖² + (4ε)⁻¹ ‖y‖²`. -/
theorem abs_inner_le_young (x y : V) {ε : ℝ} (hε : 0 < ε) :
    |inner ℝ x y| ≤ ε * ‖x‖ ^ 2 + (4 * ε)⁻¹ * ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm x y
  have hε0 : ε ≠ 0 := hε.ne'
  have h0 : 0 ≤ ε * (‖x‖ - (2 * ε)⁻¹ * ‖y‖) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  have h1 : ε * (‖x‖ - (2 * ε)⁻¹ * ‖y‖) ^ 2 = ε * ‖x‖ ^ 2 - ‖x‖ * ‖y‖ + (4 * ε)⁻¹ * ‖y‖ ^ 2 := by
    field_simp
    ring
  linarith

end Young

/-- The increments of `G` over the steps sum to `G N − G 0`. -/
theorem sum_succ_sub_castSucc {V : Type*} [AddCommGroup V] (G : Fin (N + 1) → V) :
    ∑ j : Fin N, (G j.succ - G j.castSucc) = G (Fin.last N) - G 0 := by
  rw [← cum_last, cum_telescope]

/-! ### The forward and backward energy estimates of the difference -/

section Arith

/-- The forward per-step arithmetic: from the Pythagorean expansion and the Lipschitz bounds to
the `(1 + C_F τ)`-recursion with `C_F = 2 (2 + τ) (1 + L)`. -/
theorem forward_arith {τ L X r χ γ u m X' : ℝ} (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hX : 0 ≤ X) (hr : 0 ≤ r)
    (hχ : 0 ≤ χ) (hγ : 0 ≤ γ) (hpy : X' ≤ (1 + τ) * X + (τ + τ ^ 2) * u + m)
    (hu : u ≤ 2 * (L * (X + r) + χ)) (hm : m ≤ 2 * (τ * (L * (X + r)) + τ * γ)) :
    X' ≤ (1 + 2 * (2 + τ) * (1 + L) * τ) * X + 2 * (2 + τ) * (1 + L) * τ * (r + χ + γ) := by
  have h1 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ τ + τ ^ 2)
  nlinarith [mul_nonneg hτ hX, mul_nonneg (mul_nonneg hτ hτ) hX, mul_nonneg hτ hr,
    mul_nonneg (mul_nonneg hτ hτ) hr, mul_nonneg hτ hχ, mul_nonneg (mul_nonneg hτ hL) hχ,
    mul_nonneg (mul_nonneg (mul_nonneg hτ hτ) hL) hχ, mul_nonneg hτ hγ,
    mul_nonneg (mul_nonneg hτ hτ) hγ, mul_nonneg (mul_nonneg hτ hL) hγ,
    mul_nonneg (mul_nonneg (mul_nonneg hτ hτ) hL) hγ]

/-- Young with a split: `2 a b ≤ (L'/θ) a² + (θ/L') b²`. -/
theorem two_mul_le_div_add {a b L' θ : ℝ} (hL' : 0 < L') (hθ : 0 < θ) :
    2 * a * b ≤ L' / θ * a ^ 2 + θ / L' * b ^ 2 := by
  have h0 : 0 ≤ L' / θ * (a - θ / L' * b) ^ 2 := mul_nonneg (div_pos hL' hθ).le (sq_nonneg _)
  have h1 : L' / θ * (a - θ / L' * b) ^ 2 = L' / θ * a ^ 2 - 2 * a * b + θ / L' * b ^ 2 := by
    field_simp
    ring
  linarith

end Arith

/-! ### The closure: Proposition 3.5 -/

section Closure

/-- The closure of the stability estimate, as real arithmetic. From
* the weighted energy bound `EG ≤ c₁ X + c₂ W + c₃ Y + c₄ d`,
* the coercivity `β W ≤ EG`,
* the forward and backward Grönwall bounds `X ≤ A₃ W + B₃ d`, `Y ≤ A₄ X + B₄ d`,
and the smallness `c₁ A₃ + c₂ + c₃ A₄ A₃ ≤ β / 2`, every unknown is bounded by a multiple of the
data `d`. -/
theorem stability_closure {EG W X Y d β A₃ B₃ A₄ B₄ c₁ c₂ c₃ c₄ : ℝ}
    (hβ : 0 < β) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃) (hW0 : 0 ≤ W)
    (hEG : EG ≤ c₁ * X + c₂ * W + c₃ * Y + c₄ * d) (hcoer : β * W ≤ EG)
    (hX : X ≤ A₃ * W + B₃ * d) (hY : Y ≤ A₄ * X + B₄ * d)
    (hκ : c₁ * A₃ + c₂ + c₃ * A₄ * A₃ ≤ β / 2) :
    EG ≤ 2 * (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) * d
      ∧ W ≤ 2 * (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) / β * d
      ∧ X ≤ (A₃ * (2 * (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) / β) + B₃) * d
      ∧ Y ≤ (A₄ * (A₃ * (2 * (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) / β) + B₃) + B₄) * d := by
  have hY' : Y ≤ A₄ * (A₃ * W + B₃ * d) + B₄ * d := by
    have := mul_le_mul_of_nonneg_left hX hA₄; linarith
  have hEG' : EG ≤ (c₁ * A₃ + c₂ + c₃ * A₄ * A₃) * W
      + (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) * d := by
    have h1 := mul_le_mul_of_nonneg_left hX hc₁
    have h2 := mul_le_mul_of_nonneg_left hY' hc₃
    nlinarith
  have hEG2 : EG ≤ 2 * (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) * d := by
    have h1 := mul_le_mul_of_nonneg_right hκ hW0
    nlinarith
  have hW : W ≤ 2 * (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) / β * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    nlinarith
  have hX' : X ≤ (A₃ * (2 * (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) / β) + B₃) * d := by
    have := mul_le_mul_of_nonneg_left hW hA₃
    nlinarith
  have hY'' : Y ≤ (A₄ * (A₃ * (2 * (c₁ * B₃ + c₃ * (A₄ * B₃ + B₄) + c₄) / β) + B₃) + B₄) * d := by
    have := mul_le_mul_of_nonneg_left hX' hA₄
    nlinarith
  exact ⟨hEG2, hW, hX', hY''⟩

end Closure

/-! ### The growth constants -/

/-- The forward growth constant `C_F = 2 (2 + τ) (1 + L)`. -/
noncomputable def CF (τ L : ℝ) : ℝ := 2 * (2 + τ) * (1 + L)

/-- The backward growth constant `C_θ = (L + 1)/θ + 1 + θ`. -/
noncomputable def Cθ (L θ : ℝ) : ℝ := (L + 1) / θ + 1 + θ

/-! ### The stability constants -/

/-- The coefficient `A₃ = K_F C_F` of the closure. -/
noncomputable def stabA₃ (τ L KF : ℝ) : ℝ := KF * CF τ L

/-- The coefficient `B₃ = K_F (1 + C_F)` of the closure. -/
noncomputable def stabB₃ (τ L KF : ℝ) : ℝ := KF * (1 + CF τ L)

/-- The coefficient `A₄ = K_B (2L + 2 C_θ θ T)` of the closure. -/
noncomputable def stabA₄ (T L θ KB : ℝ) : ℝ := KB * (2 * L + 2 * Cθ L θ * θ * T)

/-- The coefficient `B₄ = K_B (2 + 2 C_θ)` of the closure. -/
noncomputable def stabB₄ (L θ KB : ℝ) : ℝ := KB * (2 + 2 * Cθ L θ)

/-- The coefficient `c₁ = (ε + 2Lτ) T + ε` of the closure. -/
noncomputable def stabc₁ (τ T L ε : ℝ) : ℝ := (ε + 2 * L * τ) * T + ε

/-- The coefficient `c₂ = ε + 2Lτ` of the closure. -/
noncomputable def stabc₂ (τ L ε : ℝ) : ℝ := ε + 2 * L * τ

/-- The coefficient `c₄ = τ + (4ε)⁻¹` of the closure. -/
noncomputable def stabc₄ (τ ε : ℝ) : ℝ := τ + (4 * ε)⁻¹

/-- The coefficient `Cd = c₁ B₃ + ε (A₄ B₃ + B₄) + c₄` of the closure. -/
noncomputable def stabCd (τ T L θ ε KF KB : ℝ) : ℝ :=
  stabc₁ τ T L ε * stabB₃ τ L KF + ε * (stabA₄ T L θ KB * stabB₃ τ L KF + stabB₄ L θ KB)
    + stabc₄ τ ε

/-- The smallness quantity `κ = c₁ A₃ + c₂ + ε A₄ A₃` of the closure. -/
noncomputable def stabκ (τ T L θ ε KF KB : ℝ) : ℝ :=
  stabc₁ τ T L ε * stabA₃ τ L KF + stabc₂ τ L ε + ε * stabA₄ T L θ KB * stabA₃ τ L KF

/-- The bound `cX = A₃ (2 Cd / β₁) + B₃` on the forward component. -/
noncomputable def stabcX (τ T L θ ε KF KB β₁ : ℝ) : ℝ :=
  stabA₃ τ L KF * (2 * stabCd τ T L θ ε KF KB / β₁) + stabB₃ τ L KF

/-- The bound `cY = A₄ cX + B₄` on the backward component. -/
noncomputable def stabcY (τ T L θ ε KF KB β₁ : ℝ) : ℝ :=
  stabA₄ T L θ KB * stabcX τ T L θ ε KF KB β₁ + stabB₄ L θ KB

/-- The stability constant of Proposition 3.5 (Case A):
`C_stab = (1 + 2L + θT) cX + (1 + C_θ T) cY + 2 Cd / β₁ + 3`. -/
noncomputable def stabConst (τ T L θ ε KF KB β₁ : ℝ) : ℝ :=
  (1 + 2 * L + θ * T) * stabcX τ T L θ ε KF KB β₁
    + (1 + Cθ L θ * T) * stabcY τ T L θ ε KF KB β₁
    + 2 * stabCd τ T L θ ε KF KB / β₁ + 3

end APosteriori.CoupledFBSDEJ
