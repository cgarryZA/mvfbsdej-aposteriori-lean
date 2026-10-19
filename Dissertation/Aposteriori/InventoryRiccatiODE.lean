/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Riccati equations of the inventory benchmark

§8.2.4 of the a-posteriori paper. The continuous reference of the inventory benchmark uses the
scalar Riccati equations, backward from `T`,

`P' = 2κ P + P² / R − Q`, `P(T) = Q_T`, `Π' = 2(κ + ā) Π + Π² / R − Q̄`, `Π(T) = Q̄_T`,

both instances of `r' = 2k r + r² / R − q`, `r(T) = q_T`. For `R > 0`, `q > 0` and `q_T ≥ 0` the
quadratic `ρ² + 2kRρ − qR` has the roots `ρ± = −kR ± δ`, `δ = √(k²R² + qR) > 0`, with
`ρ₊ > 0 > ρ₋`, and the equation has the closed-form solution

`r(t) = ρ₊ + (ρ₊ − ρ₋)(q_T − ρ₊) / ((q_T − ρ₋) e^{λ(T − t)} − (q_T − ρ₊))`, `λ = 2δ / R`,

whose denominator is at least `ρ₊ − ρ₋ = 2δ` for `t ≤ T`. It is defined and smooth on the whole
half-line `t ≤ T`.

## Main definitions

* `ricDelta`, `ricRootPos`, `ricRootNeg` — `δ` and the roots `ρ±`.
* `ricDenom`, `ricSol` — the denominator and the closed-form solution.

## Main statements

* `ricSol_terminal` — `r(T) = q_T`.
* `ricDenom_pos` — the denominator is positive for `t ≤ T`.
* `hasDerivAt_ricSol` — `r' = 2k r + r² / R − q` for `t ≤ T`.
* `exists_riccati` — the Riccati equation has a solution on `[0, T]`.
-/

open Real

namespace Dissertation.Aposteriori

variable (k R q qT T : ℝ)

/-- `δ = √(k²R² + qR)`. -/
noncomputable def ricDelta : ℝ := √(k ^ 2 * R ^ 2 + q * R)

/-- The positive root `ρ₊ = −kR + δ` of `ρ² + 2kRρ − qR`. -/
noncomputable def ricRootPos : ℝ := -(k * R) + ricDelta k R q

/-- The negative root `ρ₋ = −kR − δ` of `ρ² + 2kRρ − qR`. -/
noncomputable def ricRootNeg : ℝ := -(k * R) - ricDelta k R q

/-- The denominator `(q_T − ρ₋) e^{(2δ/R)(T − t)} − (q_T − ρ₊)`. -/
noncomputable def ricDenom (t : ℝ) : ℝ :=
  (qT - ricRootNeg k R q) * exp (2 * ricDelta k R q / R * (T - t)) - (qT - ricRootPos k R q)

/-- **The closed-form solution** `r(t) = ρ₊ + (ρ₊ − ρ₋)(q_T − ρ₊) / denominator` of
`r' = 2k r + r² / R − q`, `r(T) = q_T`. -/
noncomputable def ricSol (t : ℝ) : ℝ :=
  ricRootPos k R q
    + (ricRootPos k R q - ricRootNeg k R q) * (qT - ricRootPos k R q) / ricDenom k R q qT T t

variable {k R q qT T}

theorem ricDelta_sq (hR : 0 < R) (hq : 0 < q) : ricDelta k R q ^ 2 = k ^ 2 * R ^ 2 + q * R :=
  sq_sqrt (by positivity)

/-- `δ > |kR|`, so `ρ₊ > 0 > ρ₋`. -/
theorem abs_lt_ricDelta (hR : 0 < R) (hq : 0 < q) : |k * R| < ricDelta k R q := by
  rw [ricDelta, ← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hq hR])

theorem ricRootPos_pos (hR : 0 < R) (hq : 0 < q) : 0 < ricRootPos k R q := by
  have := abs_lt_ricDelta (k := k) hR hq
  rw [ricRootPos]
  linarith [le_abs_self (k * R)]

theorem ricRootNeg_neg (hR : 0 < R) (hq : 0 < q) : ricRootNeg k R q < 0 := by
  have := abs_lt_ricDelta (k := k) hR hq
  rw [ricRootNeg]
  linarith [neg_abs_le (k * R)]

theorem ricDenom_terminal : ricDenom k R q qT T T = ricRootPos k R q - ricRootNeg k R q := by
  simp [ricDenom]

/-- **The denominator is at least `ρ₊ − ρ₋ = 2δ > 0`** for `t ≤ T`, when `q_T ≥ 0`. -/
theorem ricRootPos_sub_le_ricDenom (hR : 0 < R) (hq : 0 < q) (hqT : 0 ≤ qT) {t : ℝ}
    (ht : t ≤ T) : ricRootPos k R q - ricRootNeg k R q ≤ ricDenom k R q qT T t := by
  have hA : 0 < qT - ricRootNeg k R q := by linarith [ricRootNeg_neg (k := k) hR hq]
  have hδ : 0 ≤ ricDelta k R q := sqrt_nonneg _
  have he : 1 ≤ exp (2 * ricDelta k R q / R * (T - t)) :=
    one_le_exp (mul_nonneg (div_nonneg (by linarith) hR.le) (by linarith))
  rw [ricDenom]
  nlinarith

/-- The denominator is positive on `t ≤ T` for `R, q > 0` and `q_T ≥ 0`. -/
theorem ricDenom_pos (hR : 0 < R) (hq : 0 < q) (hqT : 0 ≤ qT) {t : ℝ} (ht : t ≤ T) :
    0 < ricDenom k R q qT T t :=
  lt_of_lt_of_le (by linarith [ricRootPos_pos (k := k) hR hq, ricRootNeg_neg (k := k) hR hq])
    (ricRootPos_sub_le_ricDenom hR hq hqT ht)

/-- **The terminal value**: `r(T) = q_T`. -/
theorem ricSol_terminal (hR : 0 < R) (hq : 0 < q) : ricSol k R q qT T T = qT := by
  have h : ricRootPos k R q - ricRootNeg k R q ≠ 0 := by
    linarith [ricRootPos_pos (k := k) hR hq, ricRootNeg_neg (k := k) hR hq]
  rw [ricSol, ricDenom_terminal, mul_div_cancel_left₀ _ h]
  ring

/-- `2k x + x² / R − q = (x − ρ₊)(x − ρ₋) / R`. -/
theorem ric_factor (hR : 0 < R) (hq : 0 < q) (x : ℝ) :
    2 * k * x + x ^ 2 / R - q = (x - ricRootPos k R q) * (x - ricRootNeg k R q) / R := by
  have h2 := ricDelta_sq (k := k) hR hq
  rw [ricRootPos, ricRootNeg]
  field_simp
  linear_combination h2

/-- The derivative of the denominator: `−(q_T − ρ₋)(2δ/R) e^{(2δ/R)(T − t)}`. -/
theorem hasDerivAt_ricDenom (t : ℝ) :
    HasDerivAt (ricDenom k R q qT T)
      (-((qT - ricRootNeg k R q) * (2 * ricDelta k R q / R)
        * exp (2 * ricDelta k R q / R * (T - t)))) t := by
  have h1 : HasDerivAt (fun t => 2 * ricDelta k R q / R * (T - t))
      (2 * ricDelta k R q / R * (0 - 1)) t :=
    ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul _
  have h2 := (h1.exp.const_mul (qT - ricRootNeg k R q)).sub_const (qT - ricRootPos k R q)
  change HasDerivAt (fun t => (qT - ricRootNeg k R q) * exp (2 * ricDelta k R q / R * (T - t))
    - (qT - ricRootPos k R q)) _ t
  exact h2.congr_deriv (by ring)

/-- **The closed form solves the Riccati equation**: `r' = 2k r + r² / R − q` at every `t ≤ T`,
for `R > 0`, `q > 0`, `q_T ≥ 0`. -/
theorem hasDerivAt_ricSol (hR : 0 < R) (hq : 0 < q) (hqT : 0 ≤ qT) {t : ℝ} (ht : t ≤ T) :
    HasDerivAt (ricSol k R q qT T)
      (2 * k * ricSol k R q qT T t + ricSol k R q qT T t ^ 2 / R - q) t := by
  have hD := ricDenom_pos (k := k) hR hq hqT ht
  have h := (HasDerivAt.div (hasDerivAt_const t ((ricRootPos k R q - ricRootNeg k R q)
    * (qT - ricRootPos k R q))) (hasDerivAt_ricDenom (k := k) (R := R) (q := q) (qT := qT)
      (T := T) t) hD.ne').const_add (ricRootPos k R q)
  have h' : HasDerivAt (ricSol k R q qT T) _ t := h
  refine h'.congr_deriv ?_
  rw [ric_factor hR hq]
  have hRne : R ≠ 0 := hR.ne'
  have hDne : ricDenom k R q qT T t ≠ 0 := hD.ne'
  simp only [ricSol]
  have hDe : ricDenom k R q qT T t = (qT - ricRootNeg k R q)
      * exp (2 * ricDelta k R q / R * (T - t)) - (qT - ricRootPos k R q) := rfl
  rw [hDe] at hDne ⊢
  generalize exp (2 * ricDelta k R q / R * (T - t)) = e at hDne ⊢
  rw [ricRootPos, ricRootNeg] at hDne ⊢
  field_simp
  ring

/-- **The Riccati equation has a solution on `[0, T]`**: for `R > 0`, `q > 0` and `q_T ≥ 0` there
is `r` with `r(T) = q_T` and `r' = 2k r + r² / R − q` on `[0, T]`, the derivative taken within
`[0, T]`. -/
theorem exists_riccati (hR : 0 < R) (hq : 0 < q) (hqT : 0 ≤ qT) :
    ∃ r : ℝ → ℝ, r T = qT ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt r (2 * k * r t + r t ^ 2 / R - q) (Set.Icc 0 T) t :=
  ⟨ricSol k R q qT T, ricSol_terminal hR hq,
    fun _ ht => (hasDerivAt_ricSol hR hq hqT ht.2).hasDerivWithinAt⟩

end Dissertation.Aposteriori
