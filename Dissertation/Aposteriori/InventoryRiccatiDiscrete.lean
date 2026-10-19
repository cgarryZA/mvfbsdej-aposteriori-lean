/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The discrete Riccati recursions of the inventory benchmark

§8.2.4 of the a-posteriori paper. The exact discrete reference of the inventory benchmark uses the
backward recursions

`P_N = Q_T`, `Pᵢ = ((1 − κτ) P_{i+1} + τ Q) / (1 + κτ + τ P_{i+1} / R)`,
`Π_N = Q̄_T`, `Πᵢ = ((1 − (κ + ā)τ) Π_{i+1} + τ Q̄) / (1 + (κ + ā)τ + τ Π_{i+1} / R)`,

both instances of `invRic k R q qT τ N` with `(k, q, q_T) = (κ, Q, Q_T)` and `(κ + ā, Q̄, Q̄_T)`.
For `R > 0`, `q, q_T ≥ 0`, `τ ≥ 0` and `1 + kτ > 0` the denominators `dᵢ = 1 + kτ + τ rᵢ / R` are
positive, so the recursion is well defined; this holds on every grid for `k ≥ 0` and on the grids
with `τ < 1/|k|` for `k < 0`. For `kτ ≤ 1` the numerator `(1 − kτ) r_{i+1} + τ q` is nonnegative,
every iterate is nonnegative and `dᵢ ≥ 1 + kτ`; for `kτ ≥ 1` the recursion gives
`dᵢ = 2 + ((kτ)² − 1 + τ² q / R) / d_{i+1}` and, from `d_N ≥ 2`, every denominator is at least
`2`, the iterates possibly negative. For `k ≥ 0` the denominators are at least `1`. The reported
parameters `κ = 1/2`, `ā = 3/10`, `T = 1` give `kτ ≤ 1` for `κ` and `κ + ā` on every grid.

## Main definitions

* `invRic` — the backward recursion.

## Main statements

* `invRic_last`, `invRic_castSucc`, `invRic_mul_denom` — the recursion and its cleared form.
* `eq_invRic_of_rec` — a sequence satisfying the recursion is `invRic`.
* `invRic_nonneg` — the iterates are nonnegative for `−1 < kτ ≤ 1`.
* `two_le_invRic_denom`, `invRic_denom_pos`, `one_le_invRic_denom` — the denominators.
-/

namespace Dissertation.Aposteriori

variable {N : ℕ}

/-- The backward recursion `r_N = q_T`, `rᵢ = ((1 − kτ) r_{i+1} + τ q) / (1 + kτ + τ r_{i+1} / R)`
of the inventory benchmark. -/
noncomputable def invRic (k R q qT τ : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  Fin.reverseInduction qT fun _ r => ((1 - k * τ) * r + τ * q) / (1 + k * τ + τ * r / R)

variable {k R q qT τ : ℝ}

/-- The terminal value of the recursion is `q_T`. -/
theorem invRic_last : invRic k R q qT τ N (Fin.last N) = qT :=
  Fin.reverseInduction_last

/-- The backward step of the recursion. -/
theorem invRic_castSucc (i : Fin N) :
    invRic k R q qT τ N i.castSucc
      = ((1 - k * τ) * invRic k R q qT τ N i.succ + τ * q)
        / (1 + k * τ + τ * invRic k R q qT τ N i.succ / R) :=
  Fin.reverseInduction_castSucc i

/-- A sequence satisfying the backward recursion is `invRic`. -/
theorem eq_invRic_of_rec {r : Fin (N + 1) → ℝ} (hl : r (Fin.last N) = qT)
    (hc : ∀ i : Fin N,
      r i.castSucc = ((1 - k * τ) * r i.succ + τ * q) / (1 + k * τ + τ * r i.succ / R)) :
    r = invRic k R q qT τ N := by
  funext i
  induction i using Fin.reverseInduction with
  | last => rw [hl, invRic_last]
  | cast i ih => rw [hc i, ih, invRic_castSucc]

/-- **The iterates are nonnegative** for `R > 0`, `q, q_T ≥ 0`, `τ ≥ 0` and `−1 < kτ ≤ 1`. -/
theorem invRic_nonneg (hR : 0 < R) (hq : 0 ≤ q) (hqT : 0 ≤ qT) (hk : 0 < 1 + k * τ)
    (hτ : 0 ≤ τ) (hkτ : k * τ ≤ 1) (i : Fin (N + 1)) : 0 ≤ invRic k R q qT τ N i := by
  induction i using Fin.reverseInduction with
  | last => rw [invRic_last]; exact hqT
  | cast i ih =>
    rw [invRic_castSucc]
    have h1 : 0 ≤ 1 - k * τ := by linarith
    have h2 : 0 < 1 + k * τ + τ * invRic k R q qT τ N i.succ / R := by
      have : 0 ≤ τ * invRic k R q qT τ N i.succ / R := by positivity
      linarith
    positivity

/-- **For `kτ ≥ 1` the denominators are at least `2`**: `d_N = 1 + kτ + τ q_T / R ≥ 2`, and
`dᵢ = 2 + ((kτ)² − 1 + τ² q / R) / d_{i+1}` with a nonnegative numerator. -/
theorem two_le_invRic_denom (hR : 0 < R) (hq : 0 ≤ q) (hqT : 0 ≤ qT) (hτ : 0 ≤ τ)
    (hkτ : 1 ≤ k * τ) (i : Fin (N + 1)) :
    2 ≤ 1 + k * τ + τ * invRic k R q qT τ N i / R := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [invRic_last]
    have : 0 ≤ τ * qT / R := by positivity
    linarith
  | cast i ih =>
    have hd : 0 < 1 + k * τ + τ * invRic k R q qT τ N i.succ / R := by linarith
    have key : 1 + k * τ + τ * (((1 - k * τ) * invRic k R q qT τ N i.succ + τ * q)
          / (1 + k * τ + τ * invRic k R q qT τ N i.succ / R)) / R
        = 2 + ((k * τ) ^ 2 - 1 + τ * (τ * q) / R)
          / (1 + k * τ + τ * invRic k R q qT τ N i.succ / R) := by
      have hRd : (1 + k * τ) * R + τ * invRic k R q qT τ N i.succ ≠ 0 := by
        have h := mul_pos hR hd
        rw [mul_add, mul_add, mul_div_cancel₀ _ hR.ne'] at h
        nlinarith
      field_simp
      ring
    rw [invRic_castSucc, key]
    have hn : 0 ≤ (k * τ) ^ 2 - 1 + τ * (τ * q) / R := by
      have : 0 ≤ τ * (τ * q) / R := by positivity
      nlinarith
    have := div_nonneg hn hd.le
    linarith

/-- **The denominators are positive** for `R > 0`, `q, q_T ≥ 0`, `τ ≥ 0` and `1 + kτ > 0`. -/
theorem invRic_denom_pos (hR : 0 < R) (hq : 0 ≤ q) (hqT : 0 ≤ qT) (hk : 0 < 1 + k * τ)
    (hτ : 0 ≤ τ) (i : Fin (N + 1)) : 0 < 1 + k * τ + τ * invRic k R q qT τ N i / R := by
  rcases le_total (k * τ) 1 with hkτ | hkτ
  · have := invRic_nonneg hR hq hqT hk hτ hkτ i
    have : 0 ≤ τ * invRic k R q qT τ N i / R := by positivity
    linarith
  · linarith [two_le_invRic_denom hR hq hqT hτ hkτ i]

/-- **The denominators are at least `1`** on every grid, for `R > 0`, `q, q_T ≥ 0`,
`k, τ ≥ 0`. -/
theorem one_le_invRic_denom (hR : 0 < R) (hq : 0 ≤ q) (hqT : 0 ≤ qT) (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (i : Fin (N + 1)) : 1 ≤ 1 + k * τ + τ * invRic k R q qT τ N i / R := by
  have hkτ0 : 0 ≤ k * τ := mul_nonneg hk hτ
  rcases le_total (k * τ) 1 with hkτ | hkτ
  · have := invRic_nonneg hR hq hqT (by linarith) hτ hkτ i
    have : 0 ≤ τ * invRic k R q qT τ N i / R := by positivity
    linarith
  · linarith [two_le_invRic_denom hR hq hqT hτ hkτ i]

/-- **The cleared recursion**: `(1 + kτ + τ r_{i+1} / R) rᵢ = (1 − kτ) r_{i+1} + τ q`, for
`R > 0`, `q, q_T ≥ 0`, `τ ≥ 0` and `1 + kτ > 0`. -/
theorem invRic_mul_denom (hR : 0 < R) (hq : 0 ≤ q) (hqT : 0 ≤ qT) (hk : 0 < 1 + k * τ)
    (hτ : 0 ≤ τ) (i : Fin N) :
    (1 + k * τ + τ * invRic k R q qT τ N i.succ / R) * invRic k R q qT τ N i.castSucc
      = (1 - k * τ) * invRic k R q qT τ N i.succ + τ * q := by
  have h := invRic_denom_pos hR hq hqT hk hτ i.succ
  rw [invRic_castSucc, mul_div_cancel₀ _ h.ne']

/-- The discrete Riccati recursion stays positive for a positive running and terminal cost. -/
theorem invRic_pos (hR : 0 < R) (hq : 0 < q) (hqT : 0 < qT)
    (hk : 0 ≤ k) (hτ : 0 < τ) (hkτ : k * τ ≤ 1) (i : Fin (N + 1)) :
    0 < invRic k R q qT τ N i := by
  induction i using Fin.reverseInduction with
  | last => rw [invRic_last]; exact hqT
  | cast i ih =>
    rw [invRic_castSucc]
    have h1 : 0 ≤ 1 - k * τ := by linarith
    exact div_pos (by nlinarith [mul_nonneg h1 ih.le, mul_pos hτ hq])
      (one_pos.trans_le (one_le_invRic_denom hR hq.le hqT.le hk hτ.le i.succ))

end Dissertation.Aposteriori
