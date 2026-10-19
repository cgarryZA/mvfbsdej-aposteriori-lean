/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential remainder `E_m`

The exponential remainder

  `E_m(z) := exp z − ∑_{j < m} z^j / j!`

is the exponential series with its first `m` terms removed. Over `ℝ` and over `ℂ` the remainder
is the tail of the exponential series from degree `m` on, and the complex remainder is dominated
by the real one at the modulus of its argument. Together with monotonicity of `E_m` on
`[0, ∞)`, this gives `‖E_m(z)‖ ≤ E_m(r)` whenever `‖z‖ ≤ r`.

## Main definitions

* `expRemainder`, `expRemainderC` — the remainder at a real and at a complex argument.

## Main statements

* `expRemainder_succ`, `expRemainderC_succ` — peeling the leading term:
  `E_m(z) = z^m/m! + E_{m+1}(z)`.
* `hasSum_expRemainderC`, `hasSum_expRemainder` — the remainder is the tail of the exponential
  series from degree `m` on, over `ℂ` and over `ℝ`.
* `norm_expRemainderC_le` — `‖E_m(z)‖ ≤ E_m(‖z‖)`: the complex remainder is dominated by the
  real one at the modulus of its argument.
* `expRemainder_mono` — `E_m` is monotone on the nonnegative reals.
* `norm_expRemainderC_le_of_norm_le` — `‖E_m(z)‖ ≤ E_m(r)` for `‖z‖ ≤ r`.
-/

namespace Dissertation.Aposteriori

open Finset Filter Asymptotics

/-- The exponential remainder `E_m(z) = exp z − ∑_{j < m} z^j / j!`. -/
noncomputable def expRemainder (m : ℕ) (z : ℝ) : ℝ :=
  Real.exp z - ∑ j ∈ range m, z ^ j / j.factorial

/-- Peeling the leading term of the remainder. -/
theorem expRemainder_succ (m : ℕ) (z : ℝ) :
    expRemainder m z = z ^ m / m.factorial + expRemainder (m + 1) z := by
  unfold expRemainder
  rw [Finset.sum_range_succ]
  ring

/-- The exponential remainder `E_m(z) = exp z − ∑_{j < m} z^j / j!` at a complex argument. -/
noncomputable def expRemainderC (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp z - ∑ j ∈ range m, z ^ j / j.factorial

/-- Peeling the leading term of the remainder at a complex argument. -/
theorem expRemainderC_succ (m : ℕ) (z : ℂ) :
    expRemainderC m z = z ^ m / m.factorial + expRemainderC (m + 1) z := by
  unfold expRemainderC
  rw [Finset.sum_range_succ]
  ring

/-- The remainder is the tail of the exponential series from degree `m` on. -/
theorem hasSum_expRemainderC (m : ℕ) (z : ℂ) :
    HasSum (fun d : ℕ => z ^ (d + m) / (d + m).factorial) (expRemainderC m z) := by
  have h : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  exact (hasSum_nat_add_iff' (f := fun n : ℕ => z ^ n / (n.factorial : ℂ)) m).2 h

/-- The real remainder is the tail of the exponential series from degree `m` on. -/
theorem hasSum_expRemainder (m : ℕ) (x : ℝ) :
    HasSum (fun d : ℕ => x ^ (d + m) / (d + m).factorial) (expRemainder m x) := by
  have h : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact (hasSum_nat_add_iff' (f := fun n : ℕ => x ^ n / (n.factorial : ℝ)) m).2 h

/-- The complex remainder is dominated by the real remainder at the modulus of its argument. -/
theorem norm_expRemainderC_le (m : ℕ) (z : ℂ) : ‖expRemainderC m z‖ ≤ expRemainder m ‖z‖ := by
  refine (hasSum_expRemainderC m z).norm_le_of_bounded (hasSum_expRemainder m ‖z‖) ?_
  intro d
  rw [norm_div, norm_pow]
  simp

/-- The real remainder is monotone on the nonnegative reals. -/
theorem expRemainder_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    expRemainder m x ≤ expRemainder m y :=
  hasSum_le (fun d => by gcongr) (hasSum_expRemainder m x) (hasSum_expRemainder m y)

/-- The complex remainder at an argument of modulus at most `r` is dominated by the real
remainder at `r`. -/
theorem norm_expRemainderC_le_of_norm_le {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (m : ℕ) :
    ‖expRemainderC m z‖ ≤ expRemainder m r :=
  (norm_expRemainderC_le m z).trans (expRemainder_mono (norm_nonneg z) hzr m)

end Dissertation.Aposteriori
