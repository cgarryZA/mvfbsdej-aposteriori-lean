/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppDShifts

/-!
# Appendix D.1 of the a-posteriori paper, the energy of constant shifts: proofs

## Main statements

* `APosteriori.Acceptance.app_exact_eff_shifts` — `A = ε²ζ²T` for the Brownian shift and
  `A = ε²ζ²ν(E)T` for the jump shift.
* `APosteriori.Acceptance.app_exact_eff_shifts_hypotheses` — a probability space, one step and
  a finite mark measure.
-/

open MeasureTheory

namespace APosteriori.Acceptance

universe u v

/-- Appendix D.1, the energy of the constant shifts: each cell contributes `τ (εζ)²`, times
`ν(E)` for the jump shift, and the `N` cells sum to `T`. -/
theorem app_exact_eff_shifts : APosteriori.PaperSpec.app_exact_eff_shifts.{u, v} := by
  intro Ω _ P _ E _ ν T ε ζ N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨?_, fun hν => ?_⟩
  · simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, add_zero, sq_abs, integral_const, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, probReal_univ, one_mul]
    field_simp
  · simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      sq_abs, integral_const, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, probReal_univ, one_mul]
    simp only [Measure.real]
    field_simp

/-- **The hypotheses of the constant shifts hold**: a probability space, one step, and the
single-mark measure `ν = δ₀`, which is finite. -/
theorem app_exact_eff_shifts_hypotheses :
    IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧ (0 : ℕ) < 1 ∧
      IsFiniteMeasure (Measure.dirac (0 : ℝ)) :=
  ⟨inferInstance, Nat.one_pos, inferInstance⟩

end APosteriori.Acceptance
