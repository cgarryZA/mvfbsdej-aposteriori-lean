/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkGrowth
import Mathlib.Probability.Independence.Basic
import LevyStochCalc.Poisson.CompensatedProfile
import APosteriori.Spec.RemD4Printed

/-!
# Linear growth at a fixed law

At a time at which the interior bound of Assumption 2.3 holds with `L ≥ 0`, under Assumption C.1
with `L_μ`, a coefficient read at a fixed law `ϱ` grows linearly in the state: comparing
`(θ, ϱ)` with `(θ, δ_θ)` and `(θ, δ_θ)` with `(0, δ₀)` gives
`‖F(θ, ϱ)‖ ≤ ‖F(0, δ₀)‖ + A + L_μ W₂(ϱ, δ_θ)`, and `W₂` obeys the triangle inequality.

## Main statements

* `w2H_triangle` — the triangle inequality for the Hilbert-norm `W₂` on `P₂(H)`.
* `norm_le_of_two_comparisons` — the bound from the two comparisons.
* `norm_le_of_lipInteriorAt_offDiagonal` — linear growth at a fixed law.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.Law APosteriori.Law
  APosteriori.Spec LevyStochCalc.Driver

/-- The triangle inequality for the Hilbert-norm `W₂` on `P₂(H)`. -/
theorem w2H_triangle {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} (μ μ' μ'' : P2 (TupleH ν n m d)) :
    w2H μ μ'' ≤ w2H μ μ' + w2H μ' μ'' := by
  haveI : IsProbabilityMeasure (μ.law.map toL2) :=
    Measure.isProbabilityMeasure_map measurable_toL2.aemeasurable
  haveI : IsProbabilityMeasure (μ'.law.map toL2) :=
    Measure.isProbabilityMeasure_map measurable_toL2.aemeasurable
  haveI : IsProbabilityMeasure (μ''.law.map toL2) :=
    Measure.isProbabilityMeasure_map measurable_toL2.aemeasurable
  exact w2_triangle (w2sq_map_toL2_ne_top μ μ') (w2sq_map_toL2_ne_top μ' μ'')

/-- `‖F(θ, ϱ)‖ ≤ ‖F(0, δ₀)‖ + A + L_μ W₂(ϱ, δ_θ)` from the two comparisons
`(θ, δ_θ)` to `(0, δ₀)` and `(θ, ϱ)` to `(θ, δ_θ)`. -/
theorem norm_le_of_two_comparisons {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {V : Type*}
    [NormedAddCommGroup V] (F : TupleH ν n m d → P2 (TupleH ν n m d) → V) (θ : TupleH ν n m d)
    (ϱ : P2 (TupleH ν n m d)) {A B : ℝ}
    (hA : ‖F θ (P2.dirac θ) - F 0 (P2.dirac 0)‖ ≤ A)
    (hB : ‖F θ ϱ - F θ (P2.dirac θ)‖ ≤ B) :
    ‖F θ ϱ‖ ≤ ‖F 0 (P2.dirac 0)‖ + A + B := by
  have e : F θ ϱ = (F θ ϱ - F θ (P2.dirac θ)) + (F θ (P2.dirac θ) - F 0 (P2.dirac 0))
      + F 0 (P2.dirac 0) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (F θ ϱ - F θ (P2.dirac θ)) (F θ (P2.dirac θ) - F 0 (P2.dirac 0))
  linarith

/-- **Linear growth at a fixed law from Assumption 2.3 at one time and Assumption C.1.** At a time
`t ∈ [0, T]` at which the interior bound of Assumption 2.3 holds with `L ≥ 0` (on any filtered
probability space), and under the interior bound of Assumption C.1 with `L_μ ≥ 0`, for every
`θ ∈ H` and every law `ϱ ∈ P₂(H)`, each `ψ ∈ {b, σ, h, f}` has
`‖ψ(t, θ, ϱ)‖ ≤ ‖ψ(t, 0, δ₀)‖ + (6 L + 2 L_μ) ‖θ‖ + L_μ W₂(ϱ, δ₀)`. -/
theorem norm_le_of_lipInteriorAt_offDiagonal {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Coeffs ν n m d} {T t L Lμ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hL : LipInteriorAt ℱ P t L C) (hC1 : OffDiagonalLawLipschitz C T Lμ) (hL0 : 0 ≤ L)
    (hLμ : 0 ≤ Lμ) (θ : TupleH ν n m d) (ϱ : P2 (TupleH ν n m d)) :
    ‖C.b t θ ϱ‖ ≤ ‖C.b t 0 (P2.dirac 0)‖ + (6 * L + 2 * Lμ) * ‖θ‖ + Lμ * w2H ϱ (P2.dirac 0)
    ∧ ‖C.σ t θ ϱ‖ ≤ ‖C.σ t 0 (P2.dirac 0)‖ + (6 * L + 2 * Lμ) * ‖θ‖ + Lμ * w2H ϱ (P2.dirac 0)
    ∧ ‖C.h t θ ϱ‖ ≤ ‖C.h t 0 (P2.dirac 0)‖ + (6 * L + 2 * Lμ) * ‖θ‖ + Lμ * w2H ϱ (P2.dirac 0)
    ∧ ‖C.f t θ ϱ‖ ≤ ‖C.f t 0 (P2.dirac 0)‖ + (6 * L + 2 * Lμ) * ‖θ‖
        + Lμ * w2H ϱ (P2.dirac 0) := by
  have hdθ : lawP2 P (fun _ : Ω => θ) = P2.dirac θ := lawP2_const θ
  have hd0 : lawP2 P (fun _ : Ω => (0 : TupleH ν n m d)) = P2.dirac 0 := lawP2_const 0
  obtain ⟨ω, hω⟩ := (hL ((fun _ => θ), lawP2 P (fun _ : Ω => θ))
    ⟨stronglyMeasurable_const, memLp_const θ, rfl⟩
    ((fun _ => 0), lawP2 P (fun _ : Ω => (0 : TupleH ν n m d)))
    ⟨stronglyMeasurable_const, memLp_const 0, rfl⟩).exists
  simp only [hdθ, hd0, Prod.fst_zero, Prod.snd_zero, sub_zero] at hω
  have hW : w2H (P2.dirac θ) (P2.dirac (0 : TupleH ν n m d)) ≤ 2 * ‖θ‖ := by
    rw [w2H_dirac_dirac, sub_zero]
    exact norm_toL2_le θ
  have h1 : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
  have h2 : ‖θ.2.1‖ ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
  have h3 : ‖θ.2.2.1‖ ≤ ‖θ‖ :=
    (norm_fst_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have h4 : ‖θ.2.2.2‖ ≤ ‖θ‖ :=
    (norm_snd_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have hLip : L * (‖θ.1‖ + ‖θ.2.1‖ + ‖θ.2.2.1‖ + ‖θ.2.2.2‖
      + w2H (P2.dirac θ) (P2.dirac (0 : TupleH ν n m d))) ≤ 6 * L * ‖θ‖ := by
    nlinarith [norm_nonneg θ]
  have hWϱ : w2H ϱ (P2.dirac θ) ≤ w2H ϱ (P2.dirac 0) + 2 * ‖θ‖ := by
    refine (w2H_triangle ϱ (P2.dirac 0) (P2.dirac θ)).trans ?_
    have : w2H (P2.dirac (0 : TupleH ν n m d)) (P2.dirac θ) ≤ 2 * ‖θ‖ := by
      rw [w2H_dirac_dirac]
      exact (norm_toL2_le _).trans (by rw [zero_sub, norm_neg])
    linarith
  have hW0 := w2H_nonneg ϱ (P2.dirac (0 : TupleH ν n m d))
  have hb := norm_nonneg (C.b t θ (P2.dirac θ) - C.b t 0 (P2.dirac 0))
  have hσ := norm_nonneg (C.σ t θ (P2.dirac θ) - C.σ t 0 (P2.dirac 0))
  have hh := norm_nonneg (C.h t θ (P2.dirac θ) - C.h t 0 (P2.dirac 0))
  have hf := norm_nonneg (C.f t θ (P2.dirac θ) - C.f t 0 (P2.dirac 0))
  have hB : ∀ x : ℝ, 0 ≤ x → x ≤ Lμ * w2H ϱ (P2.dirac θ) →
      x ≤ 2 * Lμ * ‖θ‖ + Lμ * w2H ϱ (P2.dirac 0) := fun x _ hx => by
    nlinarith [mul_le_mul_of_nonneg_left hWϱ hLμ]
  refine ⟨(norm_le_of_two_comparisons (C.b t) θ ϱ (A := 6 * L * ‖θ‖) (by linarith)
      (hB _ (norm_nonneg _) (hC1.b t ht θ ϱ (P2.dirac θ)))).trans_eq (by ring),
    (norm_le_of_two_comparisons (C.σ t) θ ϱ (A := 6 * L * ‖θ‖) (by linarith)
      (hB _ (norm_nonneg _) (hC1.σ t ht θ ϱ (P2.dirac θ)))).trans_eq (by ring),
    (norm_le_of_two_comparisons (C.h t) θ ϱ (A := 6 * L * ‖θ‖) (by linarith)
      (hB _ (norm_nonneg _) (hC1.h t ht θ ϱ (P2.dirac θ)))).trans_eq (by ring),
    (norm_le_of_two_comparisons (C.f t) θ ϱ (A := 6 * L * ‖θ‖) (by linarith)
      (hB _ (norm_nonneg _) (hC1.f t ht θ ϱ (P2.dirac θ)))).trans_eq (by ring)⟩
local notation "bench" => benchCoeffs (d := 1) (Measure.dirac (0 : ℝ))
  (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) 1) 0

end APosteriori
