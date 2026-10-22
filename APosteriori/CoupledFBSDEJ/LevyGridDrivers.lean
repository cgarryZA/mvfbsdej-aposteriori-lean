/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridStochasticInputs
import LevyStochCalc.Driver.VectorIncrement
import LevyStochCalc.Poisson.CompensatedIsometry

/-!
# The uniform grid and two facts on Gaussian and independent variables

The nodes `iτ` of the uniform grid of step `τ` are nonnegative and increasing for `τ ≥ 0`,
strictly increasing for `τ > 0`, and consecutive nodes differ by `τ`. A variable with a centred
Gaussian law is square-integrable, and variables measurable for independent σ-algebras are
independent; both enter the Brownian increments of a Lévy driver over the cells of the grid.

## Main definitions

* `APosteriori.CoupledFBSDEJ.gridNode` — the `i`-th node `iτ` of the uniform grid.

## Main statements

* `APosteriori.CoupledFBSDEJ.memLp_two_of_map_gaussianReal` — a centred Gaussian variable is
  square-integrable.
* `APosteriori.CoupledFBSDEJ.indepFun_of_comap_le` — variables measurable for independent
  σ-algebras are independent.
* `APosteriori.CoupledFBSDEJ.gridNode_mono`, `APosteriori.CoupledFBSDEJ.gridNode_lt_succ`,
  `APosteriori.CoupledFBSDEJ.gridNode_succ_sub` — the order and spacing of the nodes.
-/

universe u v w

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver APosteriori.OneStep
open scoped NNReal ENNReal

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d m : ℕ}

section Auxiliary

omit [IsProbabilityMeasure P] in
/-- A variable with a centred Gaussian law is square-integrable. -/
theorem memLp_two_of_map_gaussianReal {f : Ω → ℝ} (hf : Measurable f) {σ : ℝ≥0}
    (hlaw : P.map f = gaussianReal 0 σ) : MemLp f 2 P := by
  have h : MemLp id 2 (P.map f) := by
    rw [hlaw]
    exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  exact (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).mp h

omit [IsProbabilityMeasure P] in
/-- Two variables measurable for independent σ-algebras are independent. -/
theorem indepFun_of_comap_le {f g : Ω → ℝ} {m₁ m₂ : MeasurableSpace Ω} (h : Indep m₁ m₂ P)
    (h₁ : MeasurableSpace.comap f inferInstance ≤ m₁)
    (h₂ : MeasurableSpace.comap g inferInstance ≤ m₂) : IndepFun f g P :=
  indep_of_indep_of_le_right (indep_of_indep_of_le_left h h₁) h₂

end Auxiliary

section Grid

/-- The `i`-th node of the uniform grid of step `τ`. -/
noncomputable def gridNode (τ : ℝ) (i : ℕ) : ℝ := i * τ

theorem gridNode_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (i : ℕ) : 0 ≤ gridNode τ i :=
  mul_nonneg (Nat.cast_nonneg i) hτ

/-- The grid nodes increase for `τ ≥ 0`. -/
theorem gridNode_mono {τ : ℝ} (hτ : 0 ≤ τ) : Monotone (gridNode τ) := fun i j hij =>
  mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hτ

/-- The grid nodes increase strictly for `τ > 0`. -/
theorem gridNode_lt_succ {τ : ℝ} (hτ : 0 < τ) (i : ℕ) : gridNode τ i < gridNode τ (i + 1) := by
  unfold gridNode
  push_cast
  rw [add_mul, one_mul]
  linarith

/-- Consecutive grid nodes are `τ` apart. -/
theorem gridNode_succ_sub (τ : ℝ) (i : ℕ) : gridNode τ (i + 1) - gridNode τ i = τ := by
  unfold gridNode
  push_cast
  ring

end Grid

end APosteriori.CoupledFBSDEJ
