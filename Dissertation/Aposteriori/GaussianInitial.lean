/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.FullLawDissipation
import Dissertation.Aposteriori.Spec.SineExamples
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Dissertation.Aposteriori.Spec.RemD4Printed
import Dissertation.Aposteriori.Spec.InventoryExamples

/-!
# A standard Gaussian initial datum

On `ℝ` with the law `𝒩(0, 1)` and the constant Borel filtration, the identity `ξ₀(x) = x ∈ ℝ¹`
has the law `𝒩(0, 1)`, is `ℱ₀`-measurable and is square integrable.

## Main statements

* `benchAdmiss_gaussian_initial` — the standard Gaussian initial datum.
-/

open MeasureTheory Filter ProbabilityTheory

namespace Dissertation.Aposteriori

open Dissertation.WellPosedness.Spec Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Existence Dissertation.Aposteriori.Spec

/-- **A standard Gaussian initial datum**: on `ℝ` with the law `𝒩(0, 1)` and the constant Borel
filtration, `ξ₀(x) = x ∈ ℝ¹` has the law `𝒩(0, 1)`, is `ℱ₀`-measurable and square integrable. -/
theorem benchAdmiss_gaussian_initial :
    HasLaw (fun x : ℝ => (EuclideanSpace.single (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)) 0)
        (gaussianReal 0 1) (gaussianReal 0 1)
      ∧ StronglyMeasurable[Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl 0]
        (fun x : ℝ => (EuclideanSpace.single (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)))
      ∧ MemLp (fun x : ℝ => (EuclideanSpace.single (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)))
        2 (gaussianReal 0 1) := by
  have hcoord : ∀ (a : Fin 1) (x : ℝ),
      (EuclideanSpace.single (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)) a = x := fun a x => by
    fin_cases a
    simp
  refine ⟨?_, stronglyMeasurable_iff_forall_coord.mpr fun a => ?_,
    memLp_iff_forall_coord.mpr fun a => ?_⟩
  · simp only [hcoord]
    exact HasLaw.id
  · simp only [hcoord]
    exact (measurable_id : Measurable fun x : ℝ => x)
  · simp only [hcoord]
    exact memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 ENNReal.ofNat_ne_top

end Dissertation.Aposteriori
