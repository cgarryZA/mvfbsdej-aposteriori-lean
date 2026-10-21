/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.ContMarkMeasure
import LevyStochCalc.Poisson.CompensatedProfile

/-!
# Energies in the feature span of the infinite-activity benchmark

For the Lévy measure `ν_∞ = Λ e⁻² de` on `(0, 1]` of §8.1.5 and the weighted features `qⱼ`, the
squared `L²(ν_∞)` norm of `∑ⱼ xⱼ qⱼ` is `Λ ∑ⱼ xⱼ²`; so a node-measurable coefficient vector whose
element of the feature span is square integrable has square-integrable coordinates.

## Main statements

* `integral_sum_weightedFeature_sq` — `‖∑ⱼ xⱼ qⱼ‖²_{L²(ν_∞)} = Λ ∑ⱼ xⱼ²`.
* `memLp_of_integrable_energy` — square-integrable coordinates from a square-integrable element of
  the feature span.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ LevyStochCalc.Driver

/-- The squared `L²(ν_∞)` norm of an element `∑ⱼ xⱼ qⱼ` of the feature span is `Λ ∑ⱼ xⱼ²`. -/
theorem integral_sum_weightedFeature_sq {Λ : ℝ} (hΛ : 0 ≤ Λ) {J : ℕ} (x : Fin J → ℝ) :
    ∫ e, (∑ j, x j * weightedFeature j e) ^ 2 ∂nuInf Λ = Λ * ∑ j, x j ^ 2 := by
  have hg : ∀ j k : Fin J, markGram (nuInf Λ) Set.univ J j k = if j = k then Λ else 0 := by
    intro j k
    simp only [markGram, Matrix.of_apply, Measure.restrict_univ]
    rw [integral_weightedFeature_mul hΛ]
    simp only [Fin.val_inj]
  simp only [sq]
  rw [integral_sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- A node-measurable coefficient vector whose element `∑ⱼ aⱼ qⱼ` of the feature span is square
integrable has square-integrable coordinates. -/
theorem memLp_of_integrable_energy {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Λ : ℝ} (hΛ : 0 < Λ) {J : ℕ} {a : Fin J → Ω → ℝ}
    (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hE : Integrable (fun ω => ∫ e, (∑ j, a j ω * weightedFeature j e) ^ 2 ∂nuInf Λ) P)
    (j : Fin J) : MemLp (a j) 2 P := by
  have hs : Integrable (fun ω => ∑ j, a j ω ^ 2) P := by
    have h := hE.const_mul Λ⁻¹
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [integral_sum_weightedFeature_sq hΛ.le]
    field_simp
  have hm' : AEStronglyMeasurable[mΩ] (a j) P := ((ha j).mono hm).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm']
  refine hs.mono' (hm'.pow 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun j => a j ω ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)

end Dissertation.Aposteriori
