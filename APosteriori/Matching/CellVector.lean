/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellAverage
import APosteriori.Channels
import LevyStochCalc.Probability.Progressive

/-!
# Vectors of time integrals over a cell

The vector `(∫_p^q β_i ds)_i` of the time integrals of finitely many processes over `[p, q]`: its
measurability, square integrability and the bound of its second moment by `(q - p)` times the
energy on `[p, q]`.

## Main definitions

* `cellVec` — the vector of the time integrals.

## Main statements

* `lintegral_cellVec_sq_le` — the bound of the second moment.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace APosteriori

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : ℕ} {β : Fin k → Ω → ℝ → ℝ}
  {p q : ℝ}

/-- The vector `(∫_p^q β_i ds)_i`. -/
noncomputable def cellVec (β : Fin k → Ω → ℝ → ℝ) (p q : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => ∫ s in Set.Icc p q, β i ω s

omit mΩ in
theorem cellVec_apply (β : Fin k → Ω → ℝ → ℝ) (p q : ℝ) (ω : Ω) (i : Fin k) :
    cellVec β p q ω i = ∫ s in Set.Icc p q, β i ω s := rfl

theorem stronglyMeasurable_cellVec {ℱ : Filtration ℝ mΩ}
    (hβ : ∀ i, LevyStochCalc.Probability.ProgressivelyMeasurable ℱ (β i)) (p q : ℝ) :
    StronglyMeasurable[ℱ q] (cellVec β p q) := by
  letI : MeasurableSpace Ω := ℱ q
  refine Measurable.stronglyMeasurable ((MeasurableEquiv.toLp 2 _).measurable.comp
    (measurable_pi_lambda _ fun i => ?_))
  exact ((hβ i).stronglyMeasurable_setIntegral measurableSet_Icc
    (fun _ hs => hs.2) volume).measurable

/-- **The second moment of the vector of the time integrals over `[p, q]`** is at most `q - p`
times the energy on `[p, q]`. -/
theorem lintegral_cellVec_sq_le (hβ : ∀ i, Measurable (Function.uncurry (β i))) (p q : ℝ) :
    ∫⁻ ω, ‖cellVec β p q ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (q - p)
        * ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖β i ω s‖ₑ ^ 2 ∂volume ∂P := by
  have hm : ∀ i, Measurable fun ω => ∫⁻ s in Set.Icc p q, ‖β i ω s‖ₑ ^ 2 := fun i =>
    ((hβ i).enorm.pow_const 2).lintegral_prod_right'
  calc ∫⁻ ω, ‖cellVec β p q ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (q - p) * ∑ i, (∫⁻ s in Set.Icc p q, ‖β i ω s‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [cellVec, MVFBSDEJ.WellPosedness.System.enorm_toLp_sq, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => enorm_setIntegral_Icc_sq_le (hβ i).stronglyMeasurable ω
    _ = _ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
          lintegral_finsetSum _ fun i _ => hm i]

theorem memLp_cellVec (hβ : ∀ i, Measurable (Function.uncurry (β i)))
    (hq : ∀ i, ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖β i ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    MemLp (cellVec β p q) 2 P :=
  MemLp.of_eval_piLp fun i => memLp_setIntegral_Icc (hβ i).stronglyMeasurable (hq i)

end APosteriori
