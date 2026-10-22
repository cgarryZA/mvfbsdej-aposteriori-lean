/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2
import LevyStochCalc.Driver.Existence
import LevyStochCalc.Brownian.CrossOrthogonalityDirectCross

/-!
# §2 of the a-posteriori paper: instances of the coupling bounds and of the representation

The hypotheses of `APosteriori.PaperSpec.lem_law` (Lemma 2.6) and of
`APosteriori.PaperSpec.sec2_prp_enlargement` (§2.1) are met by data the manuscript intends,
with the objects they quantify over nonzero.

## Main statements

* `APosteriori.Acceptance.lem_law_hypotheses` — distinct square-integrable tuples and states.
* `APosteriori.Acceptance.sec2_prp_enlargement_hypotheses` — a Lévy driver with `d = 1` and
  a square-integrable martingale of the enlarged filtration that is not almost surely zero.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged
    LevyStochCalc.Driver

/-- **The hypotheses of Lemma 2.6 can be met by distinct nonzero data.** On `(ℝ, δ₀)` with marks
`(ℝ, δ₀)` and `n = m = d = 1`, the constant tuple `θ = (1, 0, 0, 0) ≠ 0` and the zero tuple are
square integrable, and so are the constant state `1 ≠ 0` and the zero state. -/
theorem lem_law_hypotheses :
    IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧ SigmaFinite (Measure.dirac (0 : ℝ)) ∧
      ((EuclideanSpace.single 0 1, 0, 0, 0) : TupleH (Measure.dirac (0 : ℝ)) 1 1 1) ≠ 0 ∧
      MemLp (fun _ : ℝ => ((EuclideanSpace.single 0 1, 0, 0, 0) :
        TupleH (Measure.dirac (0 : ℝ)) 1 1 1)) 2 (Measure.dirac 0) ∧
      MemLp (fun _ : ℝ => (0 : TupleH (Measure.dirac (0 : ℝ)) 1 1 1)) 2 (Measure.dirac 0) ∧
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 ∧
      MemLp (fun _ : ℝ => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 2
        (Measure.dirac 0) ∧
      MemLp (fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin 1))) 2 (Measure.dirac 0) := by
  have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
    simp at this
  refine ⟨inferInstance, inferInstance, ?_, memLp_const _, memLp_const _, h1, memLp_const _,
    memLp_const _⟩
  intro h
  exact h1 (congrArg Prod.fst h)

/-- **The hypotheses of the representation property can be met by a nonzero martingale.** Some
probability space carries a Lévy driver with `d = 1` and `ν = δ₀`; with `𝒢₀ = ⊥` (independent of
the driver) and `T = 1`, the martingale `M_t = E[W_1 − W_0 | ℱ_t]` of the enlarged filtration is
square integrable at every time and `M_1 = W_1 − W_0` is not almost surely zero; and `ν = δ₀` is
σ-finite on the countably generated `ℝ`. -/
theorem sec2_prp_enlargement_hypotheses :
    SigmaFinite (Measure.dirac (0 : ℝ)) ∧ MeasurableSpace.CountablyGenerated ℝ ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) (h𝒢₀ : (⊥ : MeasurableSpace Ω) ≤ ‹_›)
      (_ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (M : ℝ → Ω → ℝ),
      0 < (1 : ℕ) ∧ (0 : ℝ) < 1 ∧ Martingale M (enlJoint ⊥ D h𝒢₀) P ∧
        (∀ t, MemLp (M t) 2 P) ∧ ¬ (M 1 =ᵐ[P] 0) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  set V := D.W.W 0 with hV
  set ξ : Ω → ℝ := fun ω => V.W 1 ω - V.W 0 ω with hξ
  have hξL : MemLp ξ 2 P :=
    LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.memLp_two_increment_of_le V le_rfl
      zero_le_one
  set ℱ := enlJoint ⊥ D (bot_le : (⊥ : MeasurableSpace Ω) ≤ ‹_›) with hℱ
  refine ⟨Ω, inferInstance, P, inferInstance, D, bot_le, hind₀, fun t => P[ξ | ℱ t], one_pos,
    one_pos, martingale_condExp ξ ℱ P, fun t => hξL.condExp one_le_two, ?_⟩
  · have hB := isBrownianFiltration_enlJoint D (bot_le : (⊥ : MeasurableSpace Ω) ≤ ‹_›) hind₀ 0
    have hm : StronglyMeasurable[ℱ 1] ξ :=
      ((hB.measurable 1).sub
        ((hB.measurable 0).mono (ℱ.mono zero_le_one) le_rfl)).stronglyMeasurable
    have hc : P[ξ | ℱ 1] = ξ :=
      condExp_of_stronglyMeasurable (ℱ.le 1) hm (hξL.integrable one_le_two)
    intro h
    change P[ξ | ℱ 1] =ᵐ[P] 0 at h
    rw [hc] at h
    have hlaw : P.map ξ = gaussianReal 0 ⟨1 - 0, by norm_num⟩ :=
      V.increment_gaussian le_rfl zero_lt_one
    have hmap : P.map ξ = Measure.dirac 0 := by
      rw [Measure.map_congr h, show (0 : Ω → ℝ) = fun _ => 0 from rfl, Measure.map_const,
        measure_univ, one_smul]
    have hns := nullSingletonClass_gaussianReal (μ := 0) (v := ⟨1 - 0, by norm_num⟩)
      (fun hv => one_ne_zero ((sub_zero (1 : ℝ)).symm.trans (congrArg Subtype.val hv)))
    have h0 : gaussianReal 0 ⟨1 - 0, by norm_num⟩ {0} = 0 := measure_singleton 0
    rw [← hlaw, hmap] at h0
    simp at h0

end APosteriori.Acceptance
