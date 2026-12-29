/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NodewiseRegular
import MVFBSDEJ.WellPosedness.Remarks.CouplingFormIntegrable

/-!
# The interior conditions over couplings at every time of `[0, T)`

The interior conditions of Assumptions 2.3 and 2.5 hold for almost every time and along inputs known
at that time. In coupling form they do not depend on the filtered probability space, so they can be
read on the unit interval with a constant filtration, on which every coupling is realised at every
time, including `t = 0`. The time regularity of the coefficients then gives the coupling form at
every `t ∈ [0, T)`, in particular at the nodes of a grid, with no condition on the initial
σ-algebra.

## Main statements

* `couplingLipAt_of_coeffTimeRegular` — the Lipschitz condition.
* `couplingMonoAt_of_coeffTimeRegular` — the monotonicity condition.
-/

open MeasureTheory Filter Topology unitInterval MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness APosteriori.WellPosedness.System

namespace APosteriori.FrozenLaw
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E]

/-- **The Lipschitz condition over couplings at the time `t`.** -/
def CouplingLipAt (t L : ℝ) (C : Coeffs ν n m d) : Prop :=
  ∀ (μ μ' : P2 (TupleH ν n m d)) (γ : Measure (TupleH ν n m d × TupleH ν n m d)),
    IsCoupling μ.law μ'.law γ →
    ∀ᵐ p ∂γ, ‖C.b t p.1 μ - C.b t p.2 μ'‖ + ‖C.σ t p.1 μ - C.σ t p.2 μ'‖
        + ‖C.h t p.1 μ - C.h t p.2 μ'‖ + ‖C.f t p.1 μ - C.f t p.2 μ'‖
      ≤ L * (tupleNorm (p.1 - p.2) + w2H μ μ')

/-- **The monotonicity condition over couplings at the time `t`.** -/
def CouplingMonoAt (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ) (C : Coeffs ν n m d) :
    Prop :=
  ∀ (μ μ' : P2 (TupleH ν n m d)) (γ : Measure (TupleH ν n m d × TupleH ν n m d)),
    IsCoupling μ.law μ'.law γ →
    ∫ p, interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t p.1 p.2 μ μ') ∂γ
      ≤ ∫ p, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff C t p.1 p.2 μ μ') ∂γ

/-- The constant filtration on the unit interval. -/
def unitFiltration : Filtration ℝ (inferInstance : MeasurableSpace I) where
  seq _ := inferInstance
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

theorem supportsUniform_unitFiltration : SupportsUniform unitFiltration (volume : Measure I) :=
  fun _ _ => ⟨id, measurable_id, Measure.map_id⟩

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {t : ℝ}

theorem diagonalLipschitzH_unit (hJ : JointBorel T C) (hU : SupportsUniform ℱ P)
    (h23 : Assumption23 ℱ P T L C) :
    DiagonalLipschitzH unitFiltration (volume : Measure I) T L C :=
  (diagonalLipschitzH_congr_basis (jointBorel_iff.1 hJ).1.toCoeffBorel hU
    supportsUniform_unitFiltration).1 (assumption23_iff.1 h23).2.1

/-- **The Lipschitz condition over couplings holds at every `t ∈ [0, T)`** under the time
regularity of the coefficients. -/
theorem couplingLipAt_of_coeffTimeRegular (hJ : JointBorel T C) (hreg : CoeffTimeRegular T C)
    (hU : SupportsUniform ℱ P) (h23 : Assumption23 ℱ P T L C) (ht : t ∈ Set.Ico (0 : ℝ) T) :
    CouplingLipAt t L C := by
  intro μ μ' γ hγ
  have hB := (jointBorel_iff.1 hJ).1.toCoeffBorel
  obtain ⟨Θ, Θ', hΘ, hΘ', hL, hL', hmap, hlaw, hlaw'⟩ := exists_pair_map_eq_of_uniform
    (P := (volume : Measure I)) le_rfl measurable_id Measure.map_id hγ
  have key := diagonalLipschitzHAt_of_coeffTimeRegular hreg (diagonalLipschitzH_unit hJ hU h23) ht
    Θ Θ' hΘ hΘ' hL hL'
  rw [hlaw, hlaw'] at key
  subst hmap
  exact (ae_map_iff (hL.aestronglyMeasurable.aemeasurable.prodMk
    hL'.aestronglyMeasurable.aemeasurable)
    (measurableSet_le (measurable_coeffDiff_of_coeffBorel hB (Set.Ico_subset_Icc_self ht) μ μ')
      (measurable_const.mul (measurable_tupleNorm_sub.add measurable_const)))).2 key

/-- **The monotonicity condition over couplings holds at every `t ∈ [0, T)`** under the time
regularity of the coefficients. -/
theorem couplingMonoAt_of_coeffTimeRegular (hT : 0 < T) (hJ : JointBorel T C)
    (hreg : CoeffTimeRegular T C) (hU : SupportsUniform ℱ P) (h23 : Assumption23 ℱ P T L C)
    (h25 : Assumption25 ℱ P T G α β₁ β₂ C) (ht : t ∈ Set.Ico (0 : ℝ) T) :
    CouplingMonoAt t G β₁ β₂ C := by
  intro μ μ' γ hγ
  have hB := (jointBorel_iff.1 hJ).1
  have h25' := (assumption25_congr_basis hJ hU supportsUniform_unitFiltration hT).1 h25
  obtain ⟨Θ, Θ', hΘ, hΘ', hL, hL', hmap, hlaw, hlaw'⟩ := exists_pair_map_eq_of_uniform
    (P := (volume : Measure I)) le_rfl measurable_id Measure.map_id hγ
  have key := diagonalMonotoneAt_of_coeffTimeRegular hB hreg (diagonalLipschitzH_unit hJ hU h23)
    h25'.diagonalMonotone ht Θ Θ' hΘ hΘ' hL hL'
  rw [hlaw, hlaw'] at key
  have hae := hL.aestronglyMeasurable.aemeasurable.prodMk hL'.aestronglyMeasurable.aemeasurable
  rw [← hmap, integral_map hae (aestronglyMeasurable_interiorPairing_of_coeffBorel hB.toCoeffBorel
    (Set.Ico_subset_Icc_self ht) G μ μ' _), integral_map hae
    (aestronglyMeasurable_dissipation_diagDiff G β₁ β₂ C t _ _ _)]
  exact key

end APosteriori.FrozenLaw
