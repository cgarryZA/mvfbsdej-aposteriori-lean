/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppC
import APosteriori.Law.Empirical
import APosteriori.PaperSpec.Sec4

/-!
# Appendix C of the a-posteriori paper: what the law plug-in estimates

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. An independent scoring
batch estimates each residual second moment without bias; the maximum over the nodes is not claimed
to be unbiased. The obstruction to a dimension-free rate has a second-moment bound one, so it does
not come from rescaling the data.

## Main definitions

* `APosteriori.PaperSpec.rem_lawplugin_sample_split` — Remark C.3, the sample split.
* `APosteriori.PaperSpec.rem_lawplugin_no_dimension_free_rate` — Remark C.3, no dimension-free
  rate from a second-moment bound.
* `APosteriori.PaperSpec.prop_lawbridge_no_quadratic` — Proposition C.2, no quadratic bound in
  the absolute difference.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- An independent scoring batch is conditionally unbiased for each residual second
moment. The maximum over nodes is not asserted to be an unbiased estimator. -/
def rem_lawplugin_sample_split : Prop :=
  ∀ {Θ : Type u} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    {Ξ : Type v} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (F : Θ → Ξ → ℝ), Measurable (Function.uncurry F) →
    Integrable (Function.uncurry F) (Q.prod P) →
    (Q.prod P)[Function.uncurry F | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q.prod P]
      fun p => ∫ x, F p.1 x ∂P

/-- No bound uniform in dimension can force W₂ to decay at an algebraic rate from only
a bounded second moment. Even the best N-point empirical law has a fixed error in a
sufficiently large dimension. -/
def rem_lawplugin_no_dimension_free_rate : Prop :=
  ∀ (N : ℕ) [NeZero N],
    ∃ d : ℕ, ∃ μ : P2 (EuclideanSpace ℝ (Fin d)),
      (∫ x, ‖x‖^2 ∂μ.law) ≤ 1 ∧
      ∀ x : Fin N → EuclideanSpace ℝ (Fin d), (1/2 : ℝ) ≤ w2P μ (P2.empirical x)

/-- The absence of a quadratic absolute-difference bound holds for actual residuals,
already on one step with unit Lipschitz constants. A terminal mean coefficient and a
nonzero constant terminal residual supply the first-order cross term. -/
def prop_lawbridge_no_quadratic : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ K : ℝ, 0 ≤ K →
    ∃ C : Coeffs ν 1 1 1,
      JointBorel 1 C ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 C ∧ AssumptionC1 1 1 C ∧
      (∀ i < 1, LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt 1 1 i) 1 C) ∧
      ∃ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ (by norm_num : 0 < (1 : ℝ)/1) 1) 1 1,
      ∃ (ϱ : Fin 1 → P2 (TupleH ν 1 1 1)) (ρ : P2 (EuclideanSpace ℝ (Fin 1))),
        0 < Θ.lawGap ϱ ρ ∧ Θ.lawGap ϱ ρ ≤ 1 ∧
        |Θ.EpiPlug C 1 (fun _ _ => 0) ϱ ρ - Θ.Epi C 1 (fun _ _ => 0)| > K * Θ.lawGap ϱ ρ ^ 2

end APosteriori.PaperSpec
