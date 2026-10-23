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

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. An independent scoring
batch estimates each residual second moment without bias; the maximum over the nodes is not claimed
to be unbiased. The obstruction to a dimension-free rate has a second-moment bound one, so it does
not come from rescaling the data.

## Main definitions

* `APosteriori.PaperSpec.rem_lawplugin_sample_split` — Remark C.3, the sample split.
* `APosteriori.PaperSpec.rem_lawplugin_no_dimension_free_rate` — Remark C.3, no dimension-free
  rate from a second-moment bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Remark C.3, the sample split: for independent `θ ~ Q` (the realised candidate and pilot law)
and `x ~ P` (the scoring noise) and an integrable jointly measurable `F`, the conditional
expectation of `F(θ, x)` given `θ` is `∫ F(θ, x) dP(x)`, so a mean over fresh scoring samples is
conditionally unbiased for each residual second moment. -/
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

end APosteriori.PaperSpec
