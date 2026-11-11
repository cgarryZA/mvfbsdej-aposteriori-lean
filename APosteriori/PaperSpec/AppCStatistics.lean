/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppC
import APosteriori.Law.Empirical
import APosteriori.PaperSpec.Sec4

/-!
# Appendix C of the a-posteriori paper: what the statistic plug-in estimates

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. An independent scoring
batch estimates each residual second moment without bias; the maximum over the nodes is not claimed
to be unbiased.

## Main definitions

* `APosteriori.PaperSpec.rem_lawplugin_sample_split` — Remark C.3, the sample split.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Remark C.3, the sample split ("Fix a realisation of the training and independent pilot data.
The approximation rule and pilot statistics `s^A` are then fixed, while `Θ̂` remains random on the
evaluation space"): for independent `θ ~ Q` (the approximation rule and the pilot statistics
`s^A`) and `x ~ P` (the evaluation noise) and an integrable jointly measurable `F`, the
conditional expectation of `F(θ, x)` given `θ` is `∫ F(θ, x) dP(x)`: conditional on the realised
data, expectations are taken over the fresh evaluation trajectories. -/
def rem_lawplugin_sample_split : Prop :=
  ∀ {Θ : Type u} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    {Ξ : Type v} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (F : Θ → Ξ → ℝ), Measurable (Function.uncurry F) →
    Integrable (Function.uncurry F) (Q.prod P) →
    (Q.prod P)[Function.uncurry F | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q.prod P]
      fun p => ∫ x, F p.1 x ∂P

end APosteriori.PaperSpec
