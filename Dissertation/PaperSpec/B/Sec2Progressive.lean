/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec2
import Dissertation.WellPosedness.Existence.CoeffBorel
import Dissertation.WellPosedness.Existence.CoeffBorelW2
import Dissertation.PaperSpec.B.Sec4

/-!
# Measurability of coefficient evaluations

The continuous coefficients are deterministic Borel maps; progressively measurable inputs and
Borel law flows yield progressive coefficient processes. Jump evaluation uses the predictable
tuple and the predictable σ-field.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace Dissertation.PaperSpec.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.Enlarged Dissertation.Aposteriori
  Dissertation.Aposteriori.Spec Dissertation.CoupledFBSDEJ Dissertation.Law

universe u v w

/-- §2: Borel coefficient maps send progressive tuples to progressive b, σ and f processes. -/
def sec2_progressive : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (n m d : ℕ) (T : ℝ) (C : Coeffs ν n m d),
    JointBorel T C → Dissertation.WellPosedness.Existence.CoeffRegular ℱ P T C

/-- §2: the L²-valued jump coefficient evaluated at a predictable tuple and Borel
law flow is predictable on the horizon. -/
def sec2_predictable_jump : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (T : ℝ) (C : Coeffs ν n m d)
    (Θ : Ω → ℝ → TupleH ν n m d) (ρ : ℝ → TupleP2WH ν n m d),
    JointBorel T C → LevyStochCalc.Probability.Predictable ℱ Θ → Measurable ρ →
    LevyStochCalc.Probability.Predictable ℱ (fun ω s =>
      (Set.Icc (0 : ℝ) T).indicator (fun t => C.h t (Θ ω t) (ρ t).toP2) s)

end Dissertation.PaperSpec.B
