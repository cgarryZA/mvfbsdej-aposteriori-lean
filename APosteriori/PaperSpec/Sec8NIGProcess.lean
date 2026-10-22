/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8NIG
import LevyStochCalc.Poisson.CompensatedProfile
import APosteriori.PaperSpec.Sec4

/-!
# §6.1.6 of the a-posteriori paper: the NIG jump process

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. The compensated
integral of a NIG mark profile over a step: the `L²` convergence of its symmetric cutoffs, its mean
and variance, its law, which is that of the variance-mixture sampler, and the independence of
disjoint mark types. The σ-finiteness of the intensity, needed to form the Poisson random measure,
is part of the conclusion.

## Main definitions

* `APosteriori.PaperSpec.sec8_nig_process` — one NIG type.
* `APosteriori.PaperSpec.sec8_nig_independent_types` — disjoint types are independent.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- A single NIG type: compensated cutoff convergence, zero mean, correct variance,
and equality in law with the variance-mixture sampler. -/
def sec8_nig_process : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ →
    ∃ hν : SigmaFinite (nigMeasure α δ),
    letI := hν
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{u,0,w} P (nigMeasure α δ))
      (a b : ℝ), 0 ≤ a → a < b →
    let J := LevyStochCalc.Poisson.compensatedProfile N (fun e : ℝ => e) a b
    MemLp J 2 P ∧ (∫ ω, J ω ∂P) = 0 ∧ (∫ ω, (J ω)^2 ∂P) = (b-a)*δ/α ∧
    Tendsto (fun η => ∫⁻ ω, ‖LevyStochCalc.Poisson.compensatedProfile N
      (fun e : ℝ => if η < |e| then e else 0) a b ω - J ω‖ₑ ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) ∧
    P.map J = ((nigMixMeasure α (δ*(b-a))).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => Real.sqrt p.1 * p.2)

/-- The joint cell law across disjoint mark types is the product of the one-type laws. -/
def sec8_nig_independent_types : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ → ∀ J : ℕ,
    let ν := (Measure.count : Measure (Fin J)).prod (nigMeasure α δ)
    ∃ hν : SigmaFinite ν,
    letI := hν
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{u,0,w} P ν) (a b : ℝ),
    0 ≤ a → a < b →
    let L := fun j : Fin J => LevyStochCalc.Poisson.compensatedProfile N
      (fun p : Fin J × ℝ => if p.1 = j then p.2 else 0) a b
    iIndepFun L P ∧ ∀ j,
      P.map (L j) = ((nigMixMeasure α (δ*(b-a))).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => Real.sqrt p.1 * p.2)

end APosteriori.PaperSpec
