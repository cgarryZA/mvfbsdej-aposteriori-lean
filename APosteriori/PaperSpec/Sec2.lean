/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.PaperSpec.Sec2
import MVFBSDEJ.PaperSpec.Sec2Basics
import MVFBSDEJ.PaperSpec.Sec3
import APosteriori.StateLawTransfer
import MVFBSDEJ.WellPosedness.System.LawFlow
import APosteriori.PaperSpec.Sec4
import APosteriori.PaperSpec.Setting

/-!
# Section 2 of the a-posteriori paper: the setting and the laws

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The coupling bounds
and the predictable representation property reuse the statements of the well-posedness paper in
`MVFBSDEJ.PaperSpec`; continuous well-posedness is stated in the class `𝒮` of
`APosteriori.PaperSpec.ContinuousSolution`. The statements on law flows include their invariance
under a change of representatives.

## Main definitions

* `APosteriori.PaperSpec.lem_law` — Lemma 2.6.
* `APosteriori.PaperSpec.sec2_prp_enlargement` — §2.1, separability and the predictable
  representation property on the independent initial enlargement.
* `APosteriori.PaperSpec.sec2_reps_flows`, `sec2_reps_invariant` — §2.1, the law flows and the
  representatives.
* `APosteriori.PaperSpec.sec2_single_null_set` — §2.3, one exceptional set of times for all
  diagonal inputs.
* `APosteriori.PaperSpec.sec6_continuous_wellposed` — the preamble of §5, existence and
  uniqueness of the continuous solution.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Lemma 2.6, both the tuple and terminal synchronous-coupling bounds. -/
def lem_law : Prop :=
  MVFBSDEJ.PaperSpec.eq_coupling.{u, v} ∧ MVFBSDEJ.PaperSpec.eq_couplingT.{u}

/-- §2: separability and PRP on the independent initial enlargement. -/
def sec2_prp_enlargement : Prop :=
  MVFBSDEJ.PaperSpec.sec2_separable.{v} ∧ MVFBSDEJ.PaperSpec.sec2_prp.{u, v, w}

/-- §2.1, the predictable representation property for every `d`, the pure-jump case `d = 0`
included ("The resulting filtration retains the Brownian–Poisson predictable representation
property", for the `d`-dimensional Brownian motion of §2.1, whose range is not printed): for
`T > 0`, every square-integrable martingale of the enlarged filtration is represented on `[0, T]` by
a predictable square-integrable pair `(Z, U)`, and any two representing pairs agree up to null
sets. -/
def sec2_prp_every_d : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] (ν : Measure E) [SigmaFinite ν]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P), ∀ T : ℝ, 0 < T →
    ∀ M : ℝ → Ω → ℝ, Martingale M (enlJoint 𝒢₀ D h𝒢₀) P → (∀ t, MemLp (M t) 2 P) →
      (∃ (Z : ℝ → Ω → Fin d → ℝ) (U : ℝ → Ω → E → ℝ),
        MVFBSDEJ.PaperSpec.RepresentsMart D h𝒢₀ hind₀ T M Z U)
      ∧ ∀ (Z Z' : ℝ → Ω → Fin d → ℝ) (U U' : ℝ → Ω → E → ℝ),
        MVFBSDEJ.PaperSpec.RepresentsMart D h𝒢₀ hind₀ T M Z U →
        MVFBSDEJ.PaperSpec.RepresentsMart D h𝒢₀ hind₀ T M Z' U' →
        (∀ j, LevyStochCalc.Brownian.Ito.energy P T (fun ω s => Z s ω j - Z' s ω j) = 0)
          ∧ LevyStochCalc.Poisson.Compensated.markedEnergy P ν T
              (fun ω s e => U s ω e - U' s ω e) = 0

/-- The preamble of §5, existence and uniqueness of the continuous comparator ("Under
Assumptions 2.2–2.5 the continuous system (1.1) admits a unique solution `Θ ∈ 𝒮` [CWP,
Theorems 3.3 and 3.5]"). On the standing basis with the initial σ-algebra `𝒢₀`, for `n, m ≥ 1`,
`d ≥ 1`, `T > 0` and coefficients `C` that are jointly Borel and satisfy Assumptions 2.2, 2.3 and
2.5 with `G` of full rank (Assumption 2.4), the system has a solution in the class `𝒮`
(`ContinuousSolution`), and any two solutions have indistinguishable `X` and `Y` on `[0, T]` and
`Z`, `U` whose differences have zero energy. The statement assumes `d ≥ 1`, the range of
Theorems 3.3 and 3.5 of the companion paper that the sentence cites. -/
def sec6_continuous_wellposed : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    0 < d →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    (∃ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U) ∧
    ∀ (X₁ X₂ : Fin n → ℝ → Ω → ℝ) (Y₁ Y₂ : Fin m → ℝ → Ω → ℝ)
      (Z₁ Z₂ : Fin m → ℝ → Ω → Fin d → ℝ) (U₁ U₂ : Fin m → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X₁ Y₁ Z₁ U₁ →
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X₂ Y₂ Z₂ U₂ →
      (∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, X₁ i t ω = X₂ i t ω) ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y₁ k t ω = Y₂ k t ω) ∧
      (∀ k j, LevyStochCalc.Brownian.Ito.energy P T
        (fun ω s => Z₁ k s ω j - Z₂ k s ω j) = 0) ∧
      (∀ k, LevyStochCalc.Poisson.Compensated.markedEnergy P ν T
        (fun ω s e => U₁ k s ω e - U₂ k s ω e) = 0)

/-- The preamble of §5 for every `d`, the pure-jump case `d = 0` included ("Under Assumptions
2.2–2.5 the continuous system (1.1) admits a unique solution `Θ ∈ 𝒮`", for the `d`-dimensional
Brownian motion of §2.1, whose range is not printed): `sec6_continuous_wellposed` without the
hypothesis `d ≥ 1`. -/
def sec6_continuous_wellposed_every_d : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    (∃ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U) ∧
    ∀ (X₁ X₂ : Fin n → ℝ → Ω → ℝ) (Y₁ Y₂ : Fin m → ℝ → Ω → ℝ)
      (Z₁ Z₂ : Fin m → ℝ → Ω → Fin d → ℝ) (U₁ U₂ : Fin m → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X₁ Y₁ Z₁ U₁ →
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X₂ Y₂ Z₂ U₂ →
      (∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, X₁ i t ω = X₂ i t ω) ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y₁ k t ω = Y₂ k t ω) ∧
      (∀ k j, LevyStochCalc.Brownian.Ito.energy P T
        (fun ω s => Z₁ k s ω j - Z₂ k s ω j) = 0) ∧
      (∀ k, LevyStochCalc.Poisson.Compensated.markedEnergy P ν T
        (fun ω s e => U₁ k s ω e - U₂ k s ω e) = 0)

/-- §2: the canonical Borel law flows represent both tuples and agree almost everywhere. -/
def sec2_reps_flows : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (T : ℝ) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    CadlagPredTuple ℱ P ν T X Y Z U →
    Measurable (fun s => (lawP2 P (tupleAt ν X Y Z U s)).toP2WH) ∧
    Measurable (fun s => (lawP2 P (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s)).toP2WH) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      (lawP2 P (tupleAt ν X Y Z U s)).law = P.map (tupleAt ν X Y Z U s) ∧
      (lawP2 P (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s)).law =
        P.map (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s) ∧
      lawP2 P (tupleAt ν X Y Z U s) =
        lawP2 P (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s))

/-- §2: changes of predictable representatives and of the Borel law versions do not
change coefficient evaluations in product measure. Arbitrary X,Y also cover their left limits. -/
def sec2_reps_invariant : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (T : ℝ)
    (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z Z' : Fin m → ℝ → Ω → Fin d → ℝ) (U U' : Fin m → ℝ → Ω → E → ℝ)
    (ρ ρ' : ℝ → P2 (TupleH ν n m d)) {W : Type w}
    (ψ : ℝ → TupleH ν n m d → P2 (TupleH ν n m d) → W),
    (∀ k j, ∀ᵐ p ∂(LevyStochCalc.Brownian.Ito.energyMeasure P T),
      Z k p.2 p.1 j = Z' k p.2 p.1 j) →
    (∀ k, ∀ᵐ q ∂(LevyStochCalc.Poisson.Compensated.markedEnergyMeasure P ν T),
      U k q.2.1 q.1 q.2.2 = U' k q.2.1 q.1 q.2.2) →
    (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      (ρ s).law = P.map (tupleAt ν X Y Z U s)) →
    (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      (ρ' s).law = P.map (tupleAt ν X Y Z' U' s)) →
    (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ρ s = ρ' s) ∧
    ∀ᵐ p ∂(LevyStochCalc.Brownian.Ito.energyMeasure P T),
      ψ p.2 (tupleAt ν X Y Z U p.2 p.1) (ρ p.2) =
        ψ p.2 (tupleAt ν X Y Z' U' p.2 p.1) (ρ' p.2)

/-- §2: the a.e. structural bounds have one exceptional set for all diagonal inputs.
This explicitly retains the order `a.e. t, ∀ inputs` in Assumptions 2.3 and 2.5. -/
def sec2_single_null_set : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (T L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (C : Coeffs ν n m d), Assumption23 ℱ P T L C → Assumption25 ℱ P T G α β₁ β₂ C →
    ∃ S : Set ℝ, MeasurableSet S ∧ volume S = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, t ∉ S → LipInteriorAt ℱ P t L C ∧ Mono27At ℱ P t G β₁ β₂ C

end APosteriori.PaperSpec
