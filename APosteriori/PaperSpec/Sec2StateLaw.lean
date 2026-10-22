/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2
import APosteriori.PaperSpec.Sec4

/-!
# §2.2 of the a-posteriori paper: the state-law case

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. State-law dependence
is recovered by restricting the interior law argument to the law of the state, with the
Wasserstein terms taken on `P₂(ℝⁿ)`: the lifted state-law coefficients keep every hypothesis with
the same constants.

## Main definitions

* `APosteriori.PaperSpec.sec2_state_law_marginal`, `sec2_state_law_eval`,
  `sec2_state_law_transfer` — the state-law case.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §2: the X marginal is nonexpansive, takes tuple laws to state laws, and preserves origins. -/
def sec2_state_law_marginal : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ),
    (∀ μ μ' : P2 (TupleH ν n m d), w2P (margX μ) (margX μ') ≤ w2H μ μ') ∧
    (∀ Θ : Ω → TupleH ν n m d, MemLp Θ 2 P →
      margX (lawP2 P Θ) = lawP2 P (fun ω => (Θ ω).1)) ∧
    margX (P2.dirac (0 : TupleH ν n m d)) = P2.dirac 0

/-- §2.2, the state-law case: the state-law forms of the origin values of Assumption 2.2, the
joint Borel measurability, Assumption 2.3, its interior bound at a fixed time, Assumption C.1 and
the time regularity of Assumption 5.4 lift with the same constants; monotonicity is
`sec2_state_law_mono`. -/
def sec2_state_law_transfer : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (n m d : ℕ) (T L Lμ : ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)),
    0 ≤ L → 0 ≤ Lμ →
    (OriginValues T (ofStateLaw b σ h f g) ↔
      MemLp (fun t => b t 0 (P2.dirac 0)) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      MemLp (fun t => σ t 0 (P2.dirac 0)) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      MemLp (fun t => h t 0 (P2.dirac 0)) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      MemLp (fun t => f t 0 (P2.dirac 0)) 2 (volume.restrict (Set.Ioo 0 T))) ∧
    (StateLawBorel T b σ h f g → JointBorel T (ofStateLaw b σ h f g)) ∧
    (StateLawLipschitz ℱ P T L b σ h f → LipTerminal ℱ P T L g →
      Assumption23 ℱ P T L (ofStateLaw b σ h f g)) ∧
    (∀ t, StateLawLipschitzAt ℱ P t L b σ h f →
      LipInteriorAt ℱ P t L (ofStateLaw b σ h f g)) ∧
    (StateLawOffDiagonal T Lμ b σ h f → TerminalOffDiagonalLawLipschitz g Lμ →
      AssumptionC1 T Lμ (ofStateLaw b σ h f g)) ∧
    (StateLawTimeRegular T b σ h f → CoeffTimeRegular T (ofStateLaw b σ h f g))

/-- §2.2, the state-law case is the restriction of the interior law argument to the law of the
state: the lifted coefficients `ofStateLaw b σ h f g`, read along a square-integrable tuple `Θ`
at its law, are the state-law coefficients read at the law of its state `X`, and the terminal
datum is the state-law one. -/
def sec2_state_law_eval : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (Θ : Ω → TupleH ν n m d), MemLp Θ 2 P →
    ∀ (t : ℝ) (θ : TupleH ν n m d),
      (ofStateLaw b σ h f g).b t θ (lawP2 P Θ) = b t θ (lawP2 P fun ω => (Θ ω).1)
      ∧ (ofStateLaw b σ h f g).σ t θ (lawP2 P Θ) = σ t θ (lawP2 P fun ω => (Θ ω).1)
      ∧ (ofStateLaw b σ h f g).h t θ (lawP2 P Θ) = h t θ (lawP2 P fun ω => (Θ ω).1)
      ∧ (ofStateLaw b σ h f g).f t θ (lawP2 P Θ) = f t θ (lawP2 P fun ω => (Θ ω).1)
      ∧ (ofStateLaw b σ h f g).g = g

end APosteriori.PaperSpec
