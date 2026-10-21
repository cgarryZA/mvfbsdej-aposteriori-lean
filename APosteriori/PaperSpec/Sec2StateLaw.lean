/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec2
import MVFBSDEJ.PaperSpec.Sec2Remarks
import APosteriori.PaperSpec.Sec4

/-!
# §2.3 of the a-posteriori paper: the state-law case and the additive-jump branch

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. The state-law case
restricts the interior law argument to the law of the state, and the lifted state-law coefficients
keep every hypothesis with the same constants. The additive-jump sentence after Assumption 2.5 ("On
the β₁ > 0 branch, h must be U-dissipative. Models with additive jump coefficients h = h(t, x, e)
therefore use the G-injective branch") cites Remark 2.10 of the well-posedness paper and is read as
that remark states it, for a nonzero intensity `ν`; at `ν = 0` there is no jump coefficient to
constrain.

## Main definitions

* `APosteriori.PaperSpec.sec2_state_law_marginal`, `sec2_state_law_eval`,
  `sec2_state_law_transfer` — the state-law case.
* `APosteriori.PaperSpec.sec2_additive_branch`, `sec2_nojump_pairing` — the additive-jump branch
  and the case without jumps.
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

/-- §2: state-law assumptions lift with the same constants, including the grid nodes,
scoring and time regularity. Monotonicity is the same pairing after the marginal identity. -/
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

/-- §2, the additive-jump branch, for a nonzero intensity: on the `β₁ > 0` branch `h` is
`U`-dissipative, and a jump coefficient depending on `t` and `x` only forces `β₁ = 0`, `m ≥ n` and
`α, β₂ > 0` (Remark 2.10 of the well-posedness paper, which the sentence cites). -/
def sec2_additive_branch : Prop := MVFBSDEJ.PaperSpec.rem_beta1_dich.{u,v,w}

/-- §2: at zero jump intensity the fibre collapses, so the jump pairing vanishes. -/
def sec2_nojump_pairing : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (n m d : ℕ)
    (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs (0 : Measure E) n m d)
    (t : ℝ) (θ θ' : TupleH (0 : Measure E) n m d)
    (μ μ' : P2 (TupleH (0 : Measure E) n m d)),
    pairing27 G C t θ θ' μ μ' =
      inner ℝ (C.b t θ μ - C.b t θ' μ') (GX Gᵀ (θ.2.1 - θ'.2.1)) +
      inner ℝ (C.σ t θ μ - C.σ t θ' μ') (GZ Gᵀ (θ.2.2.1 - θ'.2.2.1)) +
      inner ℝ (-(C.f t θ μ - C.f t θ' μ')) (GX G (θ.1 - θ'.1))

/-- §2.3, the state-law case is the restriction of the interior law argument to the law of the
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
