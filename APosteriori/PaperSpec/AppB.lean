/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.PaperSpec.Setting
import APosteriori.DiscgapAux
import APosteriori.Spec.Remark32
import APosteriori.PaperSpec.Sec4

/-!
# Appendix B of the a-posteriori paper: the freezing error

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. The auxiliary tuple is
constructed from the sampled coefficients by the recursion (5.4); it is a candidate when the
coefficients along the grid sampling are square integrable, which the statement asserts. The
constants are uniform in `N`.

## Main definitions

* `APosteriori.PaperSpec.lem_freezing_error` — Lemma B.1: the coefficient-freezing sum (B.2) and
  the gap (B.3) between the sampled and the auxiliary tuples.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Lemma B.1: under Assumptions 2.2–2.3, for a solution in `𝒮` and a step `τ` with
`ω(τ) < ∞`, the integrated coefficient-freezing sum and the sampled-to-auxiliary gap. -/
def lem_freezing_error : Prop :=
  ∃ K : ℝ → ℝ → ℝ≥0∞ → ℝ≥0∞,
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L : ℝ) (C : Coeffs ν n m d) (ξ₀ : Ω → EuclideanSpace ℝ (Fin n))
      (hJ : JointBorel T C),
    Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ)
      (γ : Fin n → ℝ → Ω → E → ℝ)
      (h : SolutionSEnl D h𝒢₀ hind₀ T C (fun a ω => ξ₀ ω a) X Y Z U γ),
    K L T (freezeMoment P ν T X Y Z U) < ⊤ ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), timeModulus T C (T / N) < ⊤ →
      freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U
        ≤ K L T (freezeMoment P ν T X Y Z U) *
          (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) ∧
      ∃ hI : (sampledCand h hτ).toTuple.EvalMemLp C T,
        ENNReal.ofReal ((sampledCand h hτ).Dpi (auxSampled h hτ hJ hI))
          ≤ K L T (freezeMoment P ν T X Y Z U) *
            (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)

end APosteriori.PaperSpec
