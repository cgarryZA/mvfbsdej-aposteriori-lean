/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.A.Setting
import Dissertation.Aposteriori.DiscgapAux
import Dissertation.Aposteriori.Spec.Remark32
import Dissertation.PaperSpec.B.Sec4

/-!
# Lemma B.1: both freezing estimates

The auxiliary is constructed from the sampled coefficients by equation (7.1). Its defining
recursion is used, not a hypothesis containing the desired error bound. Constants are uniform
in N; no estimate on the coefficient-freezing defects is assumed.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace Dissertation.PaperSpec.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.Enlarged Dissertation.Aposteriori
  Dissertation.Aposteriori.Spec Dissertation.CoupledFBSDEJ Dissertation.Law

universe u v w

/-- Lemma B.1: the integrated coefficient-freezing sum and the sampled-to-auxiliary gap. -/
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
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → CoeffTimeRegular T C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ)
      (γ : Fin n → ℝ → Ω → E → ℝ)
      (h : SolutionSEnl D h𝒢₀ hind₀ T C (fun a ω => ξ₀ ω a) X Y Z U γ),
    K L T (freezeMoment P ν T X Y Z U) < ⊤ ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      freezeSum (enlJoint 𝒢₀ D h𝒢₀) P ν T N C X Y Z U
        ≤ K L T (freezeMoment P ν T X Y Z U) *
          (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) ∧
      ∃ hnodes : ∀ i < N,
        DiagonalLipschitzHAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt T N i) L C,
        ENNReal.ofReal ((sampledCand h hτ).Dpi (auxSampled h hτ hJ hnodes))
          ≤ K L T (freezeMoment P ν T X Y Z U) *
            (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)

end Dissertation.PaperSpec.B
