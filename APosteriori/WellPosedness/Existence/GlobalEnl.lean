/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Existence.TerminalRepEnl
import MVFBSDEJ.WellPosedness.Existence.PaperSolution
import MVFBSDEJ.WellPosedness.Enlarged.CrossWitness
import MVFBSDEJ.WellPosedness.Existence.GlobalEnl
import APosteriori.WellPosedness.System.Tuple
import APosteriori.WellPosedness.Stability.Sub
import APosteriori.WellPosedness.Stability.ForcingYoung
import APosteriori.Law.Triangle

/-!
# Theorem 3.5 over the initially enlarged filtration: further results

Results on the objects of `MVFBSDEJ.WellPosedness.Existence.GlobalEnl` that this paper uses.

## Main statements

* `Existence.exists_paperSolutionEnl_and_uniqueness` — theorem 3.5 for solutions in the sense of the
  paper, over the initially enlarged filtration.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.Existence
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.Existence APosteriori.WellPosedness.Existence

open MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
    APosteriori.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc
            LevyStochCalc.BSDEJ.Solves

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

variable {T L cG α β₁ β₂ : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ}

/-- **Theorem 3.5 for solutions in the sense of the paper, over the initially enlarged
filtration.** For `d > 0`, under the hypotheses of `exists_paperSolution_and_uniqueness` on the
coefficients and on the initial datum, the system (1.1) with initial datum `ξ₀` has a solution in
the sense of the paper over `enlJoint 𝒢₀ D h𝒢₀`, and any two such solutions coincide: `X¹, X²`
and `Y¹, Y²` are indistinguishable on `[0, T]`, and `𝔼 ∫_0^T |Z¹ − Z²|²_F = 0`,
`𝔼 ∫_0^T ‖U¹ − U²‖²_{L²(ν)} = 0`, coordinatewise. -/
theorem exists_paperSolutionEnl_and_uniqueness
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hd : 0 < d) (hT : 0 < T)
    (hmeas : CoeffBorelW2 T C) (horig : CoeffOrigin T C)
    (hL : DiagonalLipschitzH (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (hLT : TerminalLipschitz (enlJoint 𝒢₀ D h𝒢₀) P T L C.g)
    (hg : ∀ ρ, Measurable fun x => C.g x ρ) (hG : G.rank = min m n)
    (hconst : Constants n m α β₁ β₂) (hM : DiagonalMonotone (enlJoint 𝒢₀ D h𝒢₀) P T G β₁ β₂ C)
    (hMT : TerminalMonotone (enlJoint 𝒢₀ D h𝒢₀) P T G α C.g) (hξ : ∀ i, MemLp (ξ₀ i) 2 P)
    (hξm : ∀ i, Measurable[enlJoint 𝒢₀ D h𝒢₀ 0] (ξ₀ i)) :
    (∃ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ) (Z : Fin m → ℝ → Ω → Fin d → ℝ)
      (U : Fin m → ℝ → Ω → E → ℝ) (γ : Fin n → ℝ → Ω → E → ℝ),
      PaperSolutionEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ)
    ∧ ∀ (X₁ X₂ : Fin n → ℝ → Ω → ℝ) (Y₁ Y₂ : Fin m → ℝ → Ω → ℝ)
      (Z₁ Z₂ : Fin m → ℝ → Ω → Fin d → ℝ) (U₁ U₂ : Fin m → ℝ → Ω → E → ℝ)
      (γ₁ γ₂ : Fin n → ℝ → Ω → E → ℝ),
      PaperSolutionEnl D h𝒢₀ hind₀ T C ξ₀ X₁ Y₁ Z₁ U₁ γ₁ →
      PaperSolutionEnl D h𝒢₀ hind₀ T C ξ₀ X₂ Y₂ Z₂ U₂ γ₂ →
      (∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, X₁ i t ω = X₂ i t ω)
        ∧ (∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y₁ k t ω = Y₂ k t ω)
        ∧ (∀ k j, Brownian.Ito.energy P T (fun ω s => Z₁ k s ω j - Z₂ k s ω j) = 0)
        ∧ (∀ k, Poisson.Compensated.markedEnergy P ν T
            (fun ω s e => U₁ k s ω e - U₂ k s ω e) = 0) :=
  exists_paperSolution_and_uniqueness (crossWitnessEnl D h𝒢₀ hind₀) (hF0_enlJoint D h𝒢₀)
    (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0)
    (hasTerminalRep_enlJoint D h𝒢₀ hind₀ hd hT) hT hmeas horig hL hLT hg hG hconst hM hMT hξ hξm

end APosteriori.WellPosedness.Existence
