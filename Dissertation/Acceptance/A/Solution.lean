/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.A.Setting
import Dissertation.WellPosedness.Spec.Assumptions
import Dissertation.WellPosedness.Spec.Bridge22
import Dissertation.WellPosedness.Spec.Bridge23
import Dissertation.WellPosedness.Existence.CoeffPredictable
import Dissertation.WellPosedness.Existence.PaperAdmissible

/-!
# The solutions of the well-posedness paper and those of the implementation

A solution of (1.1) in `ℍ²` (`PaperSpec.A.Solution`) is a solution in `ℍ²_weak` with
`𝔼 sup_{t ≤ T} |X_t|² < ∞` and `𝔼 sup_{t ≤ T} |Y_t|² < ∞`; its drift and driver integrals are
pathwise. The implementation's solutions (`PaperSolutionEnl`) also ask the drift and driver
processes to have finite energy on `[0, T]`. Under (2.3) and Assumptions 2.2–2.3 the two notions
coincide, since the coefficient processes along a tuple of `ℍ²_weak` then have finite energy
((4.2)).

## Main statements

* `Dissertation.Acceptance.A.solution_of_paperSolutionEnl`,
  `Dissertation.Acceptance.A.Solution.paperSolutionEnl` — the two directions for (1.1).
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace Dissertation.Acceptance.A

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Existence
  Dissertation.WellPosedness.Enlarged Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.Stability LevyStochCalc

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L : ℝ} {C : Coeffs ν n m d}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- For `T ≥ 0`, a solution of (1.1) in the sense of `PaperSolutionEnl` whose every path of `X`
and of `Y` has left limits on `(0, T]` is a solution in `ℍ²`. -/
theorem solution_of_paperSolutionEnl (hT : 0 ≤ T)
    (h : PaperSolutionEnl D h𝒢₀ hind₀ T C (fun i ω => ξ₀ ω i) X Y Z U γ)
    (hX : ∀ i ω, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto (fun s => X i s ω) (𝓝[<] t) (𝓝 l))
    (hY : ∀ k ω, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto (fun s => Y k s ω) (𝓝[<] t) (𝓝 l)) :
    PaperSpec.A.Solution D h𝒢₀ hind₀ T C ξ₀ X Y Z U :=
  ⟨⟨⟨γ, h.toWeakInt hT⟩, hX, hY⟩, h.X_sup, h.Y_sup⟩

/-- For `T ≥ 0` and coefficients with (2.3), the origin bounds of Assumption 2.2 and Assumption 2.3
with a constant `L`, a solution of (1.1) in `ℍ²` is a solution in the sense of `PaperSolutionEnl`
whose every path of `X` and of `Y` has left limits on `(0, T]`. -/
theorem Solution.paperSolutionEnl (hT : 0 ≤ T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (h : PaperSpec.A.Solution D h𝒢₀ hind₀ T C ξ₀ X Y Z U) :
    (∃ γ : Fin n → ℝ → Ω → E → ℝ,
        PaperSolutionEnl D h𝒢₀ hind₀ T C (fun i ω => ξ₀ ω i) X Y Z U γ)
      ∧ (∀ i ω, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto (fun s => X i s ω) (𝓝[<] t) (𝓝 l))
      ∧ ∀ k ω, ∀ t ∈ Set.Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto (fun s => Y k s ω) (𝓝[<] t) (𝓝 l) := by
  obtain ⟨⟨⟨γ, hw⟩, hXl, hYl⟩, hXs, hYs⟩ := h
  obtain ⟨γ', hadm⟩ := hw.toPaperWeakTuple.exists_paperAdmissible hT (hJ.coeffRegular _ P)
    (originValues_iff_coeffOrigin.mp horig) h23.interior.diagonalLipschitz_two_mul
  have hpw : PaperWeakSolution D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
      (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T C (fun i ω => ξ₀ ω i) X Y Z U γ :=
    { toPaperWeakTuple := hw.toPaperWeakTuple
      toPaperAdmissible := { hw.toPaperAdmissibleInt with b_sq := hadm.b_sq, f_sq := hadm.f_sq }
      fwd := hw.fwd
      bwd := hw.bwd }
  exact ⟨⟨γ, hpw.paperSolution hXs hYs⟩, hXl, hYl⟩

end Dissertation.Acceptance.A
