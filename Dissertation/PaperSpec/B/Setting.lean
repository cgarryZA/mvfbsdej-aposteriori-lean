/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.Preamble
import Dissertation.PaperSpec.B.Sec4

/-!
# Paper B's continuous solution class

Paper B (ef0fbc02, §2) uses sup_t E|X_t|² and sup_t E|Y_t|², with predictable
finite-energy Z and U. This definition retains that class, rather than strengthening
the hypotheses to the expected path supremum used in Paper A's class H.
The jump coefficient representative is existential, and is not additional input data.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.PaperSpec.B

open Dissertation.WellPosedness.System Dissertation.Aposteriori Dissertation.CoupledFBSDEJ

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Equation (1.1) in the class S of Paper B, on the independent initial enlargement. -/
def ContinuousSolution (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    (T : ℝ) (C : Coeffs ν n m d) (ξ₀ : Ω → EuclideanSpace ℝ (Fin n))
    (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) : Prop :=
  ∃ γ : Fin n → ℝ → Ω → E → ℝ,
    Dissertation.Aposteriori.SolutionSEnl D h𝒢₀ hind₀ T C (fun i ω => ξ₀ ω i) X Y Z U γ

/-- The exact Euler equations with their initial and terminal boundary conditions.
The initial equality is explicit: IsScheme and Follows alone do not fix the initial datum. -/
def DiscreteSolution (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (C : Coeffs ν n m d) (ξ₀ : Ω → EuclideanSpace ℝ (Fin n))
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) : Prop :=
  Θ.IsScheme ∧ Θ.Follows C T ∧ ∀ a, (Θ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a

end Dissertation.PaperSpec.B
