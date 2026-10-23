/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Preamble
import APosteriori.PaperSpec.Sec4

/-!
# The continuous solutions of §2 and the exact discrete solutions of (3.1)–(3.2)

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. A continuous solution
of (1.1) lies in the class `𝒮 = S² × S² × ℍ²_W × ℍ²_N` of §2.2: `sup_t E|X_t|²` and `sup_t E|Y_t|²`
are finite and the integrands `Z`, `U` are predictable with finite energy. This is weaker than the
class of the well-posedness paper, which bounds the expected path supremum. The representative of
the jump coefficient is existential. An exact discrete solution satisfies the Euler scheme
(3.1)–(3.2) of §3 with its initial and terminal conditions.

## Main definitions

* `APosteriori.PaperSpec.ContinuousSolution` — a solution of (1.1) in `𝒮`.
* `APosteriori.PaperSpec.DiscreteSolution` — an exact discrete solution.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori
    APosteriori.CoupledFBSDEJ

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Equation (1.1) in the class `𝒮` of §2.2, on the independent initial enlargement. -/
def ContinuousSolution (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    (T : ℝ) (C : Coeffs ν n m d) (ξ₀ : Ω → EuclideanSpace ℝ (Fin n))
    (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) : Prop :=
  ∃ γ : Fin n → ℝ → Ω → E → ℝ,
    APosteriori.SolutionSEnl D h𝒢₀ hind₀ T C (fun i ω => ξ₀ ω i) X Y Z U γ

/-- The exact Euler equations (3.1)–(3.2) with their initial and terminal boundary conditions.
The initial equality is explicit: IsScheme and Follows alone do not fix the initial datum. -/
def DiscreteSolution (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (C : Coeffs ν n m d) (ξ₀ : Ω → EuclideanSpace ℝ (Fin n))
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) : Prop :=
  Θ.IsScheme ∧ Θ.Follows C T ∧ ∀ a, (Θ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a

end APosteriori.PaperSpec
