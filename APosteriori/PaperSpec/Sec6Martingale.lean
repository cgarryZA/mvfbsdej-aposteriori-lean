/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec6

/-!
# §5 of the a-posteriori paper: the discrete orthogonal martingale vanishes

Statement and equation numbers refer to the a-posteriori paper at `0f005307`. The sentence after
Proposition 5.5 says that the term `E|M^π_N|²` of its bound vanishes as `τ → 0`; the statement
below carries the hypotheses of Proposition 5.5, which contain those of Lemma 5.3 and
Assumption 5.4.

## Main definitions

* `APosteriori.PaperSpec.sec6_discrete_martingale_vanishes` — `E|M^π_N|² → 0` as
  `τ = T / N → 0`, uniformly over the exact discrete solutions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §5, after Proposition 5.5 ("The term `E|M^π_N|²` records the discrete orthogonal martingale,
which has no continuous counterpart on the standing Brownian–Poisson basis and vanishes as
`τ → 0`"). Under the hypotheses of Proposition 5.5 (Assumptions 2.2, 2.5 and 5.4, the joint Borel
measurability of §2.2, a coupling of full rank, the standing basis and a continuous solution
`(X, Y, Z, U)` with initial datum `ξ₀`), the terminal energy `E|M^π_N|²` of the orthogonal
martingale of the exact discrete solution vanishes as `τ = T / N → 0`, uniformly over the exact
discrete solutions: for every `ε > 0` there is `N₀` such that `E|M^π_N|² ≤ ε` for every `N ≥ N₀`
and every exact discrete solution on the grid `τ = T / N` following the coefficients from `ξ₀`.
`E|·|²` is the sum over the backward coordinates. -/
def sec6_discrete_martingale_vanishes : Prop :=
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
    CoeffTimeRegular T C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), N₀ ≤ N →
    ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
    Θπ.IsScheme → Θπ.Follows C T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
    ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P ≤ ε

end APosteriori.PaperSpec
