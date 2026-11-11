/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecPlugInBridge
import APosteriori.Spec.Convention31
import APosteriori.EnlGridDrivers
import APosteriori.PaperSpec.Sec4

/-!
# Appendix C of the a-posteriori paper: population versus plug-in scoring

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The universal constant
is chosen before the stochastic basis, the dimensions, the coefficients, the candidate and the law
flow; the coefficients are square integrable along the candidate at its own laws, which makes the
residuals of Definition 3.6 square integrable and `Eπ` finite.

## Main definitions

* `APosteriori.PaperSpec.prop_lawbridge` — Proposition C.1.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Proposition C.1, the population/plug-in bridge ("Let Assumption (A6) hold, fix
`Θ ∈ 𝒮_π`, and let `ϱ` be any law flow. ... Then, with a universal `C`,
`|√Eπ^plug(ϱ) − √Eπ| ≤ C L_μ (1 + T) 𝒲(ϱ)`, and consequently
`Eπ ≤ 2 Eπ^plug(ϱ) + C L_μ² (1 + T)² 𝒲(ϱ)²`, `Eπ^plug(ϱ) ≤ 2 Eπ + C L_μ² (1 + T)² 𝒲(ϱ)²`"). A
universal constant `K > 0` is chosen first; then over the paper's filtration, on the uniform grid
`τ = T / N`, for Borel coefficient maps (§2.2) with Assumption (A6) (constant `L_μ`), the three
bounds hold with `C = K` for every candidate `Θ ∈ 𝒮_π` along which the coefficients read at its
own laws are square integrable — `b`, `(σ, h)` and `f` at `(tᵢ, Θᵢ, Law Θᵢ)` for every node
`i < N`, on every coordinate, and `g(X_N, Law X_N)` — and for every initial datum `ξ₀`, interior
law flow `ϱ ⊂ P₂(H)` and terminal law `ρ ∈ P₂(ℝⁿ)`, `𝒲(ϱ)` being `Θ.lawGap ϱ ρ`. The square
integrability of the coefficients along the candidate is the finiteness of `Eπ` that the printed
square roots presuppose: it makes the residuals of Definition 3.6 square integrable, so that `Eπ`
and, by Assumption (A6), `Eπ^plug(ϱ)` are finite. -/
def prop_lawbridge : Prop :=
  ∃ K : ℝ, 0 < K ∧
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ (T Lμ : ℝ) (C : Coeffs ν n m d),
    JointBorel T C → AssumptionC1 T Lμ C →
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
    ∀ (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θ.toTuple.EvalMemLp C T → (∀ c, MemLp (Θ.toTuple.evalG C c) 2 P) →
    ∀ (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)) (ϱ : Fin N → P2 (TupleH ν n m d))
      (ρ : P2 (EuclideanSpace ℝ (Fin n))),
    |Real.sqrt (Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ)
        - Real.sqrt (Θ.Epi C T (fun a ω => ξ₀ ω a))| ≤ K * Lμ * (1 + T) * Θ.lawGap ϱ ρ ∧
    Θ.Epi C T (fun a ω => ξ₀ ω a) ≤ 2 * (Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ)
      + K * Lμ ^ 2 * (1 + T) ^ 2 * Θ.lawGap ϱ ρ ^ 2 ∧
    Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ ≤ 2 * (Θ.Epi C T (fun a ω => ξ₀ ω a))
      + K * Lμ ^ 2 * (1 + T) ^ 2 * Θ.lawGap ϱ ρ ^ 2

end APosteriori.PaperSpec
