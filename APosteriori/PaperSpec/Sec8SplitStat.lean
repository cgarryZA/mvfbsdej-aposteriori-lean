/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecStatPlugIn
import APosteriori.EnlGridDrivers

/-!
# §6.2 of the a-posteriori paper: the plug-in at a frozen law and at its statistics

Statement numbers refer to the a-posteriori paper at `aef0a71f`. The forward propagation and the
scoring of §6.2 read the coefficients at the frozen statistic path `s^A`; the clauses of §6.2 that
read them at a frozen law flow `ϱ` (`HVecCand.EpiPlug`) are the instance `ϱᵢ` with `Sᵢ(ϱᵢ) = s^A_i`.

## Main definitions

* `APosteriori.PaperSpec.sec8_split_plugin_stat` — for coefficients reading the law through
  statistics, with `σ`, `h` free of the law, the plug-in at a law flow is the statistic plug-in at
  the statistics of the flow.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec APosteriori.CoupledFBSDEJ

universe u v w

/-- §6.2, the plug-in score at the frozen statistic path ("We freeze these estimates as the
statistic path `s^A` … The same frozen path `s^A` is used both to propagate these trajectories and
to evaluate their residuals. Thus the batch estimates `Eπ^plug(s^A)`"), read against the plug-in at
a frozen law flow. On the grid drivers of the enlarged filtration, let the coefficients read the
law at the nodes through statistics `Sᵢ : P₂(H) → ℝ^q`, `S_N : P₂(ℝⁿ) → ℝ^{q_N}`,
`b(tᵢ, θ, μ) = b̃(tᵢ, θ, Sᵢ(μ))`, `f(tᵢ, θ, μ) = f̃(tᵢ, θ, Sᵢ(μ))`, `g(x, ρ) = g̃(x, S_N(ρ))`, with
`σ` and `h` not depending on the law at the nodes. Then for every candidate `Θ`, initial datum
`ξ₀`, law flow `ϱ` and terminal law `ρ`, `Eπ^plug(ϱ, ρ) = Eπ^plug(s)` at `sᵢ = Sᵢ(ϱᵢ)`,
`s_N = S_N(ρ)`. -/
def sec8_split_plugin_stat : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ (T : ℝ) (C : Coeffs ν n m d) (N : ℕ) [NeZero N] (hτ : 0 < T / N) (q qN : ℕ)
      (S : Fin N → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin q))
      (SN : P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin qN))
      (bt : ℝ → TupleH ν n m d → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin n))
      (ft : ℝ → TupleH ν n m d → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m))
      (gt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin qN) → EuclideanSpace ℝ (Fin m)),
    (∀ (i : Fin N) θ μ, C.b (gridPt T N i) θ μ = bt (gridPt T N i) θ (S i μ)) →
    (∀ (i : Fin N) θ μ, C.f (gridPt T N i) θ μ = ft (gridPt T N i) θ (S i μ)) →
    (∀ x ρ, C.g x ρ = gt x (SN ρ)) →
    (∀ (i : Fin N) θ μ μ', C.σ (gridPt T N i) θ μ = C.σ (gridPt T N i) θ μ') →
    (∀ (i : Fin N) θ μ μ', C.h (gridPt T N i) θ μ = C.h (gridPt T N i) θ μ') →
    ∀ (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)) (ϱ : Fin N → P2 (TupleH ν n m d))
      (ρ : P2 (EuclideanSpace ℝ (Fin n))),
    Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ
      = Θ.EpiStat C T bt ft gt (fun i => S i (ϱ i)) (SN ρ) (fun a ω => ξ₀ ω a)

end APosteriori.PaperSpec
