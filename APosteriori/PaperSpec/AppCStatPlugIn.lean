/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecStatPlugIn
import APosteriori.Spec.Convention31
import APosteriori.EnlGridDrivers
import APosteriori.PaperSpec.Sec4

/-!
# Appendix C of the a-posteriori paper: the statistic plug-in

Statement numbers refer to the a-posteriori paper at `aef0a71f`. The coefficients read the law at
the nodes through statistics `Sᵢ : P₂(H) → ℝ^q` and `S_N : P₂(ℝⁿ) → ℝ^{q_N}`, by maps `b̃, f̃, g̃`
Lipschitz in the statistic (`StatFactor`); the diffusion and jump coefficients do not read the
law. `Eπ^plug(s)` is `HVecCand.EpiStat` and `ε_stat(s)` is `HVecCand.statGap`.

## Main definitions

* `APosteriori.PaperSpec.cor_statbridge_own` — Corollary C.2, the own statistic path.
* `APosteriori.PaperSpec.cor_statbridge` — Corollary C.2, the square-root bound.
* `APosteriori.PaperSpec.rem_lawplugin_stat` — Remark C.3, the two-sided estimate with the
  statistic plug-in score.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Corollary C.2, the own statistic path ("Then `Eπ^plug(s) = Eπ` at the own statistic path
`s = ((Sᵢ(μ̂ᵢ))_{i<N}, S_N(Law(X̂_N)))`"). On the enlarged basis and the uniform grid `τ = T / N`,
for jointly Borel coefficients (§2.2) reading the law at the nodes through statistics
`Sᵢ : P₂(H) → ℝ^q`, `S_N : P₂(ℝⁿ) → ℝ^{q_N}` by maps `b̃, f̃, g̃` Lipschitz in the statistic with
constants `K_b, K_f, K_g` and measurable in the state, with `σ` and `h` not depending on the law
at the nodes: for every candidate `Θ ∈ 𝒮_π` and every initial datum `ξ₀`, the statistic plug-in
estimator at `sᵢ = Sᵢ(Law Θᵢ)`, `s_N = S_N(Law X_N)` is `Eπ`. -/
def cor_statbridge_own : Prop :=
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
      (gt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin qN) → EuclideanSpace ℝ (Fin m))
      (Kb Kf Kg : ℝ),
    JointBorel T C → StatFactor C T N S SN bt ft gt Kb Kf Kg →
    (∀ (i : Fin N) θ μ μ', C.σ (gridPt T N i) θ μ = C.σ (gridPt T N i) θ μ') →
    (∀ (i : Fin N) θ μ μ', C.h (gridPt T N i) θ μ = C.h (gridPt T N i) θ μ') →
    ∀ (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    Θ.EpiStat C T bt ft gt (fun i => S i (Θ.toTuple.lawFlow i)) (SN Θ.toTuple.lawTerm)
        (fun a ω => ξ₀ ω a)
      = Θ.Epi C T (fun a ω => ξ₀ ω a)

/-- Corollary C.2, the square-root bound ("Fix `Θ̂ ∈ 𝒮_π` and a deterministic statistic path
`s = ((sᵢ)_{i<N}, s_N)` … Then … `|√Eπ^plug(s) − √Eπ| ≤ (T²K_b² + T²K_f² + K_g²)^{1/2} ε_stat(s)`").
On the enlarged basis and the uniform grid `τ = T / N`, for jointly Borel coefficients (§2.2)
reading the law at the nodes through statistics `Sᵢ : P₂(H) → ℝ^q`, `S_N : P₂(ℝⁿ) → ℝ^{q_N}` by
maps `b̃, f̃, g̃` Lipschitz in the statistic, in the Euclidean norm, with constants `K_b, K_f, K_g`
and measurable in the state, with `σ` and `h` not depending on the law at the nodes: for every
candidate `Θ ∈ 𝒮_π` along which the coefficients read at its own laws are square integrable (`b`,
`(σ, h)` and `f` at every node, `g(X_N, Law X_N)`: this makes `Eπ` and `Eπ^plug(s)` finite),
every initial datum `ξ₀` and every deterministic statistic path `s = ((sᵢ)_{i<N}, s_N)`, the bound
holds with `ε_stat(s) = max(maxᵢ |sᵢ − Sᵢ(Law Θᵢ)|, |s_N − S_N(Law X_N)|)`. -/
def cor_statbridge : Prop :=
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
      (gt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin qN) → EuclideanSpace ℝ (Fin m))
      (Kb Kf Kg : ℝ),
    JointBorel T C → StatFactor C T N S SN bt ft gt Kb Kf Kg →
    (∀ (i : Fin N) θ μ μ', C.σ (gridPt T N i) θ μ = C.σ (gridPt T N i) θ μ') →
    (∀ (i : Fin N) θ μ μ', C.h (gridPt T N i) θ μ = C.h (gridPt T N i) θ μ') →
    ∀ (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θ.toTuple.EvalMemLp C T → (∀ c, MemLp (Θ.toTuple.evalG C c) 2 P) →
    ∀ (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)) (s : Fin N → EuclideanSpace ℝ (Fin q))
      (sN : EuclideanSpace ℝ (Fin qN)),
    |Real.sqrt (Θ.EpiStat C T bt ft gt s sN (fun a ω => ξ₀ ω a))
        - Real.sqrt (Θ.Epi C T (fun a ω => ξ₀ ω a))|
      ≤ Real.sqrt (T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * Θ.statGap s sN S SN

/-- Remark C.3, the two-sided estimate with the statistic plug-in score ("Set
`K_A := (T²K_b² + T²K_f² + K_g²)^{1/2} ε_stat`. Corollary C.2 gives
`√Eπ ≥ (√Eπ^plug − K_A)₊`, `√Eπ ≤ √Eπ^plug + K_A`, and efficiency `Eπ ≤ C_eff Dπ` and reliability
`Dπ ≤ C_rel Eπ` of Theorem 4.1, on grids satisfying the reliability restriction, then give
`C_eff⁻¹ (√Eπ^plug − K_A)₊² ≤ Dπ ≤ C_rel (√Eπ^plug + K_A)²`"). The constants are those of
Theorem 4.1: for every `C_eff`, `τ₀` and `C_rel` with which it holds (the body of `thm_discrete`,
with `0 < C_eff(L, T) ≤ K' (1 + T)² (1 + L)²` for `L, T ≥ 0`), the following holds. On the
enlarged basis, for `n, m ≥ 1` and `T > 0`, if the coefficients with initial datum `ξ₀` satisfy
the joint Borel measurability of §2.2 and (A1)–(A4) with constants `L, α, β₁, β₂` and coupling
matrix `G`, then for every number of steps `N ≥ 1` with `0 < τ = T / N < τ₀` at which
Convention 3.1 holds, every exact discrete solution `Θπ` with initial value `ξ₀`, all statistics
`Sᵢ, S_N` and maps `b̃, f̃, g̃` with the hypotheses of Corollary C.2 (constants `K_b, K_f, K_g`),
every candidate `Θ ∈ 𝒮_π` along which the coefficients read at its own laws are square
integrable, and every deterministic statistic path `s^A = ((s^A_i)_{i<N}, s^A_N)`: with
`K_A = (T²K_b² + T²K_f² + K_g²)^{1/2} ε_stat(s^A)`, the two square-root bounds hold and
`C_eff(L, T)⁻¹ (√Eπ^plug(s^A) − K_A)₊² ≤ Dπ ≤ C_rel (√Eπ^plug(s^A) + K_A)²`, with `C_rel` at the
data of Theorem 4.1. -/
def rem_lawplugin_stat : Prop :=
  ∀ (Ceff : ℝ → ℝ → ℝ) (K' : ℝ),
  (∀ L T : ℝ, 0 ≤ L → 0 ≤ T → 0 < Ceff L T ∧ Ceff L T ≤ K' * (1 + T) ^ 2 * (1 + L) ^ 2) →
  ∀ τ₀ Crel : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
  (∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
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
    0 < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂
    ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
      T / N < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
          (Ceff L T)⁻¹ * Θ.Epi C T (fun a ω => ξ₀ ω a) ≤ Θ.Dpi Θπ.cand
            ∧ Θ.Dpi Θπ.cand
              ≤ Crel L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ * Θ.Epi C T fun a ω => ξ₀ ω a) →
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
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
    Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
    T / N < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ →
    ∀ (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
      Θπ.IsScheme → Θπ.Follows C T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
    ∀ (q qN : ℕ) (S : Fin N → P2 (TupleH ν n m d) → EuclideanSpace ℝ (Fin q))
      (SN : P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin qN))
      (bt : ℝ → TupleH ν n m d → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin n))
      (ft : ℝ → TupleH ν n m d → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m))
      (gt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin qN) → EuclideanSpace ℝ (Fin m))
      (Kb Kf Kg : ℝ),
    StatFactor C T N S SN bt ft gt Kb Kf Kg →
    (∀ (i : Fin N) θ μ μ', C.σ (gridPt T N i) θ μ = C.σ (gridPt T N i) θ μ') →
    (∀ (i : Fin N) θ μ μ', C.h (gridPt T N i) θ μ = C.h (gridPt T N i) θ μ') →
    ∀ (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θ.toTuple.EvalMemLp C T → (∀ c, MemLp (Θ.toTuple.evalG C c) 2 P) →
    ∀ (sA : Fin N → EuclideanSpace ℝ (Fin q)) (sAN : EuclideanSpace ℝ (Fin qN)),
    (max (Real.sqrt (Θ.EpiStat C T bt ft gt sA sAN (fun a ω => ξ₀ ω a))
        - Real.sqrt (T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * Θ.statGap sA sAN S SN) 0
        ≤ Real.sqrt (Θ.Epi C T (fun a ω => ξ₀ ω a))
      ∧ Real.sqrt (Θ.Epi C T (fun a ω => ξ₀ ω a))
        ≤ Real.sqrt (Θ.EpiStat C T bt ft gt sA sAN (fun a ω => ξ₀ ω a))
          + Real.sqrt (T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * Θ.statGap sA sAN S SN)
    ∧ (Ceff L T)⁻¹ * (max (Real.sqrt (Θ.EpiStat C T bt ft gt sA sAN (fun a ω => ξ₀ ω a))
        - Real.sqrt (T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * Θ.statGap sA sAN S SN) 0) ^ 2
        ≤ Θ.Dpi Θπ.cand
    ∧ Θ.Dpi Θπ.cand ≤ Crel L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂
      * (Real.sqrt (Θ.EpiStat C T bt ft gt sA sAN (fun a ω => ξ₀ ω a))
        + Real.sqrt (T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * Θ.statGap sA sAN S SN) ^ 2

end APosteriori.PaperSpec
