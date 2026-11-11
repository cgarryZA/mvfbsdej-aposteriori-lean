/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.InventoryParticles

/-!
# §6.2.4 of the a-posteriori paper: the control regret of the inventory feedback

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The setting is the
particle system of §6.2.4 (`APosteriori.InventoryParticles`): `p` particles whose Brownian motions
are the coordinates of a `p`-dimensional Brownian motion and whose compensated Poisson measures of
intensity `ν` are the restrictions to the sets `{a} × E` of one Poisson random measure on
`Fin p × E` of intensity `count ⊗ ν`, the initial data `X₀ ∈ L²(𝒢₀; ℝ^p)` with `𝒢₀` independent
of the driver, on the uniform grid `τ = T / N` over the enlarged filtration. The objects are the
cost `J_{π,p}` (`costJ`, and `costJENN` valued in `[0, ∞]`), the feedback `u⋆` (`optCtrl`), the
regret `ℛ_{π,p}` (`regret`), the baseline `B_{π,p}` of an exact Euler solution `Θπ` (`baseline`),
`w_max`, `Δ_k`, `C_inv` and the particle estimator `Eπ,p` (`particleEpi`).

The hypotheses of Proposition 6.2, `Pᵢ, Πᵢ ≥ 0`, `φᵢ = 1 − τ (κ + Pᵢ / R) ∈ [0, 1]` and
`φ̄ᵢ = 1 − τ (κ + ā + Πᵢ / R) ∈ [0, 1]`, are read at every node `0 ≤ i ≤ N`, where `Pᵢ` and `Πᵢ`
are defined. Every statement also assumes `R > 0` and `Q, Q̄, Q_T, Q̄_T ≥ 0`.

## Main definitions

* `APosteriori.PaperSpec.sec8_regret_identity` — Proposition 6.2(i).
* `APosteriori.PaperSpec.sec8_particles_minimiser` — `u⋆` is the minimiser of `J_{π,p}` over
  the adapted controls.
* `APosteriori.PaperSpec.sec8_regret_bound` — Proposition 6.2(ii).
* `APosteriori.PaperSpec.sec8_regret_rate` — Proposition 6.2(iii).
* `APosteriori.PaperSpec.sec8_regret_limit`, `APosteriori.PaperSpec.sec8_regret_consequence` —
  the consequences printed after Proposition 6.2.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

universe u v w

/-- **Proposition 6.2(i).** In the particle setting of §6.2.4 on the grid `τ = T / N`, for
`R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0` and under the hypotheses of Proposition 6.2 (`Pᵢ, Πᵢ ≥ 0`,
`φᵢ, φ̄ᵢ ∈ [0, 1]` for `0 ≤ i ≤ N`), for every initial datum `X₀ ∈ L²(𝒢₀; ℝ^p)` and every
adapted, square-integrable control `u` with state `X`,
`ℛ_{π,p}(u) = 𝔼 ∑_{i<N} τ [(R + τ S_{i+1}) |ũᵢ + kᵢ X̃ᵢ|²_p + (R + τ S̄_{i+1}) |ūᵢ + k̄ᵢ X̄ᵢ|²]`. -/
def sec8_regret_identity : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ) [NeZero p]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P p (particleMarks ν p)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (c : InvData) (X₀ : Fin p → Ω → ℝ),
    0 < c.R → 0 ≤ c.Q → 0 ≤ c.Qbar → 0 ≤ c.QT → 0 ≤ c.QbarT →
    (∀ i : Fin (N + 1), 0 ≤ c.Pr (T / N) N i ∧ 0 ≤ c.Pb (T / N) N i
      ∧ 0 ≤ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R)
      ∧ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R) ≤ 1
      ∧ 0 ≤ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R)
      ∧ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R) ≤ 1) →
    (∀ a, MemLp (X₀ a) 2 P) → (∀ a, StronglyMeasurable[𝒢₀] (X₀ a)) →
    ∀ u : Fin N → Ω → Fin p → ℝ, IsAdaptedCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) u →
      IsL2Ctrl P u →
      regret (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ u = ∫ ω, ∑ i : Fin N, T / N
        * ((c.R + T / N * c.S (T / N) N i.succ) * pNormSq (fun a => empCentre (u i ω) a
            + c.gain (T / N) N i * empCentre
              (ctrlState (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ u i.castSucc ω) a)
          + (c.R + T / N * c.Sbar (T / N) N i.succ) * |empMean (u i ω) + c.gainBar (T / N) N i
            * empMean (ctrlState (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ u i.castSucc ω)|
              ^ 2) ∂P

/-- **§6.2.4, the minimiser of the discretised cost.** In the particle setting of §6.2.4 on the
grid `τ = T / N`, for `R > 0` and `Q, Q̄, Q_T, Q̄_T ≥ 0`, with `J_{π,p}` the expectation of the
nonnegative cost valued in `[0, ∞]` and every initial datum `X₀ ∈ L²(𝒢₀; ℝ^p)`: the feedback `u⋆`
is `u⋆ᵢ = −kᵢ X̃ᵢ − k̄ᵢ X̄ᵢ 𝟙` along its own state `X`, it is adapted and square integrable, it
minimises `J_{π,p}` over the adapted controls, and every adapted minimiser agrees with it almost
surely at every step. -/
def sec8_particles_minimiser : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ) [NeZero p]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P p (particleMarks ν p)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) (hτ : 0 < T / N)
    (c : InvData) (X₀ : Fin p → Ω → ℝ),
    0 < c.R → 0 ≤ c.Q → 0 ≤ c.Qbar → 0 ≤ c.QT → 0 ≤ c.QbarT →
    (∀ a, MemLp (X₀ a) 2 P) → (∀ a, StronglyMeasurable[𝒢₀] (X₀ a)) →
    (∀ i ω a, optCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ i ω a
      = -(c.gain (T / N) N i * empCentre (ctrlState (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c
          X₀ (optCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀) i.castSucc ω) a)
        - c.gainBar (T / N) N i * empMean (ctrlState (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c
          X₀ (optCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀) i.castSucc ω))
    ∧ IsAdaptedCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
      (optCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀)
    ∧ IsL2Ctrl P (optCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀)
    ∧ (∀ u : Fin N → Ω → Fin p → ℝ, IsAdaptedCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) u →
      costJENN (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀
          (optCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀)
        ≤ costJENN (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ u)
    ∧ ∀ u : Fin N → Ω → Fin p → ℝ, IsAdaptedCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) u →
      costJENN (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ u
          ≤ costJENN (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀
            (optCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀) →
        ∀ i, u i =ᵐ[P] optCtrl (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ i

/-- **Proposition 6.2(ii).** In the particle setting of §6.2.4 on the grid `τ = T / N`, for
`R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0` and under the hypotheses of Proposition 6.2 (`Pᵢ, Πᵢ ≥ 0`,
`φᵢ, φ̄ᵢ ∈ [0, 1]` for `0 ≤ i ≤ N`), for every initial datum `X₀ ∈ L²(𝒢₀; ℝ^p)`, every exact
Euler solution `Θπ` of the particle FBSDE with `X^π₀ = X₀` (which defines `B_{π,p}`) and every
candidate `Θ̂ ∈ 𝒮_π` (square integrable, adapted `Ẑ, Û`, admissible `M̂`) with `X̂₀ = X₀` whose
forward component follows the particle Euler recursion under `û = −R⁻¹ Ŷ`,
`X̂_{i+1} = X̂ᵢ + τ (−κ X̂ᵢ − ā X̄̂ᵢ 𝟙 − R⁻¹ Ŷᵢ) + ξᵢ`:
`|√ℛ_{π,p}(û) − √B_{π,p}| ≤ √(C_inv Eπ,p(Θ̂))`, `C_inv = 10 T w_max (1 + T Δ_k)² / R²`. -/
def sec8_regret_bound : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ) [NeZero p]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P p (particleMarks ν p)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (c : InvData) (X₀ : Fin p → Ω → ℝ),
    0 < c.R → 0 ≤ c.Q → 0 ≤ c.Qbar → 0 ≤ c.QT → 0 ≤ c.QbarT →
    (∀ i : Fin (N + 1), 0 ≤ c.Pr (T / N) N i ∧ 0 ≤ c.Pb (T / N) N i
      ∧ 0 ≤ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R)
      ∧ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R) ≤ 1
      ∧ 0 ≤ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R)
      ∧ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R) ≤ 1) →
    (∀ a, MemLp (X₀ a) 2 P) → (∀ a, StronglyMeasurable[𝒢₀] (X₀ a)) →
    ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p, Θπ.IsScheme →
      Θπ.Follows (particleCoeffs ν p c) T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] X₀ a) →
    ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p,
      (∀ a, Θ.X a 0 =ᵐ[P] X₀ a) →
      (∀ (i : Fin N) a, Θ.X a i.succ =ᵐ[P] fun ω => Θ.X a i.castSucc ω
        + T / N * (-(c.κ * Θ.X a i.castSucc ω) - c.abar * empMean (fun b => Θ.X b i.castSucc ω)
          - c.R⁻¹ * Θ.Y a i.castSucc ω)
        + particleNoise (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c i ω a) →
      |Real.sqrt (regret (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ (valueCtrl c Θ.Y))
          - Real.sqrt (baseline (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ Θπ)|
        ≤ Real.sqrt (c.cInv (T / N) N T
          * particleEpi (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c Θ T X₀)

/-- **Proposition 6.2(iii).** For a finite jump intensity `ν`, parameters with `R > 0` and
`Q, Q̄, Q_T, Q̄_T ≥ 0`, a horizon `T > 0` and a bound `m₂` on the second moment of the initial
data, there is a constant `C` such that on every grid `τ = T / N` satisfying the hypotheses of
Proposition 6.2 (`Pᵢ, Πᵢ ≥ 0`, `φᵢ, φ̄ᵢ ∈ [0, 1]` for `0 ≤ i ≤ N`): `Δ_k ≤ C τ`, and for every
number of particles `p ≥ 1`, every particle setting, every initial datum `X₀ ∈ L²(𝒢₀; ℝ^p)` with
`𝔼 |X₀|²_p ≤ m₂` and every exact Euler solution `Θπ` with `X^π₀ = X₀`, `B_{π,p} ≤ C τ²`. -/
def sec8_regret_rate : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (c : InvData) (T m₂ : ℝ),
    0 < T → 0 < c.R → 0 ≤ c.Q → 0 ≤ c.Qbar → 0 ≤ c.QT → 0 ≤ c.QbarT →
    ∃ C : ℝ, ∀ (N : ℕ) [NeZero N],
      (∀ i : Fin (N + 1), 0 ≤ c.Pr (T / N) N i ∧ 0 ≤ c.Pb (T / N) N i
        ∧ 0 ≤ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R)
        ∧ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R) ≤ 1
        ∧ 0 ≤ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R)
        ∧ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R) ≤ 1) →
      c.gainGap (T / N) N ≤ C * (T / N)
      ∧ ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (p : ℕ) [NeZero p]
        (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P p (particleMarks ν p)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
        (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : 0 < T / N) (X₀ : Fin p → Ω → ℝ),
        (∀ a, MemLp (X₀ a) 2 P) → (∀ a, StronglyMeasurable[𝒢₀] (X₀ a)) →
        ∫ ω, pNormSq (fun a => X₀ a ω) ∂P ≤ m₂ →
        ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p, Θπ.IsScheme →
          Θπ.Follows (particleCoeffs ν p c) T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] X₀ a) →
          baseline (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ Θπ ≤ C * (T / N) ^ 2

/-- **§6.2.4, after Proposition 6.2: the regret limit.** At a fixed grid `τ = T / N` and a fixed
number of particles `p`, in the setting and under the hypotheses of Proposition 6.2(ii), for every
exact Euler solution `Θπ` with `X^π₀ = X₀` and every sequence of candidates `Θ̂ₙ` as in
Proposition 6.2(ii): `Eπ,p(Θ̂ₙ) → 0` implies `ℛ_{π,p}(ûₙ) → B_{π,p}`, `ûₙ = −R⁻¹ Ŷₙ`. -/
def sec8_regret_limit : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ) [NeZero p]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P p (particleMarks ν p)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (c : InvData) (X₀ : Fin p → Ω → ℝ),
    0 < c.R → 0 ≤ c.Q → 0 ≤ c.Qbar → 0 ≤ c.QT → 0 ≤ c.QbarT →
    (∀ i : Fin (N + 1), 0 ≤ c.Pr (T / N) N i ∧ 0 ≤ c.Pb (T / N) N i
      ∧ 0 ≤ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R)
      ∧ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R) ≤ 1
      ∧ 0 ≤ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R)
      ∧ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R) ≤ 1) →
    (∀ a, MemLp (X₀ a) 2 P) → (∀ a, StronglyMeasurable[𝒢₀] (X₀ a)) →
    ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p, Θπ.IsScheme →
      Θπ.Follows (particleCoeffs ν p c) T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] X₀ a) →
    ∀ Θ : ℕ → HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p,
      (∀ n a, (Θ n).X a 0 =ᵐ[P] X₀ a) →
      (∀ n (i : Fin N) a, (Θ n).X a i.succ =ᵐ[P] fun ω => (Θ n).X a i.castSucc ω
        + T / N * (-(c.κ * (Θ n).X a i.castSucc ω)
          - c.abar * empMean (fun b => (Θ n).X b i.castSucc ω) - c.R⁻¹ * (Θ n).Y a i.castSucc ω)
        + particleNoise (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c i ω a) →
      Tendsto (fun n => particleEpi (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c (Θ n) T X₀)
        atTop (𝓝 0) →
      Tendsto (fun n => regret (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀
          (valueCtrl c (Θ n).Y))
        atTop (𝓝 (baseline (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ Θπ))

/-- **§6.2.4, after Proposition 6.2: the regret bound.** For a finite jump intensity `ν`,
parameters with `R > 0` and `Q, Q̄, Q_T, Q̄_T ≥ 0`, a horizon `T > 0` and a bound `m₂` on the
second moment of the initial data, there is a constant `C`, independent of `p` and of the grid,
such that on every grid `τ = T / N` satisfying the hypotheses of Proposition 6.2, for every
`p ≥ 1`, every particle setting, every initial datum `X₀ ∈ L²(𝒢₀; ℝ^p)` with `𝔼 |X₀|²_p ≤ m₂`,
every exact Euler solution `Θπ` with `X^π₀ = X₀` and every candidate `Θ̂` as in
Proposition 6.2(ii): `ℛ_{π,p}(û) ≤ C (Eπ,p(Θ̂) + τ²)`, `û = −R⁻¹ Ŷ`. -/
def sec8_regret_consequence : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (c : InvData) (T m₂ : ℝ),
    0 < T → 0 < c.R → 0 ≤ c.Q → 0 ≤ c.Qbar → 0 ≤ c.QT → 0 ≤ c.QbarT →
    ∃ C : ℝ, ∀ (N : ℕ) [NeZero N],
      (∀ i : Fin (N + 1), 0 ≤ c.Pr (T / N) N i ∧ 0 ≤ c.Pb (T / N) N i
        ∧ 0 ≤ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R)
        ∧ 1 - T / N * (c.κ + c.Pr (T / N) N i / c.R) ≤ 1
        ∧ 0 ≤ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R)
        ∧ 1 - T / N * (c.κ + c.abar + c.Pb (T / N) N i / c.R) ≤ 1) →
      ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (p : ℕ) [NeZero p]
        (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P p (particleMarks ν p)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
        (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : 0 < T / N) (X₀ : Fin p → Ω → ℝ),
        (∀ a, MemLp (X₀ a) 2 P) → (∀ a, StronglyMeasurable[𝒢₀] (X₀ a)) →
        ∫ ω, pNormSq (fun a => X₀ a ω) ∂P ≤ m₂ →
        ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p, Θπ.IsScheme →
          Θπ.Follows (particleCoeffs ν p c) T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] X₀ a) →
        ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p,
          (∀ a, Θ.X a 0 =ᵐ[P] X₀ a) →
          (∀ (i : Fin N) a, Θ.X a i.succ =ᵐ[P] fun ω => Θ.X a i.castSucc ω
            + T / N * (-(c.κ * Θ.X a i.castSucc ω)
              - c.abar * empMean (fun b => Θ.X b i.castSucc ω) - c.R⁻¹ * Θ.Y a i.castSucc ω)
            + particleNoise (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c i ω a) →
          regret (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c X₀ (valueCtrl c Θ.Y)
            ≤ C * (particleEpi (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) c Θ T X₀
              + (T / N) ^ 2)

end APosteriori.PaperSpec
