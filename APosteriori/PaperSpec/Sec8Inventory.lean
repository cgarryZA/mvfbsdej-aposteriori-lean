/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.BenchmarkInventory
import APosteriori.EnlGridDrivers
import MVFBSDEJ.PaperSpec.Setting
import APosteriori.WellPosedness.Spec.Bridge25
import APosteriori.WellPosedness.Existence.GlobalEnl

/-!
# §6.2.4 of the a-posteriori paper: the exact discrete reference of the inventory benchmark

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The standing setting
is that of `APosteriori.PaperSpec.rem_exact_effectivity`. The inventory benchmark of §6.2.4 is
the Hamiltonian system, coordinate by coordinate on `ℝⁿ`,

`b = −κ X − ā m − R⁻¹ Y`, `σ = σ₀`, `h = h₀`, `f = −κ Y − ā 𝔼Y + Q (X − m) + Q̄ m`,
`g = Q_T (X − m) + Q̄_T m`, `m = 𝔼X`,

(`inventoryCoeffs`; the paper's benchmark is `n = d = 1`).

## Main definitions

* `APosteriori.PaperSpec.sec8_inventory_reference` — the exact discrete reference: the two
  backward recursions are well defined, and every exact discrete solution has the printed mean,
  backward state, integrands and martingale.
* `APosteriori.PaperSpec.sec8_inventory_wellposed` — on the same grids the scheme has exactly
  one exact discrete solution for each initial datum.
* `APosteriori.PaperSpec.sec8_inventory_continuous` — the continuous exact solution: the two
  scalar Riccati equations have solutions on `[0, T]`, and with any such solutions every solution
  of the inventory system has the printed backward state and integrands.
* `APosteriori.PaperSpec.sec8_inventory_continuous_wellposed` — the continuous inventory
  system has exactly one solution for each initial datum.

The continuous statements use the solution notion `MVFBSDEJ.PaperSpec.Solution` of the
well-posedness paper, whose existence and uniqueness the a-posteriori paper takes as its standing
setting.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u v w

/-- §6.2.4, the exact discrete reference of the inventory benchmark. On the uniform grid
`τ = T / N`, for `R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0` and a grid with `1 + κτ > 0` and
`1 + (κ + ā)τ > 0` (every grid when `κ, κ + ā ≥ 0`, the grids with `τ < 1/|κ|`, `τ < 1/|κ + ā|`
otherwise), let `Pᵢ`, `Πᵢ` satisfy the printed backward recursions `P_N = Q_T`,
`Pᵢ = ((1 − κτ) P_{i+1} + τ Q) / (1 + κτ + τ P_{i+1} / R)`, `Π_N = Q̄_T`,
`Πᵢ = ((1 − (κ + ā)τ) Π_{i+1} + τ Q̄) / (1 + (κ + ā)τ + τ Π_{i+1} / R)`, and let `Θ` be an exact
discrete solution of the inventory benchmark, with `mᵢ` the forward mean recursion
`m_{i+1} = mᵢ (1 − τ (κ + ā + Πᵢ / R))` from `m₀ = 𝔼X₀`, coordinatewise. Then the denominators of
both recursions are positive, and on every coordinate `c`: `𝔼Xₖ = mₖ`,
`Yₖ = Pₖ (Xₖ − mₖ) + Πₖ mₖ` almost surely, `Zᵢ = P_{i+1} σ₀` and `Uᵢ(e) = P_{i+1} h₀(e)` for
`ν`-almost every mark (the integrand of the coordinate `c` being the row `c` of `σ₀` and the
coordinate `c` of `h₀`), and `Mₖ = 0` almost surely. -/
def sec8_inventory_reference : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n : ℕ} (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (Pr Pb : Fin (N + 1) → ℝ)
    (m : Fin (N + 1) → Fin n → ℝ) (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n n),
    0 < R → 0 ≤ Q → 0 ≤ Qbar → 0 ≤ QT → 0 ≤ QbarT → 0 < 1 + κ * (T / N) →
    0 < 1 + (κ + abar) * (T / N) →
    Pr (Fin.last N) = QT →
    (∀ i : Fin N, Pr i.castSucc = ((1 - κ * (T / N)) * Pr i.succ + T / N * Q)
      / (1 + κ * (T / N) + T / N * Pr i.succ / R)) →
    Pb (Fin.last N) = QbarT →
    (∀ i : Fin N, Pb i.castSucc = ((1 - (κ + abar) * (T / N)) * Pb i.succ + T / N * Qbar)
      / (1 + (κ + abar) * (T / N) + T / N * Pb i.succ / R)) →
    Θ.IsScheme → Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T →
    (∀ a, m 0 a = ∫ ω, (Θ.fwd a).X 0 ω ∂P) →
    (∀ (i : Fin N) a, m i.succ a = m i.castSucc a * (1 - T / N * (κ + abar + Pb i.castSucc / R))) →
    (∀ i : Fin N, 0 < 1 + κ * (T / N) + T / N * Pr i.succ / R
      ∧ 0 < 1 + (κ + abar) * (T / N) + T / N * Pb i.succ / R)
    ∧ (∀ k a, ∫ ω, (Θ.fwd a).X k ω ∂P = m k a)
    ∧ (∀ k c, (Θ.bwd c).Y k =ᵐ[P] fun ω => Pr k * ((Θ.fwd c).X k ω - m k c) + Pb k * m k c)
    ∧ (∀ (i : Fin N) c, ∀ᵐ ω ∂P, (∀ j, ((Θ.bwd c).Z i ω).fst j = Pr i.succ * σ₀ (c, j))
      ∧ ∀ᵐ e ∂ν, ((Θ.bwd c).Z i ω).snd e = Pr i.succ * h₀ e c)
    ∧ ∀ k c, (Θ.bwd c).M k =ᵐ[P] 0

/-- §6.2.4, the reference is the exact discrete solution. In the setting of
`sec8_inventory_reference` (`R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0`, on the grid `τ = T / N` with
`1 + κτ > 0` and `1 + (κ + ā)τ > 0`), for every initial datum `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`, `ℱ₀` the
enlarged filtration at time `0`, the scheme has an exact
discrete solution of the inventory benchmark started at `ξ₀`, and every exact discrete solution
started almost surely at `ξ₀` agrees with it almost surely (states, integrands and martingales). -/
def sec8_inventory_wellposed : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n : ℕ} (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (ξ₀ : Fin n → Ω → ℝ),
    0 < R → 0 ≤ Q → 0 ≤ Qbar → 0 ≤ QT → 0 ≤ QbarT → 0 < 1 + κ * (T / N) →
    0 < 1 + (κ + abar) * (T / N) →
    (∀ a, MemLp (ξ₀ a) 2 P) →
    (∀ a, StronglyMeasurable[MVFBSDEJ.WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀ 0] (ξ₀ a)) →
    ∃ Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n n,
      Θ.IsScheme ∧ Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T
      ∧ (∀ a, (Θ.fwd a).X 0 = ξ₀ a)
      ∧ ∀ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n n, Θ'.IsScheme →
        Θ'.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T →
        (∀ a, (Θ'.fwd a).X 0 =ᵐ[P] ξ₀ a) →
        (∀ a k, (Θ'.fwd a).X k =ᵐ[P] (Θ.fwd a).X k)
          ∧ (∀ c k, (Θ'.bwd c).Y k =ᵐ[P] (Θ.bwd c).Y k)
          ∧ (∀ c i, (Θ'.bwd c).Z i =ᵐ[P] (Θ.bwd c).Z i)
          ∧ ∀ c k, (Θ'.bwd c).M k =ᵐ[P] (Θ.bwd c).M k

/-- §6.2.4, the continuous exact solution of the inventory benchmark. In the standing setting, for
a horizon `T > 0`, `R > 0`, `Q, Q̄ > 0` and `Q_T, Q̄_T ≥ 0`: the scalar Riccati equations
`P' = 2κ P + P² / R − Q`, `P(T) = Q_T` and `Π' = 2(κ + ā) Π + Π² / R − Q̄`, `Π(T) = Q̄_T`
(derivatives in increasing `t`, taken within `[0, T]`) have solutions on `[0, T]`; and for any
such solutions `P`, `Π` and every solution `(X, Y, Z, U)` of the inventory benchmark with an
initial datum `ξ₀`, with `m_t = 𝔼 X_t` coordinatewise, on every coordinate `c`: almost surely
`Y_t = P_t (X_t − m_t) + Π_t m_t` for every `t ∈ [0, T]`, and at almost every `t ∈ [0, T]`,
almost surely, `Z_t = P_t σ₀` and `U_t(e) = P_t h₀(e)` for `ν`-almost every mark (the integrand of
the coordinate `c` being the row `c` of `σ₀` and the coordinate `c` of `h₀`). -/
def sec8_inventory_continuous : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) {n : ℕ}
    (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    0 < T → 0 < R → 0 < Q → 0 < Qbar → 0 ≤ QT → 0 ≤ QbarT →
    (∃ Pr Pb : ℝ → ℝ, Pr T = QT ∧ Pb T = QbarT ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt Pr (2 * κ * Pr t + Pr t ^ 2 / R - Q) (Set.Icc 0 T) t
        ∧ HasDerivWithinAt Pb (2 * (κ + abar) * Pb t + Pb t ^ 2 / R - Qbar) (Set.Icc 0 T) t)
    ∧ ∀ Pr Pb : ℝ → ℝ, Pr T = QT → Pb T = QbarT → (∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt Pr (2 * κ * Pr t + Pr t ^ 2 / R - Q) (Set.Icc 0 T) t
        ∧ HasDerivWithinAt Pb (2 * (κ + abar) * Pb t + Pb t ^ 2 / R - Qbar) (Set.Icc 0 T) t) →
      ∀ (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)) (X Y : Fin n → ℝ → Ω → ℝ)
        (Z : Fin n → ℝ → Ω → Fin d → ℝ) (U : Fin n → ℝ → Ω → E → ℝ),
      MVFBSDEJ.PaperSpec.Solution D h𝒢₀ hind₀ T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
          ξ₀
        X Y Z U →
      (∀ c, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Y c t ω = Pr t * (X c t ω - ∫ ω', X c t ω' ∂P) + Pb t * ∫ ω', X c t ω' ∂P)
      ∧ ∀ c, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
        (∀ j, Z c t ω j = Pr t * σ₀ (c, j)) ∧ ∀ᵐ e ∂ν, U c t ω e = Pr t * h₀ e c

/-- §6.2.4, the continuous inventory system is well posed. In the standing setting with `d ≥ 1`
Brownian coordinates, for a horizon `T > 0`, `n ≥ 1`, `R > 0`, `Q, Q̄, Q_T, Q̄_T > 0` and every
initial datum `ξ₀ ∈ L²(Ω, 𝒢₀; ℝⁿ)`, the inventory benchmark has a solution `(X, Y, Z, U)`, and
any two solutions are equal: their `X` and their `Y` are indistinguishable on `[0, T]`, and
`𝔼 ∫_0^T |Z¹_t − Z²_t|²_F dt = 0` and `𝔼 ∫_0^T ‖U¹_t − U²_t‖²_{L²(ν)} dt = 0`, coordinatewise. -/
def sec8_inventory_continuous_wellposed : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) {n : ℕ}
    (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    0 < d → 0 < n → 0 < T → 0 < R → 0 < Q → 0 < Qbar → 0 < QT → 0 < QbarT →
    MemLp ξ₀ 2 P → StronglyMeasurable[𝒢₀] ξ₀ →
    (∃ (X Y : Fin n → ℝ → Ω → ℝ) (Z : Fin n → ℝ → Ω → Fin d → ℝ)
      (U : Fin n → ℝ → Ω → E → ℝ),
      MVFBSDEJ.PaperSpec.Solution D h𝒢₀ hind₀ T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
          ξ₀
        X Y Z U)
    ∧ ∀ (X₁ X₂ Y₁ Y₂ : Fin n → ℝ → Ω → ℝ) (Z₁ Z₂ : Fin n → ℝ → Ω → Fin d → ℝ)
      (U₁ U₂ : Fin n → ℝ → Ω → E → ℝ),
      MVFBSDEJ.PaperSpec.Solution D h𝒢₀ hind₀ T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
          ξ₀
        X₁ Y₁ Z₁ U₁ →
      MVFBSDEJ.PaperSpec.Solution D h𝒢₀ hind₀ T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
          ξ₀
        X₂ Y₂ Z₂ U₂ →
      (∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, X₁ i t ω = X₂ i t ω)
        ∧ (∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y₁ k t ω = Y₂ k t ω)
        ∧ (∀ k j, LevyStochCalc.Brownian.Ito.energy P T
            (fun ω s => Z₁ k s ω j - Z₂ k s ω j) = 0)
        ∧ ∀ k, LevyStochCalc.Poisson.Compensated.markedEnergy P ν T
            (fun ω s e => U₁ k s ω e - U₂ k s ω e) = 0

end APosteriori.PaperSpec
