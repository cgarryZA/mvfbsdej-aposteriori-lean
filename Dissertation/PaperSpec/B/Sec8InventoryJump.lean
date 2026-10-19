/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecBare
import Dissertation.Aposteriori.BenchmarkInventory
import Dissertation.Aposteriori.EnlGridDrivers

/-!
# §8.2.4 of the a-posteriori paper: the jump integrand of the inventory benchmark

Statement and equation numbers refer to the a-posteriori paper at `ef0fbc02`. The setting is that
of `Dissertation.PaperSpec.B.sec8_inventory_reference`: the inventory benchmark
(`inventoryCoeffs`) on the uniform grid `τ = T / N`, whose exact discrete solutions have the jump
integrand `Uᵢ = P_{i+1} h₀` with `P` the backward Riccati recursion `P_N = Q_T`,
`Pᵢ = ((1 − κτ) P_{i+1} + τ Q) / (1 + κτ + τ P_{i+1} / R)`. On the backward coordinate `c` the
integrand of a tuple at step `i` is the pair `(Z_{c·,i}, U_{c,i}) ∈ ℝᵈ ⊕₂ L²(ν)`, and the
`U`-part of the integrand term of `Dπ` at step `i` is `∑_c E‖δU_{c,i}‖²_{L²(ν)}`.

## Main definitions

* `Dissertation.PaperSpec.B.sec8_inventory_jump_nonzero` — the jump integrand of every exact
  discrete solution is nonzero at every step `i < N`.
-/

open MeasureTheory ProbabilityTheory

namespace Dissertation.PaperSpec.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori

universe u v w

/-- §8.2.4, the jump integrand of the inventory benchmark is nonzero ("The jump integrand is
nonzero at every interior node, so the `U`-component of `Dπ` is tested nontrivially"). For the
inventory benchmark on the grid `τ = T / N`, with `R > 0`, `Q, Q̄, Q̄_T ≥ 0`, a terminal cost
`Q_T > 0`, a jump floor `h₀ ≠ 0` in `L²(ν; ℝⁿ)` and a step with `1 + κτ > 0` and either
`κτ < 1`, or `κτ ≤ 1` and `Q > 0` (every grid with `κτ < 1` when `κ ≥ 0`, the grids with
`τ < 1/|κ|` otherwise), for any crowding parameter `ā`: for every exact discrete solution `Θ` of
the inventory benchmark and every step `i < N`, the jump integrand `Uᵢ = (U_{c,i})_c ∈ L²(ν; ℝⁿ)`
is almost surely nonzero, and its energy `∑_c E‖U_{c,i}‖²_{L²(ν)}` is positive. -/
def sec8_inventory_jump_nonzero : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    {n : ℕ} (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n n),
    0 < R → 0 ≤ Q → 0 ≤ Qbar → 0 < QT → 0 ≤ QbarT → 0 < 1 + κ * (T / N) →
    (κ * (T / N) < 1 ∨ (κ * (T / N) ≤ 1 ∧ 0 < Q)) → h₀ ≠ 0 →
    Θ.IsScheme → Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T →
    ∀ i : Fin N, (∀ᵐ ω ∂P, ∃ c, ((Θ.bwd c).Z i ω).snd ≠ 0)
      ∧ 0 < ∑ c, ∫ ω, ‖((Θ.bwd c).Z i ω).snd‖ ^ 2 ∂P

end Dissertation.PaperSpec.B
