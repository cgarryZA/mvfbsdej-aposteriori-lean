/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.InventoryParticles

/-!
# §6.2.4 of the a-posteriori paper: the Euler solution of the particle FBSDE

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The setting is the
particle system of §6.2.4 (`APosteriori.InventoryParticles`): `p` particles whose Brownian motions
are the coordinates of a `p`-dimensional Brownian motion and whose compensated Poisson measures of
intensity `ν` are the restrictions to the sets `{a} × E` of one Poisson random measure on
`Fin p × E` of intensity `count ⊗ ν`, the particle FBSDE `particleCoeffs` (the inventory
benchmark with `𝔼[Xᵢ]`, `𝔼[Yᵢ]` replaced by the empirical means), the initial data
`X₀ ∈ L²(𝒢₀; ℝ^p)` with `𝒢₀` independent of the driver, on the uniform grid `τ = T / N` over the
enlarged filtration.

## Main definitions

* `APosteriori.PaperSpec.sec8_particles_euler` — the Euler solution
  `Y^π_i = Pᵢ X̃^π_i + Πᵢ X̄^π_i 𝟙`, `Z^π_i = σ₀ 𝖯_{i+1}`, `U^π_i = h₀ 𝖯_{i+1}`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

universe u v w

/-- **§6.2.4, the Euler solution of the particle FBSDE.** In the particle setting on the grid
`τ = T / N`, for `R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0` and a grid with `1 + κτ > 0` and
`1 + (κ + ā)τ > 0` (so that the recursions `P`, `Π` of §6.2.4 have positive denominators), with
`𝖯ᵢ = Pᵢ I + (Πᵢ − Pᵢ) 𝟙𝟙ᵀ / p`: for every initial datum `X₀ ∈ L²(𝒢₀; ℝ^p)` the scheme has an
exact discrete solution started at `X₀`; every exact discrete solution has, almost surely at
every node, `Yₖ = P_k X̃_k + Π_k X̄_k 𝟙`, the Brownian integrand `Zᵢ = σ₀ 𝖯_{i+1}` and the jump
integrand `Uᵢ = h₀ 𝖯_{i+1}` (on the backward coordinate `c`, `U_{c,i}(a, e) = h₀ (𝖯_{i+1})_{ca}`
for `count ⊗ ν`-almost every mark `(a, e)`), and no martingale, `M ≡ 0`; and two exact discrete
solutions with almost surely equal initial data are almost surely equal. -/
def sec8_particles_euler : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ) [NeZero p]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P p (particleMarks ν p)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) (hτ : 0 < T / N)
    (c : InvData) (X₀ : Fin p → Ω → ℝ),
    0 < c.R → 0 ≤ c.Q → 0 ≤ c.Qbar → 0 ≤ c.QT → 0 ≤ c.QbarT → 0 < 1 + c.κ * (T / N) →
    0 < 1 + (c.κ + c.abar) * (T / N) →
    (∀ a, MemLp (X₀ a) 2 P) → (∀ a, StronglyMeasurable[𝒢₀] (X₀ a)) →
    (∃ Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p,
      Θ.IsScheme ∧ Θ.Follows (particleCoeffs ν p c) T ∧ ∀ a, (Θ.fwd a).X 0 = X₀ a)
    ∧ ∀ Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p, Θ.IsScheme →
      Θ.Follows (particleCoeffs ν p c) T →
      (∀ k c', (Θ.bwd c').Y k =ᵐ[P] fun ω => c.Pr (T / N) N k * ((Θ.fwd c').X k ω
          - empMean (fun b => (Θ.fwd b).X k ω))
        + c.Pb (T / N) N k * empMean (fun b => (Θ.fwd b).X k ω))
      ∧ (∀ (i : Fin N) c', ∀ᵐ ω ∂P,
        (∀ j, ((Θ.bwd c').Z i ω).fst j = c.σ₀ * c.Pmat (T / N) N p i.succ c' j)
        ∧ ∀ᵐ m ∂(particleMarks ν p),
          ((Θ.bwd c').Z i ω).snd m = c.h₀ * c.Pmat (T / N) N p i.succ c' m.1)
      ∧ (∀ k c', (Θ.bwd c').M k =ᵐ[P] 0)
      ∧ ∀ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) p p, Θ'.IsScheme →
        Θ'.Follows (particleCoeffs ν p c) T → (∀ a, (Θ'.fwd a).X 0 =ᵐ[P] (Θ.fwd a).X 0) →
        (∀ a k, (Θ'.fwd a).X k =ᵐ[P] (Θ.fwd a).X k)
          ∧ (∀ c' k, (Θ'.bwd c').Y k =ᵐ[P] (Θ.bwd c').Y k)
          ∧ (∀ c' i, (Θ'.bwd c').Z i =ᵐ[P] (Θ.bwd c').Z i)
          ∧ ∀ c' k, (Θ'.bwd c').M k =ᵐ[P] (Θ.bwd c').M k

end APosteriori.PaperSpec
