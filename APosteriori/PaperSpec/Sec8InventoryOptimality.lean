/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Inventory
import APosteriori.PaperSpec.Sec4
import APosteriori.PaperSpec.Setting

/-!
# §6.2.4 of the a-posteriori paper: the optimality of the inventory feedback

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The objective is the
printed `J(u)` of §6.2.4, without a factor `1/2`; the adjoint is normalised as `p = 2Y`, so the
Hamiltonian `R u² + p u` is minimised at `u⋆ = −R⁻¹ Y`. The optimality of `u⋆` is a verification
statement for the inventory FBSDE: the competitors share the initial datum and the noise, and their
state difference is absolutely continuous.

## Main definitions

* `APosteriori.PaperSpec.inventoryCost` — the objective `J`.
* `APosteriori.PaperSpec.sec8_inventory_hamiltonian` — the optimal feedback.
* `APosteriori.PaperSpec.sec8_inventory_optimality` — the Pontryagin verification.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- The population objective of §6.2.4,
`J = E[∫_0^T (Q (X_t − m_t)² + Q̄ m_t² + R u_t²) dt + Q_T (X_T − m_T)² + Q̄_T m_T²]`,
`m_t = E X_t`. -/
noncomputable def inventoryCost {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (T R Q Qbar QT QbarT : ℝ) (X u : ℝ → Ω → ℝ) : ℝ :=
  (∫ t in Set.Icc (0 : ℝ) T, ∫ ω,
    Q * (X t ω - ∫ w, X t w ∂P)^2 + Qbar * (∫ w, X t w ∂P)^2 + R * u t ω ^ 2 ∂P) +
    ∫ ω, QT * (X T ω - ∫ w, X T w ∂P)^2 + QbarT * (∫ w, X T w ∂P)^2 ∂P

/-- §6.2.4, the optimal feedback: with the adjoint normalised as `p = 2y`, the control part
`R u² + p u` of the Hamiltonian is uniquely minimised at `u⋆ = −R⁻¹ y`. -/
def sec8_inventory_hamiltonian : Prop :=
  ∀ R y : ℝ, 0 < R → ∀ u : ℝ,
    R * u^2 + 2*y*u - (R * (-y/R)^2 + 2*y*(-y/R)) = R * (u+y/R)^2 ∧
    (R * u^2 + 2*y*u ≤ R * (-y/R)^2 + 2*y*(-y/R) ↔ u = -y/R)

/-- The continuous Pontryagin verification, with the exact nonnegative cost difference.
All square-integrable adapted controls sharing the initial condition and additive noise
are represented by the variation equation. The adjoint term is present in inventoryCoeffs. -/
def sec8_inventory_optimality : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    ∀ (κ abar R Q Qbar QT QbarT : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    0 < R → 0 < Q → 0 < Qbar → 0 < QT → 0 < QbarT →
    ∀ (X Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
      (U : Fin 1 → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) ξ₀ X Y Z U →
    ∀ du dx : ℝ → Ω → ℝ,
    LevyStochCalc.Probability.ProgressivelyMeasurable (enlJoint 𝒢₀ D h𝒢₀) (fun ω t => du t ω) →
    LevyStochCalc.Probability.ProgressivelyMeasurable (enlJoint 𝒢₀ D h𝒢₀) (fun ω t => dx t ω) →
    (∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖du t ω‖ₑ ^ 2 ∂P) < ⊤ →
    (∫⁻ ω, ⨆ t ∈ Set.Icc (0 : ℝ) T, ‖dx t ω‖ₑ ^ 2 ∂P) < ⊤ →
    (∀ᵐ ω ∂P, ContinuousOn (fun t => dx t ω) (Set.Icc 0 T)) →
    (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T,
      dx t ω = ∫ s in Set.Icc (0 : ℝ) t,
        -κ * dx s ω - abar * (∫ w, dx s w ∂P) + du s ω) →
    let u := fun t ω => -Y 0 t ω / R
    let J := inventoryCost P T R Q Qbar QT QbarT
    J (fun t ω => X 0 t ω + dx t ω) (fun t ω => u t ω + du t ω) - J (X 0) u = J dx du ∧
    J (X 0) u ≤ J (fun t ω => X 0 t ω + dx t ω) (fun t ω => u t ω + du t ω)

end APosteriori.PaperSpec
