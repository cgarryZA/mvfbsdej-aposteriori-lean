/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.FullTuple
import APosteriori.BenchmarkInfActivity
import APosteriori.BenchmarkSine
import APosteriori.BenchmarkInventory

/-!
# Assumption C.1 for the benchmarks of the a-posteriori paper

Assumption C.1 asks for a constant `L_μ` with `‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ)`,
`ψ ∈ {b, σ, h, f}`, and `|g(x, ρ) − g(x, ρ')| ≤ L_μ W₂(ρ, ρ')`. The coefficient systems of the
benchmarks of §6 and Appendix D satisfy it with the following constants.

* The linear benchmark of §6.1.1, `b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`,
  `h = h₀ − β₁ Gᵀ U`, `f = β₂ G X + c̄ G 𝔼X`, `g = G X + Ḡ G 𝔼X`, for every coupling matrix `G`
  (every rank regime), every diffusion floor (including `σ₀ = 0`), every σ-finite `ν` on a
  countably generated mark space and every jump floor `h₀ ∈ L²(ν; ℝⁿ)`:
  `L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)` (`assumptionC1_bench`). This contains the continuous-mark
  benchmark of §6.1.4 (`ν = Λ de` on `[0, 1]`), the infinite-activity benchmark of §6.1.5
  (`ν = Λ e⁻² de` on `(0, 1]`, `h₀ = χ_∞ h`) and the normal-inverse-Gaussian benchmark of §6.1.6
  at its intensity and jump floor.
* The full-tuple-law variant of §6.1.2: `L_μ = |λ_X| + |λ_Y| + |λ_Z| + |λ_U| ν(E)^{1/2}`
  (`assumptionC1_correctedFullTuple`).
* The sine-terminal benchmark of §6.1.3: no coefficient depends on its law argument, so
  `L_μ = 0` (`assumptionC1_sine`).
* The mean-field inventory benchmark of §6.2.4 and Appendix D.2:
  `L_μ = max(|ā| + |Q̄ − Q|, |Q̄_T − Q_T|)` (`assumptionC1_inventory`).

## Main statements

* `assumptionC1_of_law_eq` — coefficients that do not depend on their law argument satisfy
  Assumption C.1 with every `L_μ ≥ 0`.
* `assumptionC1_sine`, `assumptionC1_inventory` — Assumption C.1 for the sine-terminal and the
  inventory benchmarks.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

/-- **Coefficients that do not depend on their law argument satisfy Assumption C.1** with every
constant `L_μ ≥ 0`. -/
theorem assumptionC1_of_law_eq {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
    {C : Coeffs ν n m d} {T Lμ : ℝ} (hLμ : 0 ≤ Lμ)
    (hC : ∀ t θ (μ ϱ : P2 (TupleH ν n m d)), C.b t θ μ = C.b t θ ϱ ∧ C.σ t θ μ = C.σ t θ ϱ
      ∧ C.h t θ μ = C.h t θ ϱ ∧ C.f t θ μ = C.f t θ ϱ)
    (hg : ∀ x (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))), C.g x ρ = C.g x ρ') :
    AssumptionC1 T Lμ C where
  interior :=
    { b := fun t _ θ μ ϱ => by
        rw [(hC t θ μ ϱ).1, sub_self, norm_zero]
        exact mul_nonneg hLμ (w2H_nonneg _ _)
      σ := fun t _ θ μ ϱ => by
        rw [(hC t θ μ ϱ).2.1, sub_self, norm_zero]
        exact mul_nonneg hLμ (w2H_nonneg _ _)
      h := fun t _ θ μ ϱ => by
        rw [(hC t θ μ ϱ).2.2.1, sub_self, norm_zero]
        exact mul_nonneg hLμ (w2H_nonneg _ _)
      f := fun t _ θ μ ϱ => by
        rw [(hC t θ μ ϱ).2.2.2, sub_self, norm_zero]
        exact mul_nonneg hLμ (w2H_nonneg _ _) }
  terminal x ρ ρ' := by
    rw [hg x ρ ρ', sub_self, norm_zero]
    exact mul_nonneg hLμ (w2P_nonneg _ _)

/-- **Assumption C.1 for the sine-terminal benchmark**, with `L_μ = 0`. -/
theorem assumptionC1_sine {E : Type*} [MeasurableSpace E] {ν : Measure E} {β₂ a ε k T : ℝ}
    {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} :
    AssumptionC1 T 0 (sineCoeffs ν β₂ a ε k σ₀ h₀) :=
  assumptionC1_of_law_eq le_rfl sineCoeffs_law_eq.1 sineCoeffs_law_eq.2

/-- **Assumption C.1 for the mean-field inventory benchmark**, with
`L_μ = max(|ā| + |Q̄ − Q|, |Q̄_T − Q_T|)`, for every choice of the scalars, the floors and the
dimensions. -/
theorem assumptionC1_inventory {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {n d : ℕ} {κ abar R Q Qbar QT QbarT : ℝ}
    {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} (T : ℝ) :
    AssumptionC1 T (max (inventoryLawLip abar Q Qbar) (inventoryLawLipT QT QbarT))
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) :=
  ⟨(offDiagonalLawLipschitz_inventory T).mono (le_max_left _ _),
    terminalOffDiagonalLawLipschitz_inventory.mono (le_max_right _ _)⟩

end APosteriori.Spec
