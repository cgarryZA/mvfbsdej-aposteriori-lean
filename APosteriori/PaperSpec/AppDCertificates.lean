/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppDAdmissibility
import APosteriori.PaperSpec.Sec4

/-!
# Remark D.1 of the a-posteriori paper: the benchmark certificates

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The scalar settings
of §6.1.1 are `β₁ = β₂ = β ∈ {1, 2, 0.3}` with `ā = c̄ = Ḡ = 0.2`; the vector rank cases have
`β₁ = β₂ = 1` and `ā = c̄ = Ḡ = 0.15`. Remark D.1 gives the constants of Assumption 2.5 as
`α = 1` and `min(β, λ_min)`. The manuscript does not print the three rank-case matrices; they are
those of `make_case` in `mvfbsdej/benchmarks/vector.py`, the paper's benchmark code, which the
reproduction guide of the manuscript's repository records.

## Main definitions

* `APosteriori.PaperSpec.tab_certcard_scalar` — the scalar settings.
* `APosteriori.PaperSpec.tab_certcard_rank_geometry` — the three rank geometries.
* `APosteriori.PaperSpec.app_inventory_beta1_forced` — Appendix D.2 and §6.2.4, additive noise
  forces `β₁ = 0`.
* `APosteriori.PaperSpec.app_inventory_reported_constants` — Appendix D.2, the reported
  coercivity floors.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Remark D.1, the scalar settings ("Every reported setting has `β₂ > 0`, `Ḡ > 0` and satisfies
the criterion"), the criterion being the positive definiteness of the dissipation matrix: each
setting `β ∈ {1, 2, 0.3}` with `ā = c̄ = Ḡ = 0.2` satisfies Assumption 2.5 with `α = 1` and the
smallest eigenvalue `λ_min = β + (1 − √2)/10` of its dissipation matrix, which is positive, and
has `β₂ = β > 0` and `Ḡ = 0.2 > 0`. -/
def tab_certcard_scalar : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (T β : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
      (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    0 < T → (β = 1 ∨ β = 2 ∨ β = 3/10) →
    let lam := β + (1 - Real.sqrt 2)/10
    0 < lam ∧ benchLambdaMin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1/5) (1/5) β β = lam ∧
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 lam lam
      (benchCoeffs ν 1 (1/5) (1/5) (1/5) β β σ₀ h₀) ∧
    0 < β ∧ (0 : ℝ) < 1/5

/-- Remark D.1, the vector rank cases ("each vector rank case is checked with its own
`c_G = s_min(G)⁻²`"; "Every reported setting has `β₂ > 0`, `Ḡ > 0` and satisfies the
criterion"): the three rank-case matrices have full possible rank and satisfy their own
determinant condition `(β₂ + c̄) β₁ > ā² c_G / 4` at `β₁ = β₂ = 1` and `ā = c̄ = 0.15`, and the rank
settings have `β₂ = 1 > 0` and `Ḡ = 0.15 > 0`. -/
def tab_certcard_rank_geometry : Prop :=
  let Gwide : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1/2]
  let Gsquare : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3/10; 1/5, 1]
  let Gtall : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1/2]
  Gwide.rank = 1 ∧ Gsquare.rank = 2 ∧ Gtall.rank = 1 ∧
  (3/20 : ℝ)^2 * (sMin Gwide ^ 2)⁻¹ / 4 < (1+3/20)*1 ∧
  (3/20 : ℝ)^2 * (sMin Gsquare ^ 2)⁻¹ / 4 < (1+3/20)*1 ∧
  (3/20 : ℝ)^2 * (sMin Gtall ^ 2)⁻¹ / 4 < (1+3/20)*1 ∧
  (0 : ℝ) < 1 ∧ (0 : ℝ) < 3/20

/-- Appendix D.2 and §6.2.4, the inventory model lies in the `β₁ = 0` branch ("The additive noise
contributes no `δZ`- or `δU`-coercive terms, so `β₁ = 0` is unavoidable"; "The forward jump size
`h₀` is independent of `U`, so the model lies in the `β₁ = 0`, `G`-injective branch of Assumption
2.5"): for `n ≥ 1`, `T > 0` and a nontrivial integrand channel, `d ≥ 1` or `ν ≠ 0`, if the inventory
coefficients satisfy Assumption 2.5 with `G = 1` and constants `α, β₁, β₂`, then `β₁ = 0`. -/
def app_inventory_beta1_forced : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n d : ℕ) (T κ abar R Q Qbar QT QbarT α β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    0 < n → (0 < d ∨ ν ≠ 0) → 0 < T →
    Assumption25 ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) α β₁ β₂
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) → β₁ = 0

/-- Appendix D.2, the canonical minima `β₂ = min{1, 0.8} = 0.8` and `α = min{0.9, 0.7} = 0.7`, the
floor `min{α, β₂} = 0.7`, and the injectivity of `G = 1`. -/
def app_inventory_reported_constants : Prop :=
  min (1 : ℝ) (4/5) = 4/5 ∧ min (9/10 : ℝ) (7/10) = 7/10 ∧
  min (7/10 : ℝ) (4/5) = 7/10 ∧
  Function.Injective (GX (1 : Matrix (Fin 1) (Fin 1) ℝ))

end APosteriori.PaperSpec
