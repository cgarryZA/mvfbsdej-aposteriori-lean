/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.PaperSpec.Setting
import APosteriori.BenchmarkRegSq
import APosteriori.ContError
import APosteriori.BenchmarkContRate
import APosteriori.PaperSpec.Sec4
import APosteriori.PaperSpec.Setting

/-!
# Proposition 6.2 of the a-posteriori paper: path regularity of the linear benchmark

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The mark intensity is
any σ-finite measure and the jump floor any element of `L²(ν)`, so the infinite-activity benchmark
is an instance.

## Main definitions

* `APosteriori.PaperSpec.prop_benchreg_moduli` — Proposition 6.2: the first-order
  state modulus and the second-order integrand modulus.
* `APosteriori.PaperSpec.prop_benchreg_continuous` — its consequence for the continuous error.
* `APosteriori.PaperSpec.sec8_fine_reference` — §6.1.1, the fine Euler reference.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Proposition 6.2: for the linear benchmark in a range containing its reported settings (`G` of
full rank, `β₁ > 0`, `β₂ ≥ 0` with `β₂ > 0` when `m > n`, `c̄, Ḡ ≥ 0` and the determinant condition
of Remark D.1), the continuous solution has first-order state
regularity and second-order integrand projections (its deterministic `C¹` Riccati feedbacks, as in
the proof of Proposition 6.2), hence first-order `Reg`, for any σ-finite mark measure, including
infinite activity. -/
def prop_benchreg_moduli : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    G.rank = min m n → 0 < β₁ → 0 ≤ β₂ → (n < m → 0 < β₂) →
    0 ≤ cbar → 0 ≤ Gbar → abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U →
    ∃ KS KI KR : ℝ≥0∞, KS < ⊤ ∧ KI < ⊤ ∧ KR < ⊤ ∧ ∀ N : ℕ,
      regState P T N X Y ≤ KS * ENNReal.ofReal (T / N) ∧
      regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U ≤ KI * ENNReal.ofReal (T / N) ^ 2 ∧
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ KR * ENNReal.ofReal (T / N)

/-- Proposition 6.2, its consequence "(5.6) holds on these instances" for the linear benchmark in a
range containing its reported settings: the two-sided continuous estimate with remainder `O(τ)`. -/
def prop_benchreg_continuous : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    G.rank = min m n → 0 < β₁ → 0 ≤ β₂ → (n < m → 0 < β₂) →
    0 ≤ cbar → 0 ≤ Gbar → abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ →
    ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin n),
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → MemLp ξ₀ 2 P →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U →
    ∃ (τ₀ : ℝ) (c K : ℝ≥0∞), 0 < τ₀ ∧ 0 < c ∧ c ≤ K ∧ K < ⊤ ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N < τ₀ →
    ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
    c * ENNReal.ofReal (Θ.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T fun a ω => ξ₀ ω a)
      - K * ENNReal.ofReal (T / N) ≤ contErr T X Y Z U Θ ∧
    contErr T X Y Z U Θ ≤ K *
      (ENNReal.ofReal (Θ.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T fun a ω => ξ₀ ω a)
        + ENNReal.ofReal (T / N))

/-- §6.1.1: an exact fine Euler reference approximates the continuous affine solution at
first order in the squared continuous error. -/
def sec8_fine_reference : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    G.rank = min m n → 0 < β₁ → 0 ≤ β₂ → (n < m → 0 < β₂) →
    0 ≤ cbar → 0 ≤ Gbar → abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ →
    ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin n),
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → MemLp ξ₀ 2 P →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U →
    ∃ (τ₀ : ℝ) (K : ℝ≥0∞), 0 < τ₀ ∧ K < ⊤ ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N < τ₀ →
    ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
    Θπ.IsScheme → Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
    contErr T X Y Z U Θπ.cand ≤ K * ENNReal.ofReal (T / N)

end APosteriori.PaperSpec
