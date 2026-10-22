/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Lemma34
import APosteriori.OrthogonalWitness
import APosteriori.PaperSpec.Sec4

/-!
# Section 3 of the a-posteriori paper: the orthogonal decomposition of the increments

Statement and equation numbers refer to the a-posteriori paper at `7bff188a`. Lemma 3.4 is stated
coordinate by coordinate, for all coordinates; its weak identity for `U` includes uniqueness among
the predictable square-integrable integrands.

## Main definitions

* `APosteriori.PaperSpec.lem_kw` — Lemma 3.4.
* `APosteriori.PaperSpec.sec3_kw_unique` — the uniqueness of the backward decomposition.
* `APosteriori.PaperSpec.sec3_orthogonal_witness` — §3, a nonzero admissible orthogonal
  increment.
* `APosteriori.PaperSpec.lem_rankdich` — Lemma A.1.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Lemma 3.4: existence, uniqueness, the Brownian formula and the weak jump formula. -/
def lem_kw : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (_n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ (τ : ℝ) (hτ : 0 < τ) (N : ℕ) (i : Fin N) (R : Fin m → Ω → ℝ),
    (∀ c, MemLp (R c) 2 P) →
    (∀ c, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ (i + 1))] (R c)) →
    (∀ c, P[R c | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] =ᵐ[P] 0) →
    ∃ (Z : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (U : Fin m → Ω → Lp ℝ 2 ν)
      (ΔM : Fin m → Ω → ℝ),
      (∀ c, IsKWDecomp D h𝒢₀ hind₀ hτ i (R c) (Z c) (U c) (ΔM c)) ∧
      (∀ (Z' : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (U' : Fin m → Ω → Lp ℝ 2 ν)
        (ΔM' : Fin m → Ω → ℝ),
        (∀ c, IsKWDecomp D h𝒢₀ hind₀ hτ i (R c) (Z' c) (U' c) (ΔM' c)) →
        ∀ c, Z c =ᵐ[P] Z' c ∧ U c =ᵐ[P] U' c ∧ ΔM c =ᵐ[P] ΔM' c) ∧
      (∀ c j, (fun ω => Z c ω j) =ᵐ[P] fun ω =>
        τ⁻¹ * P[fun ω => R c ω * gridDW D τ i j ω | enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] ω) ∧
      (∀ c {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
        (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a),
        P[fun ω => R c ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω |
            enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
          =ᵐ[P] fun ω => τ * ∫ e, U c ω e * a ω e ∂ν) ∧
      ∀ c (U' : Ω → Lp ℝ 2 ν), MemLp U' 2 P →
        StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] U' →
        (∀ {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
          (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a),
          P[fun ω => R c ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω |
              enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
            =ᵐ[P] fun ω => τ * ∫ e, U' ω e * a ω e ∂ν) → U c =ᵐ[P] U'

/-- §3: the squared Brownian increment minus its variance is admissible and nonzero. -/
def sec3_orthogonal_witness : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (_n _m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ (τ : ℝ) (hτ : 0 < τ) (N : ℕ) (i : Fin N) (j : Fin d),
    IsAdmissibleIncr D h𝒢₀ hind₀ hτ i (fun ω => (gridDW D τ i j ω) ^ 2 - τ) ∧
    (∫ ω, ((gridDW D τ i j ω) ^ 2 - τ) ^ 2 ∂P) = 2 * τ ^ 2 ∧
    ¬ (fun ω => (gridDW D τ i j ω) ^ 2 - τ) =ᵐ[P] 0

/-- §3, the uniqueness assertion for the backward decomposition, including the jump slot. -/
def sec3_kw_unique : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (_n _m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ (τ : ℝ) (hτ : 0 < τ) (N : ℕ) (i : Fin N) (R : Ω → ℝ)
      (Z Z' : Ω → EuclideanSpace ℝ (Fin d)) (U U' : Ω → Lp ℝ 2 ν)
      (ΔM ΔM' : Ω → ℝ),
    IsKWDecomp D h𝒢₀ hind₀ hτ i R Z U ΔM →
    IsKWDecomp D h𝒢₀ hind₀ hτ i R Z' U' ΔM' →
    Z =ᵐ[P] Z' ∧ U =ᵐ[P] U' ∧ ΔM =ᵐ[P] ΔM'

/-- Lemma A.1: both admissible coercivity branches, including a positive floor. -/
def lem_rankdich : Prop :=
  ∀ α β₁ β₂ : ℝ, 0 ≤ α → 0 ≤ β₁ → 0 ≤ β₂ →
    0 < α + β₁ → 0 < β₁ + β₂ →
    (0 < β₁ ∨ (β₁ = 0 ∧ 0 < α ∧ 0 < β₂ ∧ 0 < min α β₂)) ∧
      0 < max β₁ (min α β₂)

end APosteriori.PaperSpec
