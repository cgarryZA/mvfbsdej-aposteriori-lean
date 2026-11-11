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

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. Lemma 3.3 is stated
coordinate by coordinate, for all coordinates.

## Main definitions

* `APosteriori.PaperSpec.lem_kw` — Lemma 3.3.
* `APosteriori.PaperSpec.sec3_orthogonal_witness` — §3, a nonzero admissible orthogonal
  increment.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Lemma 3.3: existence, uniqueness, the Brownian formula, the weak jump formula, and that the weak
formula determines `U` ("while `U` is uniquely characterised by" the weak formula "for every
square-integrable `ℱ_{tᵢ}`-measurable test integrand `a`"): every square-integrable `U'` measurable
at `tᵢ` satisfying the weak formula of a coordinate for every test integrand agrees with that
coordinate's `U` almost surely. -/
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
      (∀ c (U' : Ω → Lp ℝ 2 ν), MemLp U' 2 P →
        StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] U' →
        (∀ {a : Ω → Lp ℝ 2 ν} (ha : MemLp a 2 P)
          (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)] a),
          P[fun ω => R c ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω |
              enlJoint 𝒢₀ D h𝒢₀ (gridNode τ i)]
            =ᵐ[P] fun ω => τ * ∫ e, U' ω e * a ω e ∂ν) →
        U' =ᵐ[P] U c)

/-- §3, the discrete orthogonal component need not vanish ("For `d ≥ 1`, a nonzero admissible
increment is `ΔMᵢ = ((ΔWᵢ⁽¹⁾)² − τ) e₁`, where `e₁` is the first coordinate vector of `ℝᵐ`"): on
every step `i` and Brownian coordinate `j`, the squared Brownian increment minus its variance,
`(ΔWᵢʲ)² − τ`, is an admissible increment and is not almost surely zero. -/
def sec3_orthogonal_witness : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (_n _m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ (τ : ℝ) (hτ : 0 < τ) (N : ℕ) (i : Fin N) (j : Fin d),
    IsAdmissibleIncr D h𝒢₀ hind₀ hτ i (fun ω => (gridDW D τ i j ω) ^ 2 - τ) ∧
    ¬ (fun ω => (gridDW D τ i j ω) ^ 2 - τ) =ᵐ[P] 0

end APosteriori.PaperSpec
