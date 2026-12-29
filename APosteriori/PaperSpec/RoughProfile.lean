/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Setting
import APosteriori.Reg
import APosteriori.RoughProfile

/-!
# A time-dependent jump profile without the first-order rate

These statements are not in the manuscript at `4fe69c21`. They concern the scalar linear system
`b = −y`, `σ = σ₀ − z`, `h(t, e) = a(t) H₀(e) − u(e)`, `f = g = x`, with `G = 1` and
`a(t) = ∑_{k ≥ 0} 2^{−k/4} cos(2π 2^k t / T)`. The manuscript takes `d = 1`; here `d` is
arbitrary.

## Main definitions

* `APosteriori.PaperSpec.rough_profile_assumptions` — the assumptions, with
  `α = β₁ = β₂ = 1`.
* `APosteriori.PaperSpec.rough_profile_modulus` — the coefficient time modulus `ω(τ)`.
* `APosteriori.PaperSpec.rough_profile_solution` — the solution `Y = X`, `Z = ½ σ₀`,
  `U_t = ½ a(t) H₀`.
* `APosteriori.PaperSpec.rough_profile_lower_bound` — the lower bound
  `Reg(τ) ≥ ⅛ ‖H₀‖² T^{1/2} τ^{1/2}` at `τ = T 2^{−j}`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- For every horizon `T > 0`, diffusion floor `σ₀`, profile `H₀ ∈ L²(ν)` and initial datum
`ξ₀ ∈ L²(ℱ₀)`, the system satisfies the joint Borel measurability of §2.2, Assumption 2.2,
Assumption 2.3 with some constant, the rank condition on `G = 1`, Assumption 2.5 with
`α = β₁ = β₂ = 1`, and the coefficient time-regularity `ω(τ) → 0`. -/
def rough_profile_assumptions : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ),
    ∀ T : ℝ, 0 < T →
    ∀ (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → MemLp ξ₀ 2 P →
    JointBorel T (roughCoeffs ν T σ₀ H₀)
      ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T (roughCoeffs ν T σ₀ H₀) ξ₀
      ∧ (∃ L : ℝ, Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L (roughCoeffs ν T σ₀ H₀))
      ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1
          (roughCoeffs ν T σ₀ H₀)
      ∧ CoeffTimeRegular T (roughCoeffs ν T σ₀ H₀)

/-- For every `T > 0`, the coefficient time modulus of the system is
`ω(τ) = ‖H₀‖ sup_{|t − s| ≤ τ} |a(t) − a(s)|`, the supremum over `s, t ∈ [0, T]`; it is
`O(τ^{1/4})`, and for `H₀ ≠ 0` it is not `O(τ^{1/2})` as `τ ↓ 0`. -/
def rough_profile_modulus : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (d : ℕ),
    ∀ T : ℝ, 0 < T →
    ∀ (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    (∀ τ : ℝ, timeModulus T (roughCoeffs ν T σ₀ H₀) τ
        = ⨆ (t ∈ Set.Icc (0 : ℝ) T) (s ∈ Set.Icc (0 : ℝ) T) (_ : |t - s| ≤ τ),
          ENNReal.ofReal (‖H₀‖ * |lacunary T t - lacunary T s|))
      ∧ (∃ K : ℝ, ∀ τ : ℝ, 0 < τ → timeModulus T (roughCoeffs ν T σ₀ H₀) τ
          ≤ ENNReal.ofReal (K * τ ^ (1 / 4 : ℝ)))
      ∧ (H₀ ≠ 0 → ¬ ∃ K τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
          timeModulus T (roughCoeffs ν T σ₀ H₀) τ ≤ ENNReal.ofReal (K * τ ^ (1 / 2 : ℝ)))

/-- For every `T > 0`, the system has a solution in `𝒮` for every initial datum in `L²(ℱ₀)`,
when `d ≥ 1`, and every solution in `𝒮` satisfies `Y = X` on `[0, T]` almost surely, and
`Z_t = ½ σ₀` and `U_t = ½ a(t) H₀` for almost every `(ω, t) ∈ Ω × [0, T]`. -/
def rough_profile_solution : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    ∀ (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    (0 < d → StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → MemLp ξ₀ 2 P →
      ∃ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
        (Z : Fin 1 → ℝ → Ω → Fin d → ℝ) (U : Fin 1 → ℝ → Ω → E → ℝ),
        ContinuousSolution D h𝒢₀ hind₀ T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U)
      ∧ ∀ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
        (Z : Fin 1 → ℝ → Ω → Fin d → ℝ) (U : Fin 1 → ℝ → Ω → E → ℝ),
        ContinuousSolution D h𝒢₀ hind₀ T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U →
        (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, Y 0 t ω = X 0 t ω)
          ∧ (∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
            zMat Z p.1 p.2 = (1 / 2 : ℝ) • σ₀)
          ∧ ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))),
            uFib ν U p.1 p.2 = (1 / 2 * lacunary T p.2) • H₀

/-- For every `T > 0`, `H₀ ≠ 0` and solution of the system in `𝒮`, on the uniform grid of step
`τ = T 2^{−j}`, `Reg(τ) ≥ ⅛ ‖H₀‖² T^{1/2} τ^{1/2}` for every `j ≥ 0`. In particular
`Reg(τ)` is not `O(τ)`. -/
def rough_profile_lower_bound : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    ∀ (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (H₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)), H₀ ≠ 0 →
    ∀ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin d → ℝ) (U : Fin 1 → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T (roughCoeffs ν T σ₀ H₀) ξ₀ X Y Z U →
    (∀ j : ℕ, ENNReal.ofReal
        (1 / 8 * ‖H₀‖ ^ 2 * T ^ (1 / 2 : ℝ) * (T / (2 ^ j : ℕ)) ^ (1 / 2 : ℝ))
          ≤ reg (enlJoint 𝒢₀ D h𝒢₀) P ν T (2 ^ j) X Y Z U)
      ∧ ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ N : ℕ, 0 < N →
        reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ C * ENNReal.ofReal (T / N)

end APosteriori.PaperSpec
