/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.FiniteActivityRate
import APosteriori.PaperSpec.StateIncrement

/-!
# First-order path regularity for finite jump activity, with constants depending on the data only

These statements are not in the manuscript at `4fe69c21`. They are the bounds of `finrate`,
`finact_state_increment`, `finact_jump_part` and `finact_zero_diffusion_rate` with the constant
chosen before the probability space, the driver, the mark space, the coefficients, the initial value
and the solution. It depends on the dimensions, the horizon `T`, the constants `L, α, β₁, β₂` and
the matrix `G` of Assumptions 2.3–2.5, a bound `Λ` of `ν(E)`, a bound `K₀` of the squared values of
the coefficients at the origin `(0, δ₀)` and a bound `Kξ` of `𝔼|ξ₀|²`.

## Main definitions

* `APosteriori.PaperSpec.finrate_uniform` — `Reg(τ) ≤ K (τ + ω(τ)²)`.
* `APosteriori.PaperSpec.finact_state_increment_uniform` — the state part of `Reg(τ)` is at most
  `K τ`, for a σ-finite mark measure and with `K` independent of it.
* `APosteriori.PaperSpec.finact_jump_part_uniform` — the bounds of `Reg_U(τ)`, for given `L` with a
  constant independent of the Lipschitz constant `ℓ_z` of the jump coefficient in `z`.
* `APosteriori.PaperSpec.finact_zero_diffusion_rate_uniform` — the case `σ ≡ 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law

universe u v w

/-- Given the dimensions `n, m, d ≥ 1`, the horizon `T > 0`, the constants `L, α, β₁, β₂`, a matrix
`G` of full rank and bounds `Λ, K₀, Kξ`, there is `K < ∞` such that for every driver with
`ν(E) ≤ Λ`, all coefficients under joint Borel measurability, Assumptions 2.2–2.5 with these
constants and the time regularity, with squared origin values at most `K₀`, every initial value with
`𝔼|ξ₀|² ≤ Kξ` and every solution in `𝒮`, `Reg(τ) ≤ K (τ + ω(τ)²)`, `τ = T / N`, on every uniform
grid. -/
def finrate_uniform : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ), G.rank = min m n → ∀ Λ K₀ Kξ : ℝ,
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
      [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    ν.real Set.univ ≤ Λ →
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ‖C.b t 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ t 0 (P2.dirac 0)‖ ^ 2
      + ‖C.h t 0 (P2.dirac 0)‖ ^ 2 + ‖C.f t 0 (P2.dirac 0)‖ ^ 2 ≤ K₀) →
    ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∀ N : ℕ, 0 < N → reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
      ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2)

/-- Given the dimensions, the horizon, the constants `L, α, β₁, β₂`, a matrix `G` of full rank and
bounds `K₀, Kξ`, there is `K < ∞` such that for every driver with a σ-finite mark measure and all
coefficients, initial values and solutions as in `finrate_uniform`,
`max_{i < N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t − X_{t_i}|² + 𝔼|Y_t − Y_{t_i}|²) ≤ K τ` on every
uniform grid. The constant does not depend on the mark measure. -/
def finact_state_increment_uniform : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ), G.rank = min m n → ∀ K₀ Kξ : ℝ,
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
      [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ‖C.b t 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ t 0 (P2.dirac 0)‖ ^ 2
      + ‖C.h t 0 (P2.dirac 0)‖ ^ 2 + ‖C.f t 0 (P2.dirac 0)‖ ^ 2 ≤ K₀) →
    ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∀ N : ℕ, 0 < N → regState P T N X Y ≤ ENNReal.ofReal (K * (T / N))

/-- Given the data of `finrate_uniform`, in particular the common Lipschitz constant `L`, there is
`K < ∞` such that for every system and every solution as there, on every uniform grid,

* `Reg_U(τ) ≤ K (τ + ω(τ)² + Reg_Z(τ))`;
* for every `ℓ_z` with `‖h(t, x, y, z, u, μ) − h(t, x, y, z', u, μ)‖ ≤ ℓ_z |z − z'|_F` for all
  arguments, `t ∈ [0, T]`, `Reg_U(τ) ≤ K (τ + ω(τ)² + ℓ_z² Reg_Z(τ))`;
* `Reg_U(τ) ≤ K (τ + ω(τ)²)` if `h` does not depend on `z`.

The constant is chosen before the coefficients, hence before `ℓ_z`. -/
def finact_jump_part_uniform : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ), G.rank = min m n → ∀ Λ K₀ Kξ : ℝ,
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
      [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    ν.real Set.univ ≤ Λ →
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ‖C.b t 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ t 0 (P2.dirac 0)‖ ^ 2
      + ‖C.h t 0 (P2.dirac 0)‖ ^ 2 + ‖C.f t 0 (P2.dirac 0)‖ ^ 2 ≤ K₀) →
    ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
      (∀ N : ℕ, 0 < N → cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
        ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
          + cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (zMat Z)))
      ∧ (∀ ℓz : ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y z z' u (μ : P2 (TupleH ν n m d)),
          ‖C.h t (x, y, z, u) μ - C.h t (x, y, z', u) μ‖ ≤ ℓz * ‖z - z'‖) →
        ∀ N : ℕ, 0 < N → cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
          ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
            + ENNReal.ofReal (ℓz ^ 2) * cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (zMat Z)))
      ∧ ((∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y z z' u (μ : P2 (TupleH ν n m d)),
          C.h t (x, y, z, u) μ = C.h t (x, y, z', u) μ) →
        ∀ N : ℕ, 0 < N → cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
          ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2))

/-- Given the data of `finrate_uniform` there is `K < ∞` such that for every system as there with
`σ(t, θ, μ) = 0` for all `t ∈ [0, T]`, `θ` and `μ`, every solution in `𝒮` satisfies `Z_s = 0` for
almost every `s ∈ [0, T]`, almost surely, and `Reg(τ) ≤ K (τ + ω(τ)²)` on every uniform grid. -/
def finact_zero_diffusion_rate_uniform : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ), G.rank = min m n → ∀ Λ K₀ Kξ : ℝ,
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
      [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    ν.real Set.univ ≤ Λ →
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ‖C.b t 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ t 0 (P2.dirac 0)‖ ^ 2
      + ‖C.h t 0 (P2.dirac 0)‖ ^ 2 + ‖C.f t 0 (P2.dirac 0)‖ ^ 2 ≤ K₀) →
    ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)),
      C.σ t θ μ = 0) →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), zMat Z ω s = 0)
      ∧ ∀ N : ℕ, 0 < N → reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
        ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2)

end APosteriori.PaperSpec
