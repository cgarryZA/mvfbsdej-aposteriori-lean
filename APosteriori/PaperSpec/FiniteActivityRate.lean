/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.SaturatedFeedback
import APosteriori.PaperSpec.Sec6
import APosteriori.PaperSpec.Setting
import APosteriori.Reg

/-!
# First-order path regularity for finite jump activity

These statements are not in the manuscript at `4fe69c21`. For a finite mark measure, the case
without jumps included, they are the bound `Reg(τ) ≤ C (τ + ω(τ)²)` and the two-sided estimate that
follows from it, the bounds of the jump part `Reg_U(τ)`, the case `σ ≡ 0`, and a scalar system
whose diffusion coefficient is nonlinear in `z`. For that system the explicit bound
`Reg_Z(τ) ≤ 2 z_*² τ` is not part of the statement.

## Main definitions

* `APosteriori.PaperSpec.finrate` — `Reg(τ) ≤ C (τ + ω(τ)²)`.
* `APosteriori.PaperSpec.finrate_cont_rate` — the two-sided estimate at the rate `τ`.
* `APosteriori.PaperSpec.finact_jump_part` — the bounds of `Reg_U(τ)`.
* `APosteriori.PaperSpec.finact_zero_diffusion_rate` — if `σ ≡ 0`, then `Z = 0` and
  `Reg(τ) ≤ C (τ + ω(τ)²)`.
* `APosteriori.PaperSpec.znl_rate` — the scalar system with `σ = 1 − z − tanh z`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law
  APosteriori.CoupledFBSDEJ

universe u v w

/-- Under joint Borel measurability, Assumptions 2.2–2.5 and the time regularity of the
coefficients, and for `ν(E) < ∞`, every solution in `𝒮` has a constant `K < ∞`, independent of the
grid, with `Reg(τ) ≤ K (τ + ω(τ)²)`, `τ = T / N`, on every uniform grid. -/
def finrate : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 0 < N →
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
        ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2)

/-- Under the assumptions of `finrate`, suppose that `ω(τ) = O(τ^{1/2})` as `τ ↓ 0`, or that the
coefficients do not depend on time on `[0, T]`. Then there are `τ₀ > 0` and `0 < c ≤ K < ∞` such
that `(c Eπ − K τ)₊ ≤ Dc ≤ K (Eπ + τ)` on every uniform grid with `τ = T / N < τ₀` and for every
candidate on it. -/
def finrate_cont_rate : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
    ((∃ Kω : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), timeModulus T C τ ≤ ENNReal.ofReal (Kω * τ ^ (1 / 2 : ℝ)))
      ∨ TimeIndependent T C) →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∃ (τ₀ : ℝ) (c K : ℝ≥0∞), 0 < τ₀ ∧ 0 < c ∧ c ≤ K ∧ K < ⊤ ∧
      ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N < τ₀ →
      ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      c * ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a) - K * ENNReal.ofReal (T / N)
        ≤ contErr T X Y Z U Θ
      ∧ contErr T X Y Z U Θ
        ≤ K * (ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a) + ENNReal.ofReal (T / N))

/-- Under the assumptions of `finrate`, with `Reg_Z` and `Reg_U` the parts of `Reg` of the two
integrands, every solution in `𝒮` has a constant `K < ∞`, independent of the grid, such that on
every uniform grid

* `Reg_U(τ) ≤ K (τ + ω(τ)² + Reg_Z(τ))`;
* for every `ℓ_z` with `‖h(t, x, y, z, u, μ) − h(t, x, y, z', u, μ)‖ ≤ ℓ_z |z − z'|_F` for all
  arguments, `t ∈ [0, T]`, `Reg_U(τ) ≤ K (τ + ω(τ)² + ℓ_z² Reg_Z(τ))`, `K` not depending on `ℓ_z`;
* `Reg_U(τ) ≤ K (τ + ω(τ)²)` if `h` does not depend on `z`. -/
def finact_jump_part : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    ∃ K : ℝ, 0 ≤ K ∧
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

/-- Under the assumptions of `finrate`, if `σ(t, θ, μ) = 0` for all `t ∈ [0, T]`, `θ` and `μ`, then
every solution in `𝒮` satisfies `Z_s = 0` for almost every `s ∈ [0, T]`, almost surely, and has a
constant `K < ∞`, independent of the grid, with `Reg(τ) ≤ K (τ + ω(τ)²)` on every uniform grid. -/
def finact_zero_diffusion_rate : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)), C.σ t θ μ = 0) →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), zMat Z ω s = 0)
      ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 0 < N →
        reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
          ≤ ENNReal.ofReal K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2)

/-- Let `n = m = d = 1`, `ν = 0`, `ξ₀ ∈ L²(ℱ₀)` and let `g` be nondecreasing and `1`-Lipschitz. The
system `dX = −Y dt + (1 − Z − tanh Z) dW`, `X₀ = ξ₀`, `dY = −X dt + Z dW`, `Y_T = g(X_T)` satisfies
joint Borel measurability, Assumptions 2.2–2.5 with `L = 2`, `G = 1`, `α = 0`, `β₁ = β₂ = 1` and the
time regularity with `ω ≡ 0`, and every solution in `𝒮` has a constant `K < ∞`, independent of the
grid, with `Reg(τ) ≤ K τ` on every uniform grid. -/
def znl_rate : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 (0 : Measure E)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ), 0 < T →
    ∀ g : ℝ → ℝ, Monotone g → LipschitzWith 1 g →
    ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin 1),
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → MemLp ξ₀ 2 P →
    let C : Coeffs (0 : Measure E) 1 1 1 := satFeedbackCoeffs 1 g 0
    (JointBorel T C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T 2 C
      ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 C
      ∧ CoeffTimeRegular T C ∧ ∀ τ : ℝ, timeModulus T C τ = 0)
    ∧ ∀ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 1 → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 0 < N →
        reg (enlJoint 𝒢₀ D h𝒢₀) P (0 : Measure E) T N X Y Z U ≤ ENNReal.ofReal (K * (T / N))

end APosteriori.PaperSpec
