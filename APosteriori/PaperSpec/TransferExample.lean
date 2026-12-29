/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Setting
import APosteriori.Reg
import APosteriori.TransferExample
import APosteriori.WellPosedness.Enlarged.BrownianPart

/-!
# Transfer of a Brownian integrand to the jump integrand

These statements are not in the manuscript at `4fe69c21`. Let `C₁ = (b₁, σ₁, f₁, g₁)` be the
coefficients of a scalar system without jumps, `n = m = d = 1`, driven by the Brownian part of a
Lévy driver `D` whose mark measure `ν` has total mass one; a unit mass at one mark is a special
case. For `0 < c < min {1, β₁}` the system with `n = m = 2` and

`b = (b₁, −y₂)`, `σ = (σ₁, −z₂)`, `h = (−u₁, c z₁ − u₂)`, `f = (f₁, x₂)`, `g = (g₁, x₂)`,

initial value `(X¹_0, 0)` and `G = I₂`, driven by `D`, has the jump integrand `(0, (c/2) Z¹)`.

## Main definitions

* `APosteriori.PaperSpec.transfer_assumptions` — the assumptions of the enlarged system.
* `APosteriori.PaperSpec.transfer_solution` — the solution of the enlarged system.
* `APosteriori.PaperSpec.transfer_jump_defect` — `Reg_U(τ) = (c²/4) Reg_Z(τ)`.
* `APosteriori.PaperSpec.transfer_rate_reduction` — a first-order rate for the jump integrand of
  every such system gives one for the Brownian integrand of every scalar system without jumps.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Stability
  MVFBSDEJ.WellPosedness.BrownianPoisson APosteriori.WellPosedness.Enlarged

universe u v w

/-- If the scalar system without jumps satisfies the joint Borel measurability of §2.2 and
Assumptions 2.2, 2.3 and 2.5 with `G = 1`, a constant `L` and `α, β₁, β₂`, and
`0 < c < min {1, β₁}`, then the enlarged system satisfies them with `G = I₂` of full rank, the
constant `L + |c| + 1` and `min {α, 1}`, `min {β₁, 1} − c/2`, `min {β₂, 1}`. The coefficient time
modulus `ω(τ)` of Assumption 5.4 does not increase, so Assumption 5.4 passes to the enlarged
system. -/
def transfer_assumptions : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ),
    ∀ T : ℝ, 0 < T → ∀ (C₁ : Coeffs (0 : Measure E) 1 1 1) (ξ₁ : Ω → EuclideanSpace ℝ (Fin 1))
      (L α β₁ β₂ : ℝ),
    JointBorel T C₁ →
    Assumption22 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T C₁ ξ₁ →
    Assumption23 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T L C₁ →
    Assumption25 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ)
      α β₁ β₂ C₁ →
    ∀ c : ℝ, 0 < c → c < min 1 β₁ →
    JointBorel T (transferCoeffs ν c C₁)
      ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T (transferCoeffs ν c C₁) (fun ω => snocX (ξ₁ ω) 0)
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T (L + |c| + 1) (transferCoeffs ν c C₁)
      ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = min 2 2
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (min α 1) (min β₁ 1 - c / 2) (min β₂ 1) (transferCoeffs ν c C₁)
      ∧ (∀ τ : ℝ, timeModulus T (transferCoeffs ν c C₁) τ ≤ timeModulus T C₁ τ)
      ∧ (CoeffTimeRegular T C₁ → CoeffTimeRegular T (transferCoeffs ν c C₁))

/-- Under the same assumptions, let `(X¹, Y¹, Z¹)` be a solution of the system without jumps. The
enlarged system has a solution, and every solution of it satisfies `X = (X¹, R)`, `Y = (Y¹, R)` on
`[0, T]` almost surely, and `Z = (Z¹, 0)`, `U = (0, (c/2) Z¹)` almost everywhere, where
`dR_t = −R_t dt + ∫_E (c/2) Z¹_t Ñ(dt, de)` and `R_0 = 0`. -/
def transfer_solution : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T → ∀ (C₁ : Coeffs (0 : Measure E) 1 1 1) (ξ₁ : Ω → EuclideanSpace ℝ (Fin 1))
      (L α β₁ β₂ : ℝ),
    JointBorel T C₁ →
    Assumption22 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T C₁ ξ₁ →
    Assumption23 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T L C₁ →
    Assumption25 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ)
      α β₁ β₂ C₁ →
    ∀ c : ℝ, 0 < c → c < min 1 β₁ →
    ∀ (X₁ Y₁ : Fin 1 → ℝ → Ω → ℝ) (Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U₁ : Fin 1 → ℝ → Ω → E → ℝ),
    ContinuousSolution (brownianPart D) h𝒢₀ (indep_brownianPart D hind₀) T C₁ ξ₁ X₁ Y₁ Z₁ U₁ →
    (∃ (X Y : Fin 2 → ℝ → Ω → ℝ) (Z : Fin 2 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 2 → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T (transferCoeffs ν c C₁) (fun ω => snocX (ξ₁ ω) 0) X Y Z U)
    ∧ ∀ (X Y : Fin 2 → ℝ → Ω → ℝ) (Z : Fin 2 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 2 → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T (transferCoeffs ν c C₁) (fun ω => snocX (ξ₁ ω) 0)
        X Y Z U →
      ∃ R : ℝ → Ω → ℝ, LinearFSDEJ D (enlJoint 𝒢₀ D h𝒢₀)
          (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T
          (fun _ => 0) (fun ω s => (Set.Icc 0 T).indicator (fun s => -R s ω) s) R
          (fun _ _ _ => 0) (fun s ω _ => c / 2 * Z₁ 0 s ω 0)
        ∧ (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, X 0 t ω = X₁ 0 t ω ∧ X 1 t ω = R t ω
            ∧ Y 0 t ω = Y₁ 0 t ω ∧ Y 1 t ω = R t ω)
        ∧ (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
            Z 0 s ω 0 = Z₁ 0 s ω 0 ∧ Z 1 s ω 0 = 0
              ∧ ∀ᵐ e ∂ν, U 0 s ω e = 0 ∧ U 1 s ω e = c / 2 * Z₁ 0 s ω 0)

/-- Under the same assumptions, on every uniform grid the jump part of `Reg(τ)` of the enlarged
system is `c²/4` times the Brownian part of `Reg(τ)` of the system without jumps:
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖U_t − Ǔ_i‖²_{L²(ν)} dt
  = (c²/4) ∑_i 𝔼 ∫_{t_i}^{t_{i+1}} |Z¹_t − Ẑ¹_i|² dt`.
The conditional cell averages are taken over the filtration of the full driver on the left, and
over that of its Brownian part on the right. -/
def transfer_jump_defect : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T → ∀ (C₁ : Coeffs (0 : Measure E) 1 1 1) (ξ₁ : Ω → EuclideanSpace ℝ (Fin 1))
      (L α β₁ β₂ : ℝ),
    JointBorel T C₁ →
    Assumption22 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T C₁ ξ₁ →
    Assumption23 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T L C₁ →
    Assumption25 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ)
      α β₁ β₂ C₁ →
    ∀ c : ℝ, 0 < c → c < min 1 β₁ →
    ∀ (X₁ Y₁ : Fin 1 → ℝ → Ω → ℝ) (Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U₁ : Fin 1 → ℝ → Ω → E → ℝ),
    ContinuousSolution (brownianPart D) h𝒢₀ (indep_brownianPart D hind₀) T C₁ ξ₁ X₁ Y₁ Z₁ U₁ →
    ∀ (X Y : Fin 2 → ℝ → Ω → ℝ) (Z : Fin 2 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 2 → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T (transferCoeffs ν c C₁) (fun ω => snocX (ξ₁ ω) 0) X Y Z U →
    ∀ N : ℕ, cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
      = ENNReal.ofReal (c ^ 2 / 4)
        * cellDefect (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T N (zMat Z₁)

/-- Fix a Lévy driver `D` with `d = 1` and a mark measure of total mass one, and a horizon `T`.
Suppose that every system with `n = m = 2` and `G = I₂` driven by `D` that satisfies the joint Borel
measurability of §2.2, Assumptions 2.2, 2.3 and 2.5 and `ω(τ) ≤ K τ^{1/2}` has a jump part of
`Reg(τ)` of order `τ`. Then every scalar system without jumps driven by the Brownian part of `D`
that satisfies the same conditions with `G = 1` and `β₁ > 0` has a Brownian part of `Reg(τ)` of
order `τ`. -/
def transfer_rate_reduction : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    [MeasurableSpace.CountablyGenerated E] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    (∀ (C : Coeffs ν 2 2 1) (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (L α β₁ β₂ K : ℝ),
      JointBorel T C →
      Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
      Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 2) (Fin 2) ℝ) α β₁ β₂ C →
      (∀ τ : ℝ, 0 < τ → timeModulus T C τ ≤ ENNReal.ofReal (K * √τ)) →
      ∀ (X Y : Fin 2 → ℝ → Ω → ℝ) (Z : Fin 2 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 2 → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
      ∃ K' : ℝ, ∀ N : ℕ, cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (uFib ν U)
        ≤ ENNReal.ofReal (K' * (T / N))) →
    ∀ (C₁ : Coeffs (0 : Measure E) 1 1 1) (ξ₁ : Ω → EuclideanSpace ℝ (Fin 1)) (L α β₁ β₂ K : ℝ),
      0 < β₁ →
      JointBorel T C₁ →
      Assumption22 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T C₁ ξ₁ →
      Assumption23 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T L C₁ →
      Assumption25 (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ)
        α β₁ β₂ C₁ →
      (∀ τ : ℝ, 0 < τ → timeModulus T C₁ τ ≤ ENNReal.ofReal (K * √τ)) →
      ∀ (X₁ Y₁ : Fin 1 → ℝ → Ω → ℝ) (Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U₁ : Fin 1 → ℝ → Ω → E → ℝ),
      ContinuousSolution (brownianPart D) h𝒢₀ (indep_brownianPart D hind₀) T C₁ ξ₁
        X₁ Y₁ Z₁ U₁ →
      ∃ K' : ℝ, ∀ N : ℕ, cellDefect (enlJoint 𝒢₀ (brownianPart D) h𝒢₀) P T N (zMat Z₁)
        ≤ ENNReal.ofReal (K' * (T / N))

end APosteriori.PaperSpec
