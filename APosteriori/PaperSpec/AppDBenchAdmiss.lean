/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.FullTuple
import APosteriori.Spec.SineExamples
import APosteriori.PaperSpec.AppD

/-!
# Joint admissibility of the full-tuple-law and sine-terminal benchmarks

Convention 3.1 states that every concrete coefficient of the paper is time-regular and meets the
hypotheses at every `t ∈ [0, T]`, and Assumption C.1 that every benchmark coefficient is globally
Lipschitz in its measure argument. For the full-tuple-law variant of §8.1.2
(`correctedFullTupleCoeffs`) and the sine-terminal benchmark of §8.1.3 (`sineCoeffs`) the
statements below give, under each benchmark's parameter conditions, one set of data serving
the joint Borel measurability of §2.3, Assumptions 2.2, 2.3 and 2.5, Convention 3.1 on every grid,
Assumption C.1 and the zero time modulus, as Remark D.4 does for the linear benchmark.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v

/-- §8.1.2, Remark D.3, Convention 3.1 and Assumption C.1 for the full-tuple-law variant: for
`β₁, β₂ > 0`, `ν(E) > 0` and a positive definite `4 × 4` dissipation matrix at `c_G = 1`, with
`L = max(β₁ + β₂ + |λ_X| + |λ_Y| + |λ_Z| + |λ_U| ν(E)^{1/2}, 1)`, the variant satisfies the joint
Borel measurability of §2.3, Assumption 2.2, Assumption 2.3 with `L`, Assumption 2.5 with `G = 1`,
`α = 1` and some `β̂₁, β̂₂ > 0`, Convention 3.1 on every grid with `G`, `L`, `β̂₁, β̂₂`, Assumption
C.1 with `L_μ = L`, and has time modulus `ω ≡ 0`. -/
def sec8_fulllaw_admiss : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (T β₁ β₂ lX lY lZ lU : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    0 < T → 0 < β₁ → 0 < β₂ → 0 < ν.real Set.univ →
    (fulllawDissipation β₁ β₂ (ν.real Set.univ) 1 lX lY lZ lU).PosDef →
    StronglyMeasurable[ℱ 0] ξ₀ → MemLp ξ₀ 2 P →
    let C := correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀
    let L := max (β₁ + β₂ + (|lX| + |lY| + |lZ| + |lU| * √(ν.real Set.univ))) 1
    JointBorel T C ∧ Assumption22 ℱ P T C ξ₀ ∧ Assumption23 ℱ P T L C ∧
    (∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧
      Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 b₁ b₂ C ∧
      ∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ) L b₁ b₂ C) ∧
    AssumptionC1 T L C ∧ (∀ τ, timeModulus T C τ = 0)

/-- §8.1.3, Convention 3.1 and Assumption C.1 for the sine-terminal benchmark: for `ε, k ≥ 0`,
`α = a − εk > 0` and `β₂ > 0`, with `L = max(β₂, a + εk)`, the benchmark satisfies the joint Borel
measurability of §2.3, Assumption 2.2, Assumption 2.3 with `L`, Assumption 2.5 with `G = 1`, `α`,
`β₁ = 0` and `β₂`, Convention 3.1 on every grid with `G`, `L`, `0, β₂`, Assumption C.1 with
`L_μ = L`, and has time modulus `ω ≡ 0`. -/
def sec8_sine_admiss : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (T β₂ a ε k : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    0 < T → 0 ≤ ε → 0 ≤ k → 0 < a - ε * k → 0 < β₂ →
    StronglyMeasurable[ℱ 0] ξ₀ → MemLp ξ₀ 2 P →
    let C := sineCoeffs ν β₂ a ε k σ₀ h₀
    let L := max β₂ (a + ε * k)
    JointBorel T C ∧ Assumption22 ℱ P T C ξ₀ ∧ Assumption23 ℱ P T L C ∧
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - ε * k) 0 β₂ C ∧
    (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ) L 0 β₂ C) ∧
    AssumptionC1 T L C ∧ (∀ τ, timeModulus T C τ = 0)

end APosteriori.PaperSpec
