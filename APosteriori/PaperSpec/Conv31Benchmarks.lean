/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppDAdmissibility
import APosteriori.PaperSpec.AppDBenchAdmiss
import APosteriori.PaperSpec.Sec8NonlinearMean

/-!
# Convention 3.1 of the a-posteriori paper: the benchmark hypotheses at every time

Statement and equation numbers refer to the a-posteriori paper at `3abc637a`. Convention 3.1 ends
"For the benchmark coefficients in this paper, the conditions hold for every `t ∈ [0, T]`", the
conditions being the Lipschitz and monotonicity inequalities: the interior conditions of
Assumptions 2.3 and 2.5 hold at every time of `[0, T]`, the endpoint included, with the constants
of the benchmark, and the terminal conditions hold. The benchmarks are
the linear family of §6.1.1 (Remark D.1), the inventory model of §6.2.4 (Appendix D.2), the
full-tuple-law variant of §6.1.2, the sine-terminal benchmark of §6.1.3 and the benchmark with
nonlinear mean dependence of §6.2.2, under the parameter conditions and with the constants of
`rem_joint_admiss`, `app_inventory_admissible`, `sec8_fulllaw_admiss`, `sec8_sine_admiss` and
`sec8_nonlinmean_admiss`.

## Main definitions

* `APosteriori.PaperSpec.rem_joint_admiss_every_t` — the linear benchmark family.
* `APosteriori.PaperSpec.app_inventory_admissible_every_t` — the inventory benchmark.
* `APosteriori.PaperSpec.sec8_fulllaw_admiss_every_t` — the full-tuple-law variant.
* `APosteriori.PaperSpec.sec8_sine_admiss_every_t` — the sine-terminal benchmark.
* `APosteriori.PaperSpec.sec8_nonlinmean_admiss_every_t` — the benchmark with nonlinear mean
  dependence.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v

/-- Convention 3.1 for the linear benchmark family of §6.1.1: over every filtered probability
space, for `n, m ≥ 1`, `T > 0`, `G` of full rank, `β₁ > 0`, `β₂, c̄, Ḡ ≥ 0` (`β₂ > 0` when `n < m`)
and the determinant condition, with the constants `L`, `λ_min` of Remark D.1, the benchmark
satisfies Assumption 2.3 with `L` and Assumption 2.5 with `G`, `α = 1`, `min(β₁, λ_min)`,
`min(β₂, λ_min)`, and their interior conditions hold at every `t ∈ [0, T]`. -/
def rem_joint_admiss_every_t : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (T : ℝ), 0 < n → 0 < m → 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    G.rank = min m n → 0 < β₁ → 0 ≤ β₂ → (n < m → 0 < β₂) →
    0 ≤ cbar → 0 ≤ Gbar → abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ →
    let C := benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀
    let lam := benchLambdaMin G abar cbar β₁ β₂
    let L := max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))
      (max (|abar| + |cbar| * ‖GX G‖) (‖GX G‖ * max 1 |Gbar|))
    Assumption23 ℱ P T L C ∧ Assumption25 ℱ P T G 1 (min β₁ lam) (min β₂ lam) C ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipInteriorAt ℱ P t L C ∧ Mono27At ℱ P t G (min β₁ lam) (min β₂ lam) C

/-- Convention 3.1 for the inventory benchmark of Appendix D.2: over every filtered probability
space, for `n ≥ 1`, `T > 0`, `R, Q, Q̄, Q_T, Q̄_T > 0`, with `L = max(inventoryLip, inventoryLipT)`,
the benchmark satisfies Assumption 2.3 with `L` and Assumption 2.5 with `G = 1`,
`α = min(Q_T, Q̄_T)`, `β₁ = 0`, `β₂ = min(Q, Q̄)`, and their interior conditions hold at every
`t ∈ [0, T]`. -/
def app_inventory_admissible_every_t : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n d : ℕ) (T κ abar R Q Qbar QT QbarT : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    0 < n → 0 < T → 0 < R → 0 < Q → 0 < Qbar → 0 < QT → 0 < QbarT →
    let C := inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀
    let L := max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT)
    Assumption23 ℱ P T L C ∧
    Assumption25 ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) (min QT QbarT) 0 (min Q Qbar) C ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipInteriorAt ℱ P t L C ∧ Mono27At ℱ P t (1 : Matrix (Fin n) (Fin n) ℝ) 0 (min Q Qbar) C

/-- Convention 3.1 for the full-tuple-law variant of §6.1.2: over every filtered probability space
and finite mark measure, for `T > 0`, `β₁, β₂ > 0`, `ν(E) > 0` and a positive definite `4 × 4`
dissipation matrix at `c_G = 1`, with
`L = max(β₁ + β₂ + |λ_X| + |λ_Y| + |λ_Z| + |λ_U| ν(E)^{1/2}, 1)`, the variant satisfies
Assumption 2.3 with `L`, and for some `β̂₁, β̂₂ > 0` Assumption 2.5 with `G = 1`, `α = 1`,
`β̂₁, β̂₂`, the interior conditions of both holding at every `t ∈ [0, T]`. -/
def sec8_fulllaw_admiss_every_t : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (T β₁ β₂ lX lY lZ lU : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    0 < T → 0 < β₁ → 0 < β₂ → 0 < ν.real Set.univ →
    (fulllawDissipation β₁ β₂ (ν.real Set.univ) 1 lX lY lZ lU).PosDef →
    let C := correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀
    let L := max (β₁ + β₂ + (|lX| + |lY| + |lZ| + |lU| * √(ν.real Set.univ))) 1
    Assumption23 ℱ P T L C ∧
    ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧
      Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 b₁ b₂ C ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        LipInteriorAt ℱ P t L C ∧ Mono27At ℱ P t (1 : Matrix (Fin 1) (Fin 1) ℝ) b₁ b₂ C

/-- Convention 3.1 for the sine-terminal benchmark of §6.1.3: over every filtered probability
space, for `T > 0`, `ε, k ≥ 0`, `α = a − εk > 0` and `β₂ > 0`, with `L = max(β₂, a + εk)`, the
benchmark satisfies Assumption 2.3 with `L` and Assumption 2.5 with `G = 1`, `α`, `β₁ = 0`, `β₂`,
and their interior conditions hold at every `t ∈ [0, T]`. -/
def sec8_sine_admiss_every_t : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (T β₂ a ε k : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    0 < T → 0 ≤ ε → 0 ≤ k → 0 < a - ε * k → 0 < β₂ →
    let C := sineCoeffs ν β₂ a ε k σ₀ h₀
    let L := max β₂ (a + ε * k)
    Assumption23 ℱ P T L C ∧
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (a - ε * k) 0 β₂ C ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipInteriorAt ℱ P t L C ∧ Mono27At ℱ P t (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 β₂ C

/-- Convention 3.1 for the benchmark with nonlinear mean dependence of §6.2.2: over every filtered
probability space and finite mark measure, for `T > 0` and `λ ≥ 0`, with `L = 1 + 2λ` and the floor
`λ̂ = 1 + (1 − √2) / 10`, the benchmark satisfies Assumption 2.3 with `L` and Assumption 2.5 with
`G = 1`, `α = 1`, `β₁ = β₂ = λ̂`, and their interior conditions hold at every `t ∈ [0, T]`. -/
def sec8_nonlinmean_admiss_every_t : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] (T lam : ℝ), 0 < T → 0 ≤ lam →
    let C := nonlinMeanCoeffs ν lam
    let lamF := 1 + (1 - Real.sqrt 2) / 10
    Assumption23 ℱ P T (1 + 2 * lam) C ∧
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 lamF lamF C ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipInteriorAt ℱ P t (1 + 2 * lam) C ∧
        Mono27At ℱ P t (1 : Matrix (Fin 1) (Fin 1) ℝ) lamF lamF C

end APosteriori.PaperSpec
