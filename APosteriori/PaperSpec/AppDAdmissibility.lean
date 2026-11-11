/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.RemD4Printed
import APosteriori.Spec.FullTuple
import APosteriori.Spec.InventoryExamples
import APosteriori.PaperSpec.AppD
import APosteriori.PaperSpec.Sec4

/-!
# Appendix D of the a-posteriori paper: the hypotheses of the benchmarks

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The statements are
about the coefficient systems of the benchmarks, the inventory benchmark with its adjoint mean term;
the monotonicity constants of the linear benchmark are those of Remark D.1. The feedback parameters
named `β₁, β₂` of `benchCoeffs` and `correctedFullTupleCoeffs` are the printed `κ_F, κ_B`; the
constants of (A4) printed as `β₁, β₂` in Remarks D.1 and D.2 are the arguments of `Assumption25`.
The eigenvalues of Remark D.2 are in `APosteriori.PaperSpec.AppD`.

## Main definitions

* `APosteriori.PaperSpec.rem_direct_benchmark_mono` — Remark D.1.
* `APosteriori.PaperSpec.fulllaw_certificate_assumption25` — Remark D.2 and §6.1.2.
* `APosteriori.PaperSpec.rem_joint_admiss` — Remark D.1.
* `APosteriori.PaperSpec.rem_joint_admiss_lipschitz` — Remark D.1, the Lipschitz constants and
  `ω ≡ 0` without the monotonicity hypotheses.
* `APosteriori.PaperSpec.sec8_benchmark_projector` — §6.1.1, the projector `G⁺G`.
* `APosteriori.PaperSpec.app_inventory_pairing`, `app_inventory_without_adjoint`,
  `app_inventory_admissible` — Appendix D.2.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Remark D.1, the remaining hypotheses of the linear benchmark ("so (A2) holds with
`L := max{β₁‖G‖, β₂‖G‖, |ā| + |c̄|‖G‖, ‖G‖ max{1, |Ḡ|}}`"; "With the tuple fixed, only `b, f, g`
change with the law, so (A6) holds with `L_μ := max{|ā|, |c̄|‖G‖, |Ḡ|‖G‖}`"; "Time
independence gives Convention 3.1 at every node and `ω ≡ 0`"): for `T > 0`, `G` of full rank,
`β₁ > 0`, `β₂ ≥ 0` with `β₂ > 0` when `m > n`, `Ḡ ≥ 0` and the determinant condition
`(β₂ + c̄) β₁ > ā² c_G / 4`, the smallest eigenvalue `λ_min` of
`M = [[β₂ + c̄, −|ā|√c_G/2], [−|ā|√c_G/2, β₁]]` is positive and the linear benchmark satisfies
(A2) with that `L`, (A4) with `α = 1`, `min(β₁, λ_min)` and `min(β₂, λ_min)`,
Convention 3.1 on every grid, (A6) with `L_μ = max{|ā|, |c̄|‖G‖, |Ḡ|‖G‖}`, and
`ω ≡ 0`. -/
def rem_joint_admiss : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (n m d : ℕ) (T : ℝ), 0 < n → 0 < m → 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    G.rank = min m n → 0 < β₁ → 0 ≤ β₂ → (n < m → 0 < β₂) →
    0 ≤ Gbar → abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ →
    let C := benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀
    let lam := benchLambdaMin G abar cbar β₁ β₂
    let L := max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))
      (max (|abar| + |cbar| * ‖GX G‖) (‖GX G‖ * max 1 |Gbar|))
    0 < lam ∧ Assumption23 ℱ P T L C ∧
    Assumption25 ℱ P T G 1 (min β₁ lam) (min β₂ lam) C ∧
    (∀ N, Convention31 ℱ P T N G L (min β₁ lam) (min β₂ lam) C) ∧
    AssumptionC1 T (max |abar| (max (|cbar| * ‖GX G‖) (|Gbar| * ‖GX G‖))) C ∧
    (∀ τ, timeModulus T C τ = 0)

/-- Remark D.1, the Lipschitz constants of the linear benchmark and `ω ≡ 0`, which the remark
derives with no monotonicity hypothesis ("For the remaining hypotheses, the mean map satisfies …
so (A2) holds with `L := max{β₁‖G‖, β₂‖G‖, |ā| + |c̄|‖G‖, ‖G‖ max{1, |Ḡ|}}`"; "With the
tuple fixed, only `b, f, g` change with the law, so (A6) holds with
`L_μ := max{|ā|, |c̄|‖G‖, |Ḡ|‖G‖}`"; "Time independence gives … `ω ≡ 0`"). The printed `L` carries
`β₁‖G‖` and `β₂‖G‖` rather than `|β₁|‖G‖` and `|β₂|‖G‖`, so it is a Lipschitz constant for
`β₁, β₂ ≥ 0`, a range containing the parameters of the benchmark (`β₁ > 0`), and that is the only
hypothesis on the parameters: for `n, m ≥ 1`, `T > 0`, every coupling matrix `G`, all `ā, c̄, Ḡ`,
all floors `σ₀, h₀` and `β₁, β₂ ≥ 0`, the linear benchmark satisfies (A2) with `L`,
(A6) with `L_μ`, and `ω ≡ 0`. -/
def rem_joint_admiss_lipschitz : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (n m d : ℕ) (T : ℝ), 0 < n → 0 < m → 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    0 ≤ β₁ → 0 ≤ β₂ →
    let C := benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀
    let L := max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))
      (max (|abar| + |cbar| * ‖GX G‖) (‖GX G‖ * max 1 |Gbar|))
    Assumption23 ℱ P T L C ∧
    AssumptionC1 T (max |abar| (max (|cbar| * ‖GX G‖) (|Gbar| * ‖GX G‖))) C ∧
    (∀ τ, timeModulus T C τ = 0)

/-- Remark D.1, Sylvester's criterion and the monotonicity of the linear benchmark ("By
Sylvester's criterion, `M` is positive definite if and only if `κ_B + c̄ > 0`,
`(κ_B + c̄)κ_F > ¼ā²c_G`"; "When `M` is positive definite, the last term is at most
`−λ_min(M)(a² + y²)`, so Assumption (A4) holds with `β₁ = min{κ_F, λ_min(M)}`,
`β₂ = min{κ_B, λ_min(M)}`, `α = 1`, provided `κ_B ≥ 0`, with `κ_B > 0` when `m > n`, and
`ḡ ≥ 0`"), with `β₁ = κ_F`, `β₂ = κ_B` and `Ḡ = ḡ` below, for
`M = [[β₂ + c̄, −|ā|√c_G/2], [−|ā|√c_G/2, β₁]]`. For every `G` with
`c_G = s_min(G)⁻²` and all `ā, c̄, β₁, β₂`, the matrix `M` is positive definite exactly when
`β₂ + c̄ > 0` and `(β₂ + c̄) β₁ > ā² c_G / 4`; and over a filtered probability space, for `T > 0`,
`G` of full rank, `β₁ > 0`, `β₂ ≥ 0` with `β₂ > 0` when `m > n`, `Ḡ ≥ 0` and the determinant
condition, which with `β₁ > 0` is the positive definiteness of `M`, the smallest eigenvalue
`λ_min` of `M` is positive and the linear benchmark satisfies (A4) with `α = 1`,
`min(β₁, λ_min)` and `min(β₂, λ_min)`. -/
def rem_direct_benchmark_mono : Prop :=
  (∀ (n m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar β₁ β₂ : ℝ),
    ((!![β₂ + cbar, -|abar| * Real.sqrt ((sMin G ^ 2)⁻¹) / 2;
      -|abar| * Real.sqrt ((sMin G ^ 2)⁻¹) / 2, β₁] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ↔
      (0 < β₂ + cbar ∧ abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁)))
  ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (n m d : ℕ) (T : ℝ), 0 < n → 0 < m → 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν),
    G.rank = min m n → 0 < β₁ → 0 ≤ β₂ → (n < m → 0 < β₂) →
    0 ≤ Gbar → abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ →
    let lam := benchLambdaMin G abar cbar β₁ β₂
    0 < lam ∧
    Assumption25 ℱ P T G 1 (min β₁ lam) (min β₂ lam)
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)

/-- §6.1.1, the projector `G⁺G`: it is idempotent and self-adjoint, has norm at most one and
satisfies `G (G⁺G x) = G x`, and `G⁺G x` depends on `x` only through `G x`, so the mean coupling
`ā G⁺G 𝔼X` of the drift factors through `G`. -/
def sec8_benchmark_projector : Prop :=
  ∀ n m : ℕ, ∀ (G : Matrix (Fin m) (Fin n) ℝ),
    (kerPerpProj G).comp (kerPerpProj G) = kerPerpProj G ∧
    ContinuousLinearMap.adjoint (kerPerpProj G) = kerPerpProj G ∧
    (∀ x, ‖kerPerpProj G x‖ ≤ ‖x‖ ∧ GX G (kerPerpProj G x) = GX G x) ∧
    ∀ x y, GX G x = GX G y → kerPerpProj G x = kerPerpProj G y

/-- Remark D.2 and §6.1.2 ("The direct construction of Remark D.1 extends to the full-tuple
benchmark"): for the full-tuple-law benchmark with `κ_F = β₁ > 0`, `κ_B = β₂ > 0`, `G = 1` and a
finite mark measure of positive mass, if the `4 × 4` dissipation matrix is positive definite, then
(A4) holds with `α = 1` and some positive constants `b₁, b₂`. -/
def fulllaw_certificate_assumption25 : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (T β₁ β₂ lX lY lZ lU : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    0 < β₁ → 0 < β₂ → 0 < ν.real Set.univ →
    (fulllawDissipation β₁ β₂ (ν.real Set.univ) 1 lX lY lZ lU).PosDef →
    ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧
      Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 b₁ b₂
        (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀)

/-- Appendix D.2: the inventory benchmark satisfies the standing assumptions, with no restriction
on the crowding parameters `κ` and `ā` ("The benchmark satisfies (A1)–(A4), so
Theorem 4.1 applies"; "Take `G = 1` (`n = m = d = 1`; (A3) holds with `c_G = 1`)"). For
`n ≥ 1`, `T > 0`, `R, Q, Q̄, Q_T, Q̄_T > 0` and every square-integrable `ℱ₀`-measurable `ξ₀`, with
`L = max(inventoryLip, inventoryLipT)`, the inventory coefficients satisfy the joint Borel
measurability of §2.2, (A1) with `ξ₀`, (A2) with `L`, (A4) with
`G = 1`, `α = min(Q_T, Q̄_T)`, `β₁ = 0`, `β₂ = min(Q, Q̄)`, where `G = 1` satisfies (A3)
(`rank G = min(n, n)`) with `c_G = s_min(G)⁻² = 1`, Convention 3.1 on every grid with these
constants, (A6) with `L_μ = L` and the time regularity of (A5). -/
def app_inventory_admissible : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (n d : ℕ) (T κ abar R Q Qbar QT QbarT : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    0 < n → 0 < T → 0 < R → 0 < Q → 0 < Qbar → 0 < QT → 0 < QbarT →
    StronglyMeasurable[ℱ 0] ξ₀ → MemLp ξ₀ 2 P →
    let C := inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀
    let L := max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT)
    JointBorel T C ∧ Assumption22 ℱ P T C ξ₀ ∧ Assumption23 ℱ P T L C ∧
    Assumption25 ℱ P T (1 : Matrix (Fin n) (Fin n) ℝ) (min QT QbarT) 0 (min Q Qbar) C ∧
    (1 : Matrix (Fin n) (Fin n) ℝ).rank = min n n ∧
    (sMin (1 : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ = 1 ∧
    (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin n) (Fin n) ℝ) L 0 (min Q Qbar) C) ∧
    AssumptionC1 T L C ∧ CoeffTimeRegular T C

/-- Appendix D.2: exact cancellation of both drift/adjoint cross terms and the remaining
variance/mean decomposition, for the scalar inventory model. -/
def app_inventory_pairing : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x y : Ω → ℝ) (κ abar R Q Qbar : ℝ), MemLp x 2 P → MemLp y 2 P →
    let mx := ∫ ω, x ω ∂P
    let my := ∫ ω, y ω ∂P
    (∫ ω, (-κ * x ω - abar * mx - y ω / R) * y ω +
      (κ * y ω + abar * my - Q * (x ω - mx) - Qbar * mx) * x ω ∂P) =
      -Q * (∫ ω, (x ω - mx) ^ 2 ∂P) - R⁻¹ * (∫ ω, (y ω - my) ^ 2 ∂P)
        - Qbar * mx ^ 2 - R⁻¹ * my ^ 2

/-- Appendix D.2, the inventory model without the adjoint mean term ("without this cancellation an
additional restriction on `ā` would be required"): for `R, Q̄, T > 0` and `ā² ≥ 4 Q̄ / R`, the
scalar inventory coefficients without the adjoint term fail (A4) with `G = 1` for every
`α, β₁, β₂`. -/
def app_inventory_without_adjoint : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
     (T κ abar R Q Qbar QT QbarT : ℝ)
      (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν),
    0 < T → 0 < R → 0 < Qbar → 4 * Qbar / R ≤ abar ^ 2 →
    ∀ α β₁ β₂ : ℝ,
      ¬ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) α β₁ β₂
        (inventoryCoeffsNoAdjoint ν κ abar R Q Qbar QT QbarT σ₀ h₀)

end APosteriori.PaperSpec
