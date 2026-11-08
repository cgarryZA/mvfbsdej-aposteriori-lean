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

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. Convention 3.1 ends
"For the benchmark coefficients in this paper, the conditions hold for every `t ∈ [0, T]`", the
conditions being the Lipschitz and monotonicity inequalities: the interior conditions of
Assumptions 2.3 and 2.5 hold at every time of `[0, T]`, the endpoint included, with the constants
of the benchmark, and the terminal conditions hold. The benchmark is
the linear family of §6.1.1 (Remark D.1), under the parameter conditions and with the constants
of `rem_joint_admiss`.

## Main definitions

* `APosteriori.PaperSpec.rem_joint_admiss_every_t` — the linear benchmark family.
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
space, for `n, m ≥ 1`, `T > 0`, `G` of full rank, `β₁ > 0`, `β₂, Ḡ ≥ 0` (`β₂ > 0` when `n < m`)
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
    0 ≤ Gbar → abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ →
    let C := benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀
    let lam := benchLambdaMin G abar cbar β₁ β₂
    let L := max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))
      (max (|abar| + |cbar| * ‖GX G‖) (‖GX G‖ * max 1 |Gbar|))
    Assumption23 ℱ P T L C ∧ Assumption25 ℱ P T G 1 (min β₁ lam) (min β₂ lam) C ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipInteriorAt ℱ P t L C ∧ Mono27At ℱ P t G (min β₁ lam) (min β₂ lam) C

end APosteriori.PaperSpec
