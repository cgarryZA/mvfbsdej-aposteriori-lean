/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.Examples

/-!
# The node hypotheses of the discrete estimate at the linear benchmark

The discrete two-sided estimate for the coefficients of the model asks of the coefficients `C`
the joint Borel measurability of §2.2, the node conditions `NodeHyps` on the grid, and constants
`α, β₁, β₂` satisfying the rank clauses of Assumption 2.5, for a coupling matrix `G` of full rank.
The linear benchmark of §6.1.1,

`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h = h₀ − β₁ Gᵀ U`,
`f = β₂ G X + c̄ G 𝔼X`, `g = G X + Ḡ G 𝔼X`,

meets all three over any filtered probability space, for a horizon `T > 0`, on the uniform grid
with any number of steps, under the hypotheses of Remark D.1: `G` of full rank, `β₁ > 0`,
`β₂ ≥ 0` with `β₂ > 0` when `m > n`, `Ḡ ≥ 0` and `ā² c_G / 4 < (β₂ + c̄) β₁`. The constants are
`L = max(benchLip, benchLipT)`, `α = 1` and `min(β₁, λ), min(β₂, λ)` with `λ = benchFloor > 0`.

## Main statements

* `bench_nodeHyps` — the joint Borel measurability of §2.2, the rank clauses and `NodeHyps` on every
  grid for the benchmark.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **The coefficient hypotheses of the discrete estimate hold at the linear benchmark**: over any
filtered probability space, for a horizon `T > 0` and under the hypotheses of Remark D.1, the
benchmark satisfies the joint Borel measurability of §2.2, its constants `1, min(β₁, λ),
min(β₂, λ)`, `λ = benchFloor`, satisfy the rank clauses of Assumption 2.5, and `NodeHyps` holds on
the uniform grid with any number `N` of steps, with `G`, `L = max(benchLip, benchLipT)` and these
constants. -/
theorem bench_nodeHyps (hT : 0 < T) (hG : G.rank = min m n) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hβ₂m : n < m → 0 < β₂) (hGbar : 0 ≤ Gbar)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁) :
    JointBorel T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ Constants n m 1 (min β₁ (benchFloor G abar cbar β₁ β₂))
          (min β₂ (benchFloor G abar cbar β₁ β₂))
      ∧ ∀ N, NodeHyps ℱ P T N G
          (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar)) 1
          (min β₁ (benchFloor G abar cbar β₁ β₂)) (min β₂ (benchFloor G abar cbar β₁ β₂))
          (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  obtain ⟨hJ, -, h23, h25, -, hreg, -⟩ := bench_assumptionsB (ℱ := ℱ) (P := P) (σ₀ := σ₀)
    (h₀ := h₀) hT hG hβ₁ hβ₂ hβ₂m hGbar hdet 0
  exact ⟨hJ, h25.constants, nodeHyps_of_assumptions hT hJ h23 h25 hreg⟩

end APosteriori.Spec
