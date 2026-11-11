/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8BenchmarkStateLaw
import APosteriori.BenchmarkStateLaw
import APosteriori.BenchmarkGrowth

/-!
# §6.1.1 of the a-posteriori paper: the mean field of the linear benchmark, proof

## Main statements

* `APosteriori.Acceptance.sec8_benchmark_state_law` — the benchmark is the lift of state-law
  coefficients that read the state law only through its barycentre.
* `APosteriori.Acceptance.sec8_benchmark_state_law_hypotheses` — the hypotheses hold at the
  scalar benchmark with the parameters of Remark D.1, whose coefficients are nonzero and read the
  law.
-/

open MeasureTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori MVFBSDEJ.Law
    APosteriori.Law

universe v

/-- §6.1.1, the mean field enters only through the state mean. -/
theorem sec8_benchmark_state_law : APosteriori.PaperSpec.sec8_benchmark_state_law.{v} := by
  intro E _ ν _ _ n m d G abar cbar Gbar β₁ β₂ σ₀ h₀
  exact benchCoeffs_eq_ofStateLaw ν G abar cbar Gbar β₁ β₂ σ₀ h₀

attribute [local instance] measurableSingletonClass_tupleH

/-- **The hypotheses of `sec8_benchmark_state_law` hold at the linear benchmark, whose
coefficients are nonzero and read the law.** With one mark, `ν = δ₀` on `ℝ` (`ν(ℝ) = 1`), the
measure is σ-finite on a countably generated space. At the scalar benchmark `n = m = d = 1`,
`G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`, `σ₀ = h₀ = 1/2` and `θ = 0`, the drift and the
generator at the law `δ_{(e₁, 0, 0, 0)}` differ from those at `δ₀`, the terminal datum at `δ_{e₁}`
differs from that at `δ₀`, and `σ`, `h` at the origin are nonzero. -/
theorem sec8_benchmark_state_law_hypotheses :
    let C := benchCoeffs (d := 1) (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 5) (1 / 5) (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
      (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single 0 (1 / 2)))
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    SigmaFinite (Measure.dirac (0 : ℝ)) ∧ MeasurableSpace.CountablyGenerated ℝ
      ∧ Measure.dirac (0 : ℝ) Set.univ = 1
      ∧ C.b 0 0 (P2.dirac ((e, 0, 0, 0) : TupleH (Measure.dirac (0 : ℝ)) 1 1 1))
        ≠ C.b 0 0 (P2.dirac 0)
      ∧ C.f 0 0 (P2.dirac ((e, 0, 0, 0) : TupleH (Measure.dirac (0 : ℝ)) 1 1 1))
        ≠ C.f 0 0 (P2.dirac 0)
      ∧ C.g 0 (P2.dirac e) ≠ C.g 0 (P2.dirac 0)
      ∧ C.σ 0 0 (P2.dirac 0) ≠ 0 ∧ C.h 0 0 (P2.dirac 0) ≠ 0 := by
  intro C e
  refine ⟨inferInstance, inferInstance, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [C, benchCoeffs, tupleMean_dirac, kerPerpProj_one, e]
  · simp [C, benchCoeffs, tupleMean_dirac, GX_one, e]
  · simp [C, benchCoeffs, barycentre, P2.dirac, GX_one, e]
  · simp [C, benchCoeffs]
  · simp only [C, benchCoeffs, Prod.snd_zero, map_zero, smul_zero, sub_zero]
    intro h
    have hn : ‖Lp.const 2 (Measure.dirac (0 : ℝ))
        (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))‖ = 0 := by
      rw [h, norm_zero]
    rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top] at hn
    norm_num at hn

end APosteriori.Acceptance
