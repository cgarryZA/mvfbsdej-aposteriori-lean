/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Acceptance.FiniteActivityRate
import APosteriori.PaperSpec.SaturatedConstant
import APosteriori.SlopeChain.ExplicitRate

/-!
# The explicit constant for a diffusion that is nonlinear in `z`: proof

## Main statements

* `APosteriori.Acceptance.znl_constant` — `Reg_Z(τ) ≤ 2 z_*² τ` with `2 z_* + tanh z_* = 1`.
* `APosteriori.Acceptance.znl_constant_hypotheses` — an instance with a solution.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.Law
  APosteriori.CoupledFBSDEJ

universe u v w

/-- The scalar system with `σ = 1 − z − tanh z` satisfies `Reg_Z(τ) ≤ 2 z_*² τ` on every uniform
grid, where `2 z_* + tanh z_* = 1` and `2 z_*² < 0.228`. -/
theorem znl_constant : APosteriori.PaperSpec.znl_constant.{u, v, w} := by
  refine ⟨Slope.zstar, fun z => ⟨Slope.eq_zstar, fun h => h ▸ Slope.zstar_spec⟩, Slope.zstar_pos,
    Slope.two_mul_zstar_sq_lt Slope.zstar_spec, ?_⟩
  intro Ω 𝒢₀ mΩ E _ _ P _ D h𝒢₀ hind₀ T hT g hgm hgL ξ₀ hξm hξ C
  obtain ⟨hA, hreg⟩ :=
    znl_rate.{u, v, w} 𝒢₀ P D h𝒢₀ hind₀ T hT g hgm hgL ξ₀ hξm hξ
  refine ⟨hA, fun X Y Z U hsol => ⟨fun N hN => ?_, hreg X Y Z U hsol⟩⟩
  obtain ⟨hJ, h22, h23, hG, h25, hCt, -⟩ := hA
  obtain ⟨τ₁, c, K, hτ₁, -, -, hK, H⟩ := finrate_cont_rate.{u, v, w} 𝒢₀ (0 : Measure E) 1 1 1 P D
    h𝒢₀ hind₀ one_pos one_pos one_pos T hT 2 0 1 1 1 C ξ₀ hJ h22 h23 hG h25 hCt
    (Or.inr (timeIndependent_satFeedback T)) X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  refine SlopeChain.cellDefect_zMat_le_zstar (hind₀ := hind₀) (K₁ := K.toReal) hT hgm hgL hξm hξ
    h.toPaperWeakTuple hτ₁ ENNReal.toReal_nonneg (fun M _ hτ hM Θ => ?_) hN
  rw [ENNReal.ofReal_toReal hK.ne]
  exact (H M hτ hM Θ).2

/-- **The hypotheses of `znl_constant` are satisfiable.** With `g(x) = max x 0`, which is
nondecreasing and `1`-Lipschitz, `ξ₀ = 0` and `T = 1`, the system has a solution in `𝒮` over some
probability space, and it satisfies `Reg_Z(1 / N) ≤ 2 z² / N` for the `z` with
`2 z + tanh z = 1`. -/
theorem znl_constant_hypotheses :
    Monotone (fun x : ℝ => max x 0) ∧ LipschitzWith 1 (fun x : ℝ => max x 0)
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (0 : Measure ℝ))
        (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P)
        (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        StronglyMeasurable[enlJoint ⊥ D bot_le 0] (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin 1)))
        ∧ MemLp (fun _ : Ω => (0 : EuclideanSpace ℝ (Fin 1))) 2 P
        ∧ PaperSpec.ContinuousSolution D bot_le hind₀ 1 (satFeedbackCoeffs 1 (fun x => max x 0) 0)
          (fun _ => 0) X Y Z U
        ∧ ∀ z : ℝ, 2 * z + Real.tanh z = 1 → ∀ N : ℕ, 0 < N →
          cellDefect (enlJoint ⊥ D bot_le) P 1 N (zMat Z)
            ≤ ENNReal.ofReal (2 * z ^ 2 * (1 / N)) := by
  obtain ⟨hm, hL, Ω, i, P, iP, D, hind₀, X, Y, Z, U, h⟩ := znl_rate_hypotheses
  refine ⟨hm, hL, Ω, i, P, iP, D, hind₀, X, Y, Z, U, stronglyMeasurable_const, memLp_const 0, h,
    fun z hz N hN => ?_⟩
  obtain ⟨zs, h1, -, -, h2⟩ := znl_constant.{0, 0, 0}
  rw [(h1 z).1 hz]
  exact ((h2 ⊥ P D bot_le hind₀ 1 one_pos _ hm hL _ stronglyMeasurable_const
    (memLp_const 0)).2 X Y Z U h).1 N hN

end APosteriori.Acceptance
