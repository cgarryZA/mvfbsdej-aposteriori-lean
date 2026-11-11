/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppC
import APosteriori.Acceptance.Sec4
import APosteriori.Spec.PlugIn
import APosteriori.HVecPlugInBridgeMemLp
import APosteriori.HVecConstRel
import APosteriori.PaperSpec.AppCStatistics
import APosteriori.Spec.InventoryExamples
import APosteriori.WellPosedness.Spec.NotAssumption25
import MVFBSDEJ.WellPosedness.Existence.OriginBound
import APosteriori.Law.Triangle

/-!
# Population versus plug-in scoring, Appendix C of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.prop_lawbridge` — Proposition C.1 with the universal constant
  `K = 25/2`.
* `APosteriori.Acceptance.prop_lawbridge_hypotheses` — the linear benchmark satisfies its
  hypotheses.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law LevyStochCalc.Driver

universe u v w

/-- Proposition C.1, with `K = 25/2`. -/
theorem prop_lawbridge : APosteriori.PaperSpec.prop_lawbridge.{u, v, w} := by
  refine ⟨25 / 2, by norm_num, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T Lμ C hJ hC N _ hτ Θ hM hg ξ₀ ϱ ρ
  have hT : 0 ≤ T := (pos_of_div_pos_natCast hτ).le
  have h := Θ.abs_sqrt_EpiPlug_sub_le_of_memLp hT hJ hC hM hg ϱ ρ
    (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le fun a ω => ξ₀ ω a
  have hk : 0 ≤ Lμ * (1 + T) * Θ.lawGap ϱ ρ := by
    have := (abs_nonneg _).trans h
    linarith
  have hE := Θ.Epi_nonneg C T fun a ω => ξ₀ ω a
  have hP := Θ.EpiPlug_nonneg C T (fun a ω => ξ₀ ω a) ϱ ρ
  have e : 2 * (5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ) ^ 2
      = 25 / 2 * Lμ ^ 2 * (1 + T) ^ 2 * Θ.lawGap ϱ ρ ^ 2 := by ring
  refine ⟨h.trans (by nlinarith), ?_, ?_⟩
  · have := le_two_mul_add_two_mul_sq_of_abs_sqrt_sub_le hE hP h
    linarith
  · have := le_two_mul_add_two_mul_sq_of_abs_sqrt_sub_le hP hE
      (κ := 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ) (by rwa [abs_sub_comm])
    linarith

/-- **The hypotheses of Proposition C.1 hold for the linear benchmark of §6.1.1.** On the instance
of `sec4_hypotheses`, the benchmark satisfies the joint Borel measurability of §2.2 and
Assumption (A6) with `L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`, and on every grid of `N ≥ N₀` steps the
coefficients read at its own laws are square integrable along every candidate: `b`, `(σ, h)` and
`f` at every node and `g(X_N, Law X_N)`. -/
theorem prop_lawbridge_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (Lμ : ℝ) (N₀ : ℕ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ JointBorel 1 C ∧ AssumptionC1 1 Lμ C
      ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N), N₀ ≤ N →
        ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θ.toTuple.EvalMemLp C 1 ∧ ∀ c, MemLp (Θ.toTuple.evalG C c) 2 P := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, -, hJ, -, h23, -, -, hN⟩ :=
    sec4_hypotheses
  subst hC
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, _, _, N₀, rfl, hJ,
    assumptionC1_bench 1, fun N _ hτ hN₀ Θ => ⟨?_, fun c => ?_⟩⟩
  · exact HVecTuple.evalMemLp_of_lipschitzAt (Θ := Θ.toTuple) zero_le_one hJ
      (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ)
      fun i hi => lipInteriorAt_iff_diagonalLipschitzHAt.mp ((hN N hτ hN₀).1.lipschitz i hi)
  · exact HVecTuple.memLp_evalG (Θ := Θ.toTuple) zero_le_one hJ
      (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ)
      (lipTerminal_iff_terminalLipschitz.mp h23.terminal) c

end APosteriori.Acceptance
