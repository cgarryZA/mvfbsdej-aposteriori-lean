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

* `APosteriori.Acceptance.prop_lawbridge` — Proposition C.2 with the universal constant
  `K = 25/2`.
* `APosteriori.Acceptance.rem_lawplugin` — Remark C.3 with any constants of Proposition C.2 and
  Theorem 4.1: the bounds of Proposition C.2 move `√Eπ` to `√Eπ^plug`, and a candidate with
  shifted forward states shows that the reliability constant is positive.
* `APosteriori.Acceptance.rem_lawplugin_hypotheses`, `prop_lawbridge_hypotheses` — the linear
  benchmark satisfies the hypotheses of both.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law LevyStochCalc.Driver

universe u v w

/-- Proposition C.2, with `K = 25/2`. -/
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

/-- Remark C.3, with the constants of Proposition C.2 and Theorem 4.1. -/
theorem rem_lawplugin : APosteriori.PaperSpec.rem_lawplugin.{u, v, w} := by
  intro K _ hK Ceff K' hCeff τ₀ Crel hthm Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT
    L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25 Lμ hC N _ hτ h31 hτs Θπ hπs hπ hξ Θ hM hg ϱ ρ
  have hb := (hK 𝒢₀ ν n m d P D h𝒢₀ hind₀ T Lμ C hJ hC N hτ Θ hM hg ξ₀ ϱ ρ).1
  have hts := (hthm 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG
    h25).2 N hτ h31 hτs Θπ hπs hπ hξ
  have hCe := (hCeff L T h23.nonneg hT.le).1
  have hCrel : 0 < Crel L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) := by
    let Θ' : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m :=
      { Θπ.cand with
        X := fun a i ω => Θπ.cand.X a i ω + 1
        memLp_X := fun a i => (Θπ.cand.memLp_X a i).add (memLp_const 1)
        adapted_X := fun a i => (Θπ.cand.adapted_X a i).add stronglyMeasurable_const }
    have hD : 0 < Θ'.Dpi Θπ.cand := by
      simpa [HVecCand.Dpi, Θ'] using hn
    have hE := Θ'.Epi_nonneg C T fun a ω => ξ₀ ω a
    have h := (hts Θ').2
    by_contra hc
    nlinarith [not_lt.mp hc]
  obtain ⟨hlo, hup⟩ := hts Θ
  have hse := Real.sq_sqrt (Θ.Epi_nonneg C T fun a ω => ξ₀ ω a)
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hb
  have hmax : max (Real.sqrt (Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ)
      - K * Lμ * (1 + T) * Θ.lawGap ϱ ρ) 0 ≤ Real.sqrt (Θ.Epi C T fun a ω => ξ₀ ω a) :=
    max_le (by linarith) (Real.sqrt_nonneg _)
  refine ⟨le_trans ?_ hlo, hup.trans ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hCe.le)
    rw [← hse]
    exact pow_le_pow_left₀ (le_max_right _ _) hmax 2
  · refine mul_le_mul_of_nonneg_left ?_ hCrel.le
    rw [← hse]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

/-- **The hypotheses of Remark C.3 hold for the linear benchmark of §6.1.1.** Constants with which
Proposition C.2 and Theorem 4.1 hold exist (`prop_lawbridge`, `thm_discrete`). On the instance of
`sec4_hypotheses`, the benchmark also satisfies Assumption C.1 with
`L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`, and on every grid of `N ≥ N₀` steps Convention 3.1 holds,
there is an exact discrete solution with initial value `ξ₀`, and the coefficients read at its own
laws are square integrable along every candidate: `b`, `(σ, h)` and `f` at every node and
`g(X_N, Law X_N)`. -/
theorem rem_lawplugin_hypotheses :
    APosteriori.PaperSpec.prop_lawbridge.{0, 0, 0} ∧ APosteriori.PaperSpec.thm_discrete.{0, 0, 0}
    ∧ ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ Lμ : ℝ) (N₀ : ℕ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C ∧ AssumptionC1 1 Lμ C
      ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N), N₀ ≤ N →
        Convention31 (enlJoint 𝒢₀ D h𝒢₀) P 1 N 1 L β₁ β₂ C
        ∧ (∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a))
        ∧ ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θ.toTuple.EvalMemLp C 1 ∧ ∀ c, MemLp (Θ.toTuple.evalG C c) 2 P := by
  refine ⟨prop_lawbridge, thm_discrete, ?_⟩
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, -, hJ, h22, h23, hI, h25,
    hN⟩ := sec4_hypotheses
  subst hC
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, _, L, α, β₁, β₂, _, N₀, rfl,
    hJ, h22, h23, hI, h25, assumptionC1_bench 1, fun N _ hτ hN₀ => ?_⟩
  obtain ⟨h31, Θπ, hs, hf, h0, -⟩ := hN N hτ hN₀
  refine ⟨h31, ⟨Θπ, hs, hf, h0⟩, fun Θ => ⟨?_, fun c => ?_⟩⟩
  · exact HVecTuple.evalMemLp_of_lipschitzAt (Θ := Θ.toTuple) zero_le_one hJ
      (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ)
      fun i hi => lipInteriorAt_iff_diagonalLipschitzHAt.mp (h31.lipschitz i hi)
  · exact HVecTuple.memLp_evalG (Θ := Θ.toTuple) zero_le_one hJ
      (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ)
      (lipTerminal_iff_terminalLipschitz.mp h23.terminal) c

/-- **The hypotheses of Proposition C.2 hold for the linear benchmark of §6.1.1.** On the instance
of `sec4_hypotheses`, the benchmark satisfies the joint Borel measurability of §2.2 and
Assumption C.1 with `L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`, and on every grid of `N ≥ N₀` steps the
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
  obtain ⟨-, -, Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, _, C, _, _, _, _, Lμ, N₀, hC, hJ, -, -, -, -, hC1,
    hN⟩ := rem_lawplugin_hypotheses
  exact ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, Lμ, N₀, hC, hJ, hC1,
    fun N _ hτ hN₀ => (hN N hτ hN₀).2.2⟩

end APosteriori.Acceptance
