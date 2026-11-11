/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppCStatPlugIn
import APosteriori.Acceptance.Sec4
import APosteriori.StatPlugInBenchmarks
import APosteriori.HVecPlugInBridgeMemLp
import APosteriori.HVecConstRel

/-!
# The statistic plug-in, Appendix C of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.cor_statbridge_own`, `APosteriori.Acceptance.cor_statbridge` —
  Corollary C.2.
* `APosteriori.Acceptance.rem_lawplugin_stat` — Remark C.3 with any constants of Theorem 4.1.
* `APosteriori.Acceptance.rem_lawplugin_stat_hypotheses`,
  `APosteriori.Acceptance.cor_statbridge_hypotheses` — the linear benchmark of §6.1.1 with the
  state mean as statistic satisfies the hypotheses of both.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law LevyStochCalc.Driver

universe u v w

/-- Corollary C.2, the own statistic path. -/
theorem cor_statbridge_own : APosteriori.PaperSpec.cor_statbridge_own.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T C N _ hτ q qN S SN bt ft gt Kb Kf Kg _ hS _ _
    Θ ξ₀
  exact Θ.EpiStat_own hS.b_eq hS.f_eq hS.g_eq _

/-- Corollary C.2, the square-root bound. -/
theorem cor_statbridge : APosteriori.PaperSpec.cor_statbridge.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T C N _ hτ q qN S SN bt ft gt Kb Kf Kg hJ hS _ _
    Θ hE hg ξ₀ s sN
  exact Θ.abs_sqrt_EpiStat_sub_le hS s sN (pos_of_div_pos_natCast hτ).le hJ hE hg
    (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le _

/-- Remark C.3, with the constants of Theorem 4.1. -/
theorem rem_lawplugin_stat : APosteriori.PaperSpec.rem_lawplugin_stat.{u, v, w} := by
  intro Ceff K' hCeff τ₀ Crel hthm Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT
    L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25 N _ hτ h31 hτs Θπ hπs hπ hξ q qN S SN bt ft gt Kb Kf Kg
    hS hσ hh Θ hM hg sA sAN
  have hb := cor_statbridge 𝒢₀ ν n m d P D h𝒢₀ hind₀ T C N hτ q qN S SN bt ft gt Kb Kf Kg hJ hS
    hσ hh Θ hM hg ξ₀ sA sAN
  have hts := (hthm 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG
    h25).2 N hτ h31 hτs Θπ hπs hπ hξ
  have hCe := (hCeff L T h23.nonneg hT.le).1
  have hCrel : 0 < Crel L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ := by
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
  have hmax : max (Real.sqrt (Θ.EpiStat C T bt ft gt sA sAN (fun a ω => ξ₀ ω a))
      - Real.sqrt (T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * Θ.statGap sA sAN S SN) 0
        ≤ Real.sqrt (Θ.Epi C T fun a ω => ξ₀ ω a) :=
    max_le (by linarith) (Real.sqrt_nonneg _)
  refine ⟨⟨hmax, by linarith⟩, le_trans ?_ hlo, hup.trans ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hCe.le)
    rw [← hse]
    exact pow_le_pow_left₀ (le_max_right _ _) hmax 2
  · refine mul_le_mul_of_nonneg_left ?_ hCrel.le
    rw [← hse]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

/-- **The hypotheses of Remark C.3 hold for the linear benchmark of §6.1.1.** Constants with which
Theorem 4.1 holds exist (`thm_discrete`). On the instance of `sec4_hypotheses`, the benchmark
reads the law at the nodes through the state mean `m_X(μ) ∈ ℝ¹` and at the terminal time through
the barycentre, by maps Lipschitz in the statistic and measurable in the state; `σ` and `h` do
not depend on the law; and on every grid of `N ≥ N₀` steps Convention 3.1 holds, there is an
exact discrete solution with initial value `ξ₀`, and the coefficients read at its own laws are
square integrable along every candidate. -/
theorem rem_lawplugin_stat_hypotheses :
    APosteriori.PaperSpec.thm_discrete.{0, 0, 0}
    ∧ ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (N₀ : ℕ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C
      ∧ (∃ (bt : ℝ → TupleH (Measure.dirac (0 : ℝ)) 1 1 1 → EuclideanSpace ℝ (Fin 1)
            → EuclideanSpace ℝ (Fin 1))
          (ft : ℝ → TupleH (Measure.dirac (0 : ℝ)) 1 1 1 → EuclideanSpace ℝ (Fin 1)
            → EuclideanSpace ℝ (Fin 1))
          (gt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (Kb Kf Kg : ℝ), ∀ N : ℕ,
          StatFactor C 1 N (fun _ μ => (tupleMean μ).1) barycentre bt ft gt Kb Kf Kg)
      ∧ (∀ t θ μ μ', C.σ t θ μ = C.σ t θ μ') ∧ (∀ t θ μ μ', C.h t θ μ = C.h t θ μ')
      ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N), N₀ ≤ N →
        Convention31 (enlJoint 𝒢₀ D h𝒢₀) P 1 N 1 L β₁ β₂ C
        ∧ (∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a))
        ∧ ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θ.toTuple.EvalMemLp C 1 ∧ ∀ c, MemLp (Θ.toTuple.evalG C c) 2 P := by
  refine ⟨thm_discrete, ?_⟩
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, -, hJ, h22, h23, hI, h25,
    hN⟩ := sec4_hypotheses
  subst hC
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, _, L, α, β₁, β₂, N₀, rfl,
    hJ, h22, h23, hI, h25, ⟨_, _, _, _, _, _, fun N => statFactor_bench 1 N⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun N _ hτ hN₀ => ?_⟩
  obtain ⟨h31, Θπ, hs, hf, h0, -⟩ := hN N hτ hN₀
  refine ⟨h31, ⟨Θπ, hs, hf, h0⟩, fun Θ => ⟨?_, fun c => ?_⟩⟩
  · exact HVecTuple.evalMemLp_of_lipschitzAt (Θ := Θ.toTuple) zero_le_one hJ
      (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ)
      fun i hi => lipInteriorAt_iff_diagonalLipschitzHAt.mp (h31.lipschitz i hi)
  · exact HVecTuple.memLp_evalG (Θ := Θ.toTuple) zero_le_one hJ
      (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ)
      (lipTerminal_iff_terminalLipschitz.mp h23.terminal) c

/-- **The hypotheses of Corollary C.2 hold for the linear benchmark of §6.1.1.** On the instance
of `sec4_hypotheses`, the benchmark is jointly Borel, reads the law at the nodes through the state
mean and at the terminal time through the barycentre, by maps Lipschitz in the statistic and
measurable in the state, `σ` and `h` do not depend on the law, and on every grid of `N ≥ N₀`
steps there is a candidate and the coefficients read at its own laws are square integrable along
every candidate. -/
theorem cor_statbridge_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (N₀ : ℕ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ JointBorel 1 C
      ∧ (∃ (bt : ℝ → TupleH (Measure.dirac (0 : ℝ)) 1 1 1 → EuclideanSpace ℝ (Fin 1)
            → EuclideanSpace ℝ (Fin 1))
          (ft : ℝ → TupleH (Measure.dirac (0 : ℝ)) 1 1 1 → EuclideanSpace ℝ (Fin 1)
            → EuclideanSpace ℝ (Fin 1))
          (gt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (Kb Kf Kg : ℝ), ∀ N : ℕ,
          StatFactor C 1 N (fun _ μ => (tupleMean μ).1) barycentre bt ft gt Kb Kf Kg)
      ∧ (∀ t θ μ μ', C.σ t θ μ = C.σ t θ μ') ∧ (∀ t θ μ μ', C.h t θ μ = C.h t θ μ')
      ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N), N₀ ≤ N →
        Nonempty (HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1)
        ∧ ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θ.toTuple.EvalMemLp C 1 ∧ ∀ c, MemLp (Θ.toTuple.evalG C c) 2 P := by
  obtain ⟨-, Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, _, C, _, _, _, _, N₀, hC, hJ, -, -, -, -, hS, hσ,
    hh, hN⟩ := rem_lawplugin_stat_hypotheses
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, C, N₀, hC, hJ, hS, hσ, hh,
    fun N _ hτ hN₀ => ?_⟩
  obtain ⟨-, ⟨Θπ, -⟩, hM⟩ := hN N hτ hN₀
  exact ⟨⟨Θπ.cand⟩, hM⟩

end APosteriori.Acceptance
