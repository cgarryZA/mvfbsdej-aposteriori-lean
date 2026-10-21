/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppC
import APosteriori.Acceptance.Sec4
import APosteriori.Spec.PlugIn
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
* `APosteriori.Acceptance.rem_lawplugin` — Remark C.3 with `K_μ = 5/2` and the reliability and
  efficiency constants of Theorems 4.1–4.2.
* `APosteriori.Acceptance.rem_lawplugin_hypotheses`, `prop_lawbridge_hypotheses` — the linear
  benchmark satisfies the hypotheses of both.
* `APosteriori.Acceptance.prop_lawbridge_no_quadratic` — on one step with unit constants, a
  terminal mean coefficient and a constant terminal residual make `|Eπ^plug − Eπ|` first order in
  the law gap, so no bound `K 𝒲²` holds.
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
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ T L Lμ C hJ hLT hC N _ hτ h31 Θ ξ₀ ϱ ρ
  have hT : 0 ≤ T := (pos_of_div_pos_natCast hτ).le
  have h := abs_sqrt_EpiPlug_sub_le_of_lipTerminal D h𝒢₀ hind₀ hτ hJ hLT h31 hC Θ ξ₀ ϱ ρ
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

/-- Remark C.3, with `K_μ = 5/2`. -/
theorem rem_lawplugin : APosteriori.PaperSpec.rem_lawplugin.{u, v, w} := by
  refine ⟨5 / 2, by norm_num,
    fun L T g cG α β₁ β₂ o => meshOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)),
    fun L T g cG α β₁ β₂ o => constRelOfData (10 * L ^ 2) T g cG α β₁ β₂ (decide (o ≠ .gt)),
    fun L T => GridTuple.effConst (10 * L ^ 2) T, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
  dsimp only
  rw [decide_compare_ne_gt, ← constRelOfRank_eq_ofData]
  refine ⟨meshOfData_pos (by positivity) hT.le
    (inv_pos.mpr (pow_pos (sMin_pos G hG hn.ne' hm.ne') 2)) h25.constants.α_nonneg
    h25.constants.β₂_nonneg,
    constRelOfRank_pos hG hm.ne' hn.ne' (by positivity) hT.le h25.constants.α_nonneg
      h25.constants.β₂_nonneg,
    GridTuple.effConst_pos (by positivity) hT.le, ?_⟩
  intro Lμ _ hC N _ hτ h31 hτs Θπ hπs hπ hξ Θ ϱ ρ
  rw [← meshOfRank_eq_ofData] at hτs
  exact two_sided_plugIn_of_assumptions D h𝒢₀ hind₀ hn hm hτ hJ h22 h23 hG h25 h31 hC hπs hπ hξ
    hτs.le Θ ϱ ρ

/-- **The hypotheses of Proposition C.2 and Remark C.3 hold for the linear benchmark of §8.1.1.**
On the instance of `sec4_hypotheses`, the benchmark also satisfies Assumption C.1 with
`L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖) ≥ 0`, and on every grid of `N ≥ N₀` steps the interior bound
of Assumption 2.3 holds at every node. -/
theorem rem_lawplugin_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ Lμ : ℝ) (N₀ : ℕ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C ∧ 0 ≤ Lμ ∧ AssumptionC1 1 Lμ C
      ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < (1 : ℝ) / N), N₀ ≤ N →
        Convention31 (enlJoint 𝒢₀ D h𝒢₀) P 1 N 1 L β₁ β₂ C
        ∧ (∀ i < N, LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt 1 N i) L C)
        ∧ ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1,
          Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, hC, -, hJ, h22, h23, hI, h25,
    hN⟩ := sec4_hypotheses
  subst hC
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, hind₀, ξ₀, _, L, α, β₁, β₂, _, N₀, rfl,
    hJ, h22, h23, hI, h25, le_max_of_le_left (by unfold benchLawLip; positivity),
    assumptionC1_bench 1, fun N _ hτ hN₀ => ?_⟩
  obtain ⟨h31, Θπ, hs, hf, h0, -⟩ := hN N hτ hN₀
  exact ⟨h31, h31.lipschitz, Θπ, hs, hf, h0⟩

/-- **The hypotheses of Proposition C.2 hold for the linear benchmark of §8.1.1.** On the instance
of `sec4_hypotheses`, the benchmark satisfies the joint Borel measurability of §2.3, the terminal
Lipschitz bound of Assumption 2.3 with `L` and Assumption C.1 with
`L_μ = max(|ā| + |c̄| ‖G‖, |Ḡ| ‖G‖)`, and on every grid of `N ≥ N₀` steps the interior bound of
Assumption 2.3 holds at every node. -/
theorem prop_lawbridge_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1) (L Lμ : ℝ) (N₀ : ℕ),
      C = benchCoeffs (Measure.dirac (0 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5)
          (1 / 5) 1 1 (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      ∧ JointBorel 1 C ∧ LipTerminal (enlJoint 𝒢₀ D h𝒢₀) P 1 L C.g ∧ AssumptionC1 1 Lμ C
      ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ i < N, LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt 1 N i) L C := by
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, Lμ, N₀, hC, hJ, h22, h23, hG, h25,
    -, hC1, hN⟩ := rem_lawplugin_hypotheses
  refine ⟨Ω, 𝒢₀, inferInstance, P, inferInstance, D, h𝒢₀, C, L, Lμ, N₀, hC, hJ, h23.terminal,
    hC1, fun N _ hN₀ => ?_⟩
  have hτ : 0 < (1 : ℝ) / N :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  exact (hN N hτ hN₀).2.1

/-- Appendix C: no quadratic absolute-difference bound, on one step with unit constants. -/
theorem prop_lawbridge_no_quadratic : APosteriori.PaperSpec.prop_lawbridge_no_quadratic.{u, v, w} :=
    by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ K hK
  set C := inventoryCoeffs ν (n := 1) (d := 1) 0 0 0 0 0 0 1 0 0 with hC
  have hL : max (inventoryLip 0 0 0 0 0) (inventoryLipT 0 1) = 1 := by
    simp [inventoryLip, inventoryLipT]
  have hJ : JointBorel 1 C := jointBorel_inventory 1
  have h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 C := by
    rw [← hL]
    exact assumption23_iff.mpr ⟨APosteriori.inventoryLip_nonneg.trans (le_max_left _ _),
      APosteriori.diagonalLipschitzH_inventory (le_max_left _ _),
      APosteriori.terminalLipschitz_inventory (le_max_right _ _)⟩
  have hC1 : AssumptionC1 1 1 C :=
    (assumptionC1_inventory 1).mono (by simp [inventoryLawLip, inventoryLawLipT])
  have hLip : ∀ i < 1, LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt 1 1 i) 1 C :=
    fun i _ p _ p' _ => Filter.Eventually.of_forall fun ω => by
      simp only [hC, inventoryCoeffs]
      simp only [zero_smul, inv_zero, neg_zero, add_zero, sub_self, norm_zero, one_mul]
      exact add_nonneg (by positivity) (w2H_nonneg _ _)
  set D' := levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ (by norm_num : 0 < (1 : ℝ) / 1) 1
  let Θ : HVecCand D' 1 1 :=
    { X := fun _ _ _ => 0
      Y := fun _ _ _ => 1
      Z := fun _ _ _ => 0
      M := fun _ _ _ => 0
      memLp_X := fun _ _ => memLp_const 0
      adapted_X := fun _ _ => stronglyMeasurable_const
      memLp_Y := fun _ _ => memLp_const 1
      adapted_Y := fun _ _ => stronglyMeasurable_const
      memLp_Z := fun _ _ => memLp_const 0
      adapted_Z := fun _ _ => stronglyMeasurable_const
      memLp_M := fun _ _ => memLp_const 0
      adapted_M := fun _ _ => stronglyMeasurable_const
      M_zero := fun _ => Filter.EventuallyEq.rfl
      M_mart := fun _ _ => by
        simp only [sub_self, condExp_fun_zero]; exact Filter.EventuallyEq.rfl
      M_orth := fun _ _ _ => by simp }
  set ε : ℝ := 1 / (K + 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hx : Θ.toTuple.xAt (Fin.last 1) = fun _ => 0 := by
    funext ω
    ext a
    simp [Θ, HVecCand.toTuple]
  have hterm : Θ.toTuple.lawTerm = P2.dirac 0 := by
    unfold HVecTuple.lawTerm
    rw [hx]
    exact MVFBSDEJ.WellPosedness.Existence.lawP2_const_zero
  refine ⟨C, hJ, h23, hC1, hLip, Θ, Θ.toTuple.lawFlow, P2.dirac (EuclideanSpace.single 0 ε), ?_⟩
  have hgap : Θ.lawGap Θ.toTuple.lawFlow (P2.dirac (EuclideanSpace.single 0 ε)) = ε := by
    unfold HVecCand.lawGap
    rw [hterm, w2P_dirac_dirac, zero_sub, norm_neg, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos hε0]
    simp [w2H, w2_self, hε0.le]
  have hG : ∀ (ρ' : P2 (EuclideanSpace ℝ (Fin 1))) ω,
      Θ.toTuple.evalAtG C ρ' 0 ω = barycentre ρ' 0 := by
    intro ρ' ω
    simp [HVecTuple.evalAtG, hC, inventoryCoeffs]
  have hdiff : Θ.EpiPlug C 1 (fun _ _ => 0) Θ.toTuple.lawFlow
      (P2.dirac (EuclideanSpace.single 0 ε)) - Θ.Epi C 1 (fun _ _ => 0) = (1 - ε) ^ 2 - 1 := by
    rw [← HVecCand.EpiPlug_lawFlow, hterm]
    unfold HVecCand.EpiPlug
    simp only [Fin.sum_univ_one, hG, barycentre_dirac]
    simp [Θ]
  rw [hgap, hdiff]
  refine ⟨hε0, hε1.trans (by norm_num), ?_⟩
  have e : (1 - ε) ^ 2 - 1 = -(ε * (2 - ε)) := by ring
  rw [e, abs_neg, abs_of_pos (mul_pos hε0 (by linarith))]
  have hKε : (K + 2) * ε = 1 := by
    rw [hε]
    field_simp
  nlinarith

/-- **The hypotheses of the absence of a quadratic bound hold**: there is a probability space
carrying a Lévy driver with `d = 1` and `ν = δ₀`, with `𝒢₀ = ⊥` independent of the driver. -/
theorem prop_lawbridge_no_quadratic_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))),
      Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ :=
    LevyStochCalc.Driver.LevyDriver.exists.{0, 0} 1 ℝ (Measure.dirac (0 : ℝ))
  exact ⟨Ω, inferInstance, P, inferInstance, D, indep_bot_left _⟩

end APosteriori.Acceptance
