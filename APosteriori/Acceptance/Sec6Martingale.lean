/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec6Martingale
import APosteriori.Acceptance.Sec6
import APosteriori.Acceptance.Sec8Sine

/-!
# §5 of the a-posteriori paper: the discrete orthogonal martingale vanishes, proofs

## Main statements

* `APosteriori.Acceptance.sec6_discrete_martingale_vanishes` — `E|M^π_N|² → 0` as `τ → 0`,
  from Proposition 5.5 with Lemma 5.4 and (A5).
* `APosteriori.Acceptance.sec6_discrete_martingale_vanishes_hypotheses` — the hypotheses hold
  for the sine-terminal benchmark of §6.1.3, whose exact discrete solutions on arbitrarily fine
  grids have `E|M^π_N|² > 0`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged
        MVFBSDEJ.WellPosedness.Existence APosteriori.WellPosedness.Existence
            APosteriori.CoupledFBSDEJ LevyStochCalc.Driver

universe u v w

/-- §5, the discrete orthogonal martingale vanishes as `τ → 0`. -/
theorem sec6_discrete_martingale_vanishes :
    APosteriori.PaperSpec.sec6_discrete_martingale_vanishes.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23 hG h25
    h64 X Y Z U hsol ε hε
  obtain ⟨τ₀, K, hP⟩ := prop_discerr.{u, v, w}
  obtain ⟨hτ₀, hK, hbd⟩ := hP 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT L α β₁ β₂ G C ξ₀ hJ h22 h23
    hG h25 h64 X Y Z U hsol
  have hreg := lem_regvanish.{u, v, w} 𝒢₀ ν n m d P D h𝒢₀ hind₀ hn hm T hT L C ξ₀ hJ h22 h23
    X Y Z U hsol
  have h1 := (tendsto_remainder hT h64 hreg hK).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hτ₀)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨N₀, fun N _ hτ hN Θπ hs hf hξ => ?_⟩
  obtain ⟨hlt, hsm⟩ := hN₀ N hN
  have hle := hbd N hτ hsm Θπ hs hf hξ
  have hM : ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P
      ≤ discErr (enlJoint 𝒢₀ D h𝒢₀) T X Y Z U Θπ := by
    unfold discErr
    have e1 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) =>
        ∑ a, ∫ ω, (X a (gridPt T N k) ω - (Θπ.fwd a).X k ω) ^ 2 ∂P) := by
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (N + 1))))
      exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have e1' : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) =>
        ∑ c, ∫ ω, (Y c (gridPt T N k) ω - (Θπ.bwd c).Y k ω) ^ 2 ∂P) := by
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (N + 1))))
      exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have e2 : 0 ≤ ∑ i : Fin N, (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ
        * (∫ ω, ‖zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω - (Θπ.zuAt i ω).fst‖ ^ 2 ∂P
          + ∫ ω, ‖uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω - (Θπ.zuAt i ω).snd‖ ^ 2 ∂P) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (HGridDrivers.τ_nonneg _)
        (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _))
    linarith
  have hlt' : ENNReal.ofReal (∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P)
      < ENNReal.ofReal ε :=
    (ENNReal.ofReal_le_ofReal hM).trans_lt (hle.trans_lt hlt)
  exact ((ENNReal.ofReal_lt_ofReal_iff hε).mp hlt').le

/-- **The hypotheses hold with a nonzero martingale on every fine grid.** Over a probability space
carrying a Lévy driver with `d = 1` and `ν = δ₀`, with `𝒢₀ = ⊥`, `T = 1` and `ξ₀ = 0`, the
sine-terminal benchmark of §6.1.3 at `β₂ = 1/2`, `a = 1`, `ε = 3/10`, `k = 2`, `σ₀ = 1/2`,
`h₀ = 0` satisfies the joint Borel measurability of §2.2, (A1)–(A4) (with `G = 1`) and
(A5) and has a continuous solution in `𝒮`; beyond every `N₀` some grid carries an exact
discrete solution whose orthogonal martingale has `E|M^π_N|² > 0` (`sec8_sine_nonzero_M`). -/
theorem sec6_discrete_martingale_vanishes_hypotheses :
    ∃ (Ω : Type) (𝒢₀ : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (h𝒢₀ : 𝒢₀ ≤ ‹_›) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)) (C : Coeffs (Measure.dirac (0 : ℝ)) 1 1 1)
      (L α β₁ β₂ : ℝ) (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
      C = sineCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) 1 (3 / 10) 2
          (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2)) 0
      ∧ JointBorel 1 C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P 1 C ξ₀
      ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P 1 L C ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
      ∧ Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P 1 1 α β₁ β₂ C ∧ CoeffTimeRegular 1 C
      ∧ APosteriori.PaperSpec.ContinuousSolution D h𝒢₀ hind₀ 1 C ξ₀ X Y Z U
      ∧ ∀ N₀ : ℕ, ∃ (N : ℕ) (_ : NeZero N) (hτ : 0 < (1 : ℝ) / N)
          (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
          N₀ ≤ N ∧ Θπ.IsScheme ∧ Θπ.Follows C 1 ∧ (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
          ∧ 0 < ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists.{0, 0} 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  have hα : (0 : ℝ) < 1 - |(3 / 10 : ℝ)| * |(2 : ℝ)| := by norm_num [abs_of_pos]
  have hβ₂ : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hJ, h22, h23, h25, -, h64, -⟩ := Spec.sine_assumptionsB
    (ℱ := enlJoint ⊥ D bot_le) (P := P) (ν := Measure.dirac (0 : ℝ))
    (σ₀ := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2)) (h₀ := 0) (T := 1)
    one_pos hα hβ₂ (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0)
  obtain ⟨⟨X, Y, Z, U, hsol⟩, -⟩ := sec6_continuous_wellposed.{0, 0, 0} ⊥
    (Measure.dirac (0 : ℝ)) 1 1 1 P D bot_le hind₀ one_pos one_pos 1 one_pos one_pos _ _ _ _ 1
    _ (fun _ => 0) hJ h22 h23 MVFBSDEJ.WellPosedness.System.rank_one_eq_min h25
  refine ⟨Ω, ⊥, inferInstance, P, inferInstance, D, bot_le, hind₀, fun _ => 0, _, _, _, _, _,
    X, Y, Z, U, rfl, hJ, h22, h23, MVFBSDEJ.WellPosedness.System.rank_one_eq_min, h25, h64, hsol,
        fun N₀ => ?_⟩
  have hτ₀ := Spec.apostMesh_sine_pos (T := 1) zero_le_one hα hβ₂
    (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2)) 1 (1 - |(3 / 10 : ℝ)| * |(2 : ℝ)|) 0 (1 / 2))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hτ₀).trans hN
  have hN' : (N : ℝ) ≤ ((N + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N N₀
  have hpos : (0 : ℝ) < ((N + N₀ : ℕ) : ℝ) := hNpos.trans_le hN'
  haveI : NeZero (N + N₀) := ⟨by exact_mod_cast hpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / ((N + N₀ : ℕ) : ℝ) := one_div_pos.mpr hpos
  have hτs : (1 : ℝ) / ((N + N₀ : ℕ) : ℝ) ≤ apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (max |(1 / 2 : ℝ)| (sineLipT 1 (3 / 10) 2)) 1 (1 - |(3 / 10 : ℝ)| * |(2 : ℝ)|) 0 (1 / 2) :=
    (one_div_le_one_div_of_le hNpos hN').trans ((one_div_lt hτ₀ hNpos).mp hN).le
  obtain ⟨Θπ, hs, hf, h0, -⟩ := Spec.wellPosed_two_sided_sine D bot_le hind₀ hτ hα hβ₂
    (σ₀ := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (1 / 2)) (h₀ := 0)
    (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0) hτs
  refine ⟨N + N₀, inferInstance, hτ, Θπ, Nat.le_add_left N₀ N, hs, hf,
    fun a => EventuallyEq.of_eq (h0 a), ?_⟩
  rw [Fin.sum_univ_one]
  exact sec8_sine_nonzero_M.{0, 0, 0} ⊥ (Measure.dirac (0 : ℝ)) P D bot_le hind₀ 1 one_pos
    (1 / 2) 1 (3 / 10) 2 _ 0 (N + N₀) hτ Θπ (by norm_num) two_ne_zero (Or.inl (by simp)) hs hf

end APosteriori.Acceptance
