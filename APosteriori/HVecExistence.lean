/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecContinuation
import APosteriori.HVecLinearBase
import APosteriori.HVecMonotone
import APosteriori.Spec.Convention31
import APosteriori.CoupledFBSDEJ.HGridVectorReliabilityMesh
import APosteriori.CoupledFBSDEJ.HGridVectorReliabilityUniqueness
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Discrete existence and well-posedness for the coefficients of the model

Let `C` be coefficients on the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)` satisfying the node
conditions `NodeHyps` with constants `L` and `G, α, β₁, β₂` and the joint Borel measurability
the joint Borel measurability of §2.3, with `G` of full rank and constants satisfying the rank
clauses of Assumption 2.5, and let the drivers of the discrete scheme carry integrands in
`ℝᵈ ⊕₂ L²(ν)`, with node σ-algebras inside the filtration at the nodes of the uniform grid
`t_i = i T / N`.

The continuation of Appendix A.3 runs along `C_λ = (1 − λ) C_lin + λ C`. Every level satisfies the
node conditions with the Lipschitz constant `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` and the terminal
constant `α⋆ = min(1, α)` (step (i)), so the vector tuples following it satisfy the Lipschitz
bounds with `10 L'²` and the `G`-monotonicity with `G, α⋆, β₁, β₂`, and Proposition 3.5 applies to
every level below the explicit threshold

`τ⋆ = meshOfRank G (10 L'²) T α⋆ β₁ β₂`,

with the constant `C_s = constOfRank G (10 L'²) T α⋆ β₁ β₂`, uniformly in `λ`: every level is
stable between sources. The level `λ = 0` is solvable for every source and datum (step (ii)).
Lemma A.2 then advances the solvability by the step

`κ⋆ = (1 + C_s L_hom²)⁻¹`,   `L_hom² = (L_lin + L)² (10 max(1, T) + 4)`,

with `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`,

and `⌈1 + C_s L_hom²⌉` steps reach `λ = 1` (steps (iii)–(iv)). The solution of the scheme of `C`
with the zero source, read with `C` along its state, is an exact discrete solution following `C`
(Proposition 3.7). The same threshold gives uniqueness (Corollary 3.6 at `L'` and `α⋆`), hence
discrete well-posedness (Theorem 3.8).

The threshold, the stability constant and the step depend on `L`, `T`, `α`, `β₁`, `β₂`, `‖G‖`,
`c_G = s_min(G)⁻²` and the rank case only.

## Main definitions

* `wpMesh`, `wpConst`, `wpStep` — the threshold `τ⋆`, the stability constant `C_s` along the
  homotopy and the continuation step `κ⋆`.
* `wpSteps` — the number `⌈1 + C_s L_hom²⌉` of continuation steps.

## Main statements

* `WellPosedness.Constants.min_one` — the rank clauses of Assumption 2.5 hold with `min(1, α)`.
* `wpStep_sq_mul_lt_one`, `level_wpStep_wpSteps` — the step satisfies the smallness of Lemma A.2,
  and `⌈1 + C_s L_hom²⌉` steps reach `λ = 1`.
* `HVecTuple.stableLevel_interp` — every level of the homotopy is stable between sources.
* `HVecTuple.wellPosedFor_level` — the iteration of the continuation step.
* `HVecTuple.exists_isScheme_follows` — Proposition 3.7.
* `HVecTuple.ae_eq_of_isScheme_follows` — uniqueness below the same threshold.
* `HVecTuple.wellPosed` — Theorem 3.8.
* `HVecTuple.exists_isScheme_follows_of_stableLevel` — existence by continuation from stability
  along the homotopy with any constant.
-/

universe u w

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori

/-- The rank clauses of Assumption 2.5 hold with the terminal constant `min(1, α)`. -/
theorem _root_.MVFBSDEJ.WellPosedness.Constants.min_one {n m : ℕ} {α β₁ β₂ : ℝ}
    (hc : Constants n m α β₁ β₂) : Constants n m (min 1 α) β₁ β₂ where
  α_nonneg := le_min zero_le_one hc.α_nonneg
  β₁_nonneg := hc.β₁_nonneg
  β₂_nonneg := hc.β₂_nonneg
  terminal_or_backward := by
    rcases hc.α_nonneg.lt_or_eq with hα | hα
    · linarith [lt_min one_pos hα, hc.β₁_nonneg]
    · have h := hc.terminal_or_backward
      rw [← hα] at h ⊢
      rw [min_eq_right zero_le_one]
      exact h
  backward_or_forward := hc.backward_or_forward
  rank_lt := hc.rank_lt
  rank_gt h := ⟨lt_min one_pos (hc.rank_gt h).1, (hc.rank_gt h).2⟩

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The constants of the continuation -/

section Constants

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)

/-- The threshold of discrete well-posedness: the threshold of Proposition 3.5 at the Lipschitz
constant `10 L'²`, `L' = max(L, β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`, and the terminal constant `min(1, α)`. -/
noncomputable def wpMesh : ℝ := meshOfRank G (10 * homConst G L β₁ β₂ ^ 2) T (min 1 α) β₁ β₂

/-- The stability constant along the homotopy: the constant of Proposition 3.5 at the Lipschitz
constant `10 L'²` and the terminal constant `min(1, α)`. -/
noncomputable def wpConst : ℝ := constOfRank G (10 * homConst G L β₁ β₂ ^ 2) T (min 1 α) β₁ β₂

/-- The continuation step `κ⋆ = (1 + C_s L_hom²)⁻¹`, with
`L_hom² = (L_lin + L)² (10 max(1, T) + 4)` and `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`. -/
noncomputable def wpStep : ℝ :=
  (1 + wpConst G L T α β₁ β₂ * homLip (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L T)⁻¹

/-- The number `⌈1 + C_s L_hom²⌉` of continuation steps. -/
noncomputable def wpSteps : ℕ :=
  ⌈1 + wpConst G L T α β₁ β₂ * homLip (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L T⌉₊

variable {G L T α β₁ β₂}

theorem wpMesh_pos (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 ≤ T)
    (hc : Constants n m α β₁ β₂) : 0 < wpMesh G L T α β₁ β₂ :=
  meshOfRank_pos hG hm hn (by positivity) hT hc.min_one.α_nonneg hc.β₂_nonneg

theorem wpConst_nonneg (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 ≤ T)
    (hc : Constants n m α β₁ β₂) : 0 ≤ wpConst G L T α β₁ β₂ :=
  constOfRank_nonneg hG hm hn (by positivity) hT hc.min_one.α_nonneg hc.β₂_nonneg

theorem wpStep_nonneg (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 ≤ T)
    (hc : Constants n m α β₁ β₂) : 0 ≤ wpStep G L T α β₁ β₂ :=
  inv_nonneg.mpr (add_nonneg zero_le_one
    (mul_nonneg (wpConst_nonneg hG hm hn hT hc) (homLip_nonneg _ _ _)))

/-- The step `κ⋆` satisfies the smallness `κ⋆² C_s L_hom² < 1` of Lemma A.2. -/
theorem wpStep_sq_mul_lt_one (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 ≤ T)
    (hc : Constants n m α β₁ β₂) :
    wpStep G L T α β₁ β₂ ^ 2 * (wpConst G L T α β₁ β₂
      * homLip (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L T) < 1 :=
  step_sq_mul_lt_one (mul_nonneg (wpConst_nonneg hG hm hn hT hc) (homLip_nonneg _ _ _))

/-- `⌈1 + C_s L_hom²⌉` steps of size `κ⋆` reach the end of the homotopy. -/
theorem level_wpStep_wpSteps (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 ≤ T)
    (hc : Constants n m α β₁ β₂) :
    level (wpStep G L T α β₁ β₂) (wpSteps G L T α β₁ β₂) = 1 := by
  have hA := mul_nonneg (wpConst_nonneg (L := L) hG hm hn hT hc)
    (homLip_nonneg (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L T)
  refine level_eq_one ?_
  unfold wpStep wpSteps
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), one_mul]
  exact Nat.le_ceil _

end Constants

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))} {T L : ℝ}
  {ℱ : Filtration ℝ mΩ}

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The initial forward error of two vector tuples with the same initial value vanishes. -/
theorem eX_zero_of_eq {Θ Θ' : HVecTuple D n m} (h : ∀ a, (Θ.fwd a).X 0 =ᵐ[μ] (Θ'.fwd a).X 0) :
    Θ.eX Θ' 0 = 0 := by
  unfold eX
  refine Finset.sum_eq_zero fun a _ => ?_
  have : (Θ.fwdTuple a).dX (Θ'.fwdTuple a) 0 = 0 := by
    unfold HGridTuple.dX HGridTuple.Xv
    rw [MemLp.toLp_congr ((Θ.fwdTuple a).memLp_X 0) ((Θ'.fwdTuple a).memLp_X 0) (h a), sub_self]
  rw [this, norm_zero, zero_pow two_ne_zero]

variable {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ} {C : Coeffs ν n m d}

/-! ### Stability along the homotopy -/

/-- **Every level of the homotopy is stable between sources** (step (i) of Appendix A.3 with
Proposition 3.5): under `NodeHyps` and the joint Borel measurability of §2.3, for `G` of full rank
and constants satisfying the rank clauses of Assumption 2.5, on a grid of horizon `N τ ≤ T` and mesh
`τ ≤ τ⋆`, every level `(1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, is stable between sources with the
constant `C_s`. -/
theorem stableLevel_interp (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (hNT : (N : ℝ) * D.τ ≤ T) (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C) (hJ : JointBorel T C)
    (hτ : D.τ ≤ wpMesh G L T α β₁ β₂) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    StableLevel D ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T
      (wpConst G L T α β₁ β₂) := by
  intro Θ Θ' s₁ s₂ h₁ h₂ h0
  obtain ⟨hNl, hJl⟩ := nodeHyps_interp hT hc.β₁_nonneg hc.β₂_nonneg hN hJ hl hl1
  have hCl := hNl.nodeLipschitz hJl
  have p₁ := (solves_iff hT hCl hD).mp h₁
  have p₂ := (solves_iff hT hCl hD).mp h₂
  have hF₁ := Θ.follows_following hT hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz
  have hF₂ := Θ'.follows_following hT hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz
  have hLip := lipschitzDiff_of_follows hT hD hNl.lipschitz hNl.terminalLipschitz hF₁ hF₂
  have hmono := monotoneDiff_of_follows G hT hD hNl.monotone hNl.terminalMonotone hF₁ hF₂
  have hst := stability_of_sources hG hm hn hc.min_one p₁ p₂ (by positivity) hLip hmono hNT hτ
  have hX0 : (Θ.following hT hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz).eX
      (Θ'.following hT hCl.jointBorel hD hCl.lipschitz hCl.terminalLipschitz) 0 = 0 :=
    eX_zero_of_eq fun a => Filter.EventuallyEq.of_eq (h0 a)
  unfold dataSq at hst
  rw [hX0, zero_add] at hst
  exact hst

/-! ### The iteration of the continuation step -/

/-- **The iteration of the continuation step** (step (iv) of Appendix A.3): if the level `0` of
the homotopy from `C₀` to `C₁` is solvable for every source and datum, every level is stable
between sources with a common constant `C_s ≥ 0`, and `κ² C_s L_hom² < 1`, then every level
`min(1, k κ)`, `k ∈ ℕ`, is solvable for every source and datum. -/
theorem wellPosedFor_level (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T) (hNT : (N : ℝ) * D.τ ≤ T)
    (C₀ C₁ : Coeffs ν n m d) {L₀ L₁ : ℝ} (hC₀ : NodeLipschitz ℱ μ T N L₀ C₀)
    (hC₁ : NodeLipschitz ℱ μ T N L₁ C₁) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hbase : WellPosedFor D C₀ T) (hSt : ∀ l, 0 ≤ l → l ≤ 1 → StableLevel D (C₀.interp C₁ l) T Cs)
    {κ : ℝ} (hκ : 0 ≤ κ) (hsmall : κ ^ 2 * (Cs * homLip L₀ L₁ T) < 1) (k : ℕ) :
    WellPosedFor D (C₀.interp C₁ (level κ k)) T := by
  induction k with
  | zero => rw [level_zero, Coeffs.interp_zero]; exact hbase
  | succ k ih =>
    have hstep : level κ (k + 1) = level κ k + (level κ (k + 1) - level κ k) := by ring
    rw [hstep]
    refine continuation_step hT hD hNT C₀ C₁ hC₀ hC₁ _ _ hCs ih
      (hSt _ (level_nonneg hκ k) (level_le_one κ k)) (lt_of_le_of_lt ?_ hsmall)
    have h1 := level_succ_sub_nonneg hκ k
    have h2 := level_succ_sub_le hκ k
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2)
      (mul_nonneg hCs (homLip_nonneg _ _ _))

/-! ### Existence (Proposition 3.7) -/

/-- **Existence by continuation** (Proposition 3.7): under `NodeHyps` with constants `L` and
`G, α, β₁, β₂` and the joint Borel measurability of §2.3, for `G` of full rank, `m, n ≥ 1`, and
constants satisfying the rank clauses of Assumption 2.5, with the node σ-algebras of the drivers
inside `ℱ`, on a grid of horizon `N τ ≤ T` and mesh `τ ≤ τ⋆ = wpMesh G L T α β₁ β₂`, for every
square-integrable `ℱ₀`-measurable datum `ξ₀` there is an exact discrete solution `Θπ`, following
`C`, with initial value `ξ₀`. -/
theorem exists_isScheme_follows (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hT : 0 ≤ T) (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C)
    (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T) (hNT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ wpMesh G L T α β₁ β₂) {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
    (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) :
    ∃ Θπ : HVecTuple D n m, Θπ.IsScheme ∧ Θπ.Follows C T ∧ ∀ a, (Θπ.fwd a).X 0 = ξ₀ a := by
  have hβ₁ := hc.β₁_nonneg
  have hβ₂ := hc.β₂_nonneg
  have hC₀ := nodeLipschitz_linearGenerator (ℱ := ℱ) (P := μ) (T := T) (N := N) (ν := ν)
    (d := d) G hβ₁ hβ₂
  have hC₁ := hN.nodeLipschitz hJ
  have hCs := wpConst_nonneg (L := L) hG hm hn hT hc
  have hbase : WellPosedFor D (linearGenerator G β₁ β₂ : Coeffs ν n m d) T :=
    fun s _ hξ hξm => by
      obtain ⟨Θ, hs, -, h0⟩ := exists_solves_linearGenerator G T hβ₁ hβ₂ s hξ hξm
      exact ⟨Θ, hs, h0⟩
  have hSt : ∀ l, 0 ≤ l → l ≤ 1 → StableLevel D
      ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T (wpConst G L T α β₁ β₂) :=
    fun l hl hl1 => stableLevel_interp hG hm hn hc hT hD hNT hN hJ hτ hl hl1
  have hWP := wellPosedFor_level hT hD hNT _ C hC₀ hC₁ hCs hbase hSt
    (wpStep_nonneg hG hm hn hT hc) (wpStep_sq_mul_lt_one hG hm hn hT hc)
    (wpSteps G L T α β₁ β₂)
  rw [level_wpStep_wpSteps hG hm hn hT hc, Coeffs.interp_one] at hWP
  obtain ⟨Θ, hΘ, hX0⟩ := hWP HVecPert.zero ξ₀ hξ hξm
  obtain ⟨hs, hf⟩ := isScheme_following_of_solves_zero hT hC₁ hD hΘ
  exact ⟨_, hs, hf, hX0⟩

/-! ### Uniqueness and well-posedness (Theorem 3.8) -/

/-- **Uniqueness below the threshold of existence**: under the hypotheses of
`exists_isScheme_follows`, two exact discrete solutions following `C` with almost everywhere
equal initial values agree coordinate by coordinate, almost everywhere: the states and the
martingale parts at every node, and the integrands at every step. -/
theorem ae_eq_of_isScheme_follows (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hT : 0 ≤ T) (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C)
    (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T) (hNT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ wpMesh G L T α β₁ β₂) {Θ Θ' : HVecTuple D n m} (hs : Θ.IsScheme)
    (hs' : Θ'.IsScheme) (hf : Θ.Follows C T) (hf' : Θ'.Follows C T)
    (h0 : ∀ a, (Θ.fwd a).X 0 =ᵐ[μ] (Θ'.fwd a).X 0) :
    (∀ a i, (Θ.fwd a).X i =ᵐ[μ] (Θ'.fwd a).X i) ∧ (∀ c i, (Θ.bwd c).Y i =ᵐ[μ] (Θ'.bwd c).Y i)
      ∧ (∀ c i, (Θ.bwd c).M i =ᵐ[μ] (Θ'.bwd c).M i)
      ∧ ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θ'.bwd c).Z i := by
  have hN1 := (nodeHyps_interp hT hc.β₁_nonneg hc.β₂_nonneg hN hJ zero_le_one le_rfl).1
  rw [Coeffs.interp_one] at hN1
  have hLip := lipschitzDiff_of_follows hT hD hN1.lipschitz hN1.terminalLipschitz hf hf'
  have hmono := monotoneDiff_of_follows G hT hD hN1.monotone hN1.terminalMonotone hf hf'
  have hst := stability_of_rank_mesh hG hm hn hc.min_one hs hs'.isPerturbedScheme_zero
    (by positivity) hLip hmono hNT hτ
  rw [dataSq_zero] at hst
  exact eq_of_stability Θ Θ' hst h0

/-- **Discrete well-posedness** (Theorem 3.8): under the hypotheses of `exists_isScheme_follows`,
on a grid of horizon `N τ ≤ T` and mesh `τ ≤ τ⋆ = wpMesh G L T α β₁ β₂`, for every
square-integrable `ℱ₀`-measurable datum `ξ₀` there is an exact discrete solution `Θπ` following
`C` with initial value `ξ₀`, and every exact discrete solution following `C` with initial value
almost everywhere `ξ₀` agrees with it coordinate by coordinate, almost everywhere. -/
theorem wellPosed (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hT : 0 ≤ T) (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C)
    (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T) (hNT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ wpMesh G L T α β₁ β₂) {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
    (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) :
    ∃ Θπ : HVecTuple D n m, Θπ.IsScheme ∧ Θπ.Follows C T ∧ (∀ a, (Θπ.fwd a).X 0 = ξ₀ a)
      ∧ ∀ Θ' : HVecTuple D n m, Θ'.IsScheme → Θ'.Follows C T →
        (∀ a, (Θ'.fwd a).X 0 =ᵐ[μ] ξ₀ a) →
        (∀ a i, (Θ'.fwd a).X i =ᵐ[μ] (Θπ.fwd a).X i)
          ∧ (∀ c i, (Θ'.bwd c).Y i =ᵐ[μ] (Θπ.bwd c).Y i)
          ∧ (∀ c i, (Θ'.bwd c).M i =ᵐ[μ] (Θπ.bwd c).M i)
          ∧ ∀ c i, (Θ'.bwd c).Z i =ᵐ[μ] (Θπ.bwd c).Z i := by
  obtain ⟨Θπ, hs, hf, h0⟩ := exists_isScheme_follows hG hm hn hc hT hN hJ hD hNT hτ hξ hξm
  refine ⟨Θπ, hs, hf, h0, fun Θ' hs' hf' h0' => ?_⟩
  exact ae_eq_of_isScheme_follows hG hm hn hc hT hN hJ hD hNT hτ hs' hs hf' hf
    fun a => (h0' a).trans (Filter.EventuallyEq.of_eq (h0 a).symm)

/-! ### Existence from stability along the homotopy -/

/-- **Existence by continuation from stability along the homotopy** (steps (ii)–(iv) of
Appendix A.3): under `NodeHyps` with constants `L` and `G, α, β₁, β₂`, `β₁, β₂ ≥ 0`, and the
joint Borel measurability of §2.3, with the node σ-algebras of the drivers inside `ℱ`, on a grid of
horizon `N τ ≤ T`, if every level `(1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, is stable between sources
with a common constant `C_s ≥ 0`, then for every square-integrable `ℱ₀`-measurable datum `ξ₀`
there is an exact discrete solution `Θπ`, following `C`, with initial value `ξ₀`. -/
theorem exists_isScheme_follows_of_stableLevel (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hT : 0 ≤ T)
    (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C) (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T)
    (hNT : (N : ℝ) * D.τ ≤ T) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hSt : ∀ l, 0 ≤ l → l ≤ 1 →
      StableLevel D ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T Cs)
    {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
    (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) :
    ∃ Θπ : HVecTuple D n m, Θπ.IsScheme ∧ Θπ.Follows C T ∧ ∀ a, (Θπ.fwd a).X 0 = ξ₀ a := by
  have hC₀ := nodeLipschitz_linearGenerator (ℱ := ℱ) (P := μ) (T := T) (N := N) (ν := ν)
    (d := d) G hβ₁ hβ₂
  have hC₁ := hN.nodeLipschitz hJ
  have hA : 0 ≤ Cs * homLip (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L T :=
    mul_nonneg hCs (homLip_nonneg _ _ _)
  have hbase : WellPosedFor D (linearGenerator G β₁ β₂ : Coeffs ν n m d) T :=
    fun s _ hξ hξm => by
      obtain ⟨Θ, hs, -, h0⟩ := exists_solves_linearGenerator G T hβ₁ hβ₂ s hξ hξm
      exact ⟨Θ, hs, h0⟩
  have hWP := wellPosedFor_level hT hD hNT _ C hC₀ hC₁ hCs hbase hSt
    (inv_nonneg.mpr (by linarith)) (step_sq_mul_lt_one hA)
    ⌈1 + Cs * homLip (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L T⌉₊
  have hlev : level (1 + Cs * homLip (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L T)⁻¹
      ⌈1 + Cs * homLip (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖) L T⌉₊ = 1 := by
    refine level_eq_one ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), one_mul]
    exact Nat.le_ceil _
  rw [hlev, Coeffs.interp_one] at hWP
  obtain ⟨Θ, hΘ, hX0⟩ := hWP HVecPert.zero ξ₀ hξ hξm
  obtain ⟨hs, hf⟩ := isScheme_following_of_solves_zero hT hC₁ hD hΘ
  exact ⟨_, hs, hf, hX0⟩

end HVecTuple

end APosteriori.CoupledFBSDEJ
