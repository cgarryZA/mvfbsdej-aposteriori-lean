/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.FrozenLaw.Pointwise
import APosteriori.HVecHomotopy

/-!
# Coefficients frozen along the nodes of a grid

For laws `μ_0, …, μ_{N−1}` on the tuple space and a law `ρ` on `ℝⁿ`, the coefficients frozen along
the uniform grid are, on the cell of the node `t_i`, the coefficients frozen at `t_i` and `μ_i`,
with the terminal function frozen at `ρ`. They depend neither on the law argument nor, within a
cell, on the time, are jointly Borel, and satisfy the pointwise conditions at every time. Pointwise
conditions give Assumptions 2.3 and 2.5 and the node hypotheses over every filtered probability
space.

## Main definitions

* `cellIdx T N t` — the index in `{0, …, N − 1}` of the cell of `t`.
* `gridFrozen C T N μ ρ` — the coefficients frozen along the grid.

## Main statements

* `PointwiseHyps.assumption23`, `PointwiseHyps.assumption25`, `PointwiseHyps.nodeHyps` — the
  assumptions along the diagonal.
* `jointBorel_gridFrozen`, `pointwiseHyps_gridFrozen` — the frozen coefficients are admissible.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness APosteriori.WellPosedness.System

namespace APosteriori.FrozenLaw
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E]
  {G : Matrix (Fin m) (Fin n) ℝ} {T L α β₁ β₂ : ℝ} {N : ℕ} {C : Coeffs ν n m d}

/-! ### The assumptions along the diagonal -/

namespace PointwiseHyps

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem diagonalLipschitzHAt (h : PointwiseHyps G L α β₁ β₂ C) (hL : 0 ≤ L) (t : ℝ) :
    DiagonalLipschitzHAt ℱ P t L C := fun Θ Θ' _ _ _ _ => ae_of_all _ fun ω =>
  (h.lip t (Θ ω) (Θ' ω) _ _).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (w2H_nonneg _ _)) hL)

theorem diagonalMonotoneAt (h : PointwiseHyps G L α β₁ β₂ C) (hL : 0 ≤ L) (hJ : JointBorel T C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : DiagonalMonotoneAt ℱ P t G β₁ β₂ C :=
  fun _ _ hΘ hΘ' hΘ2 hΘ2' => integral_mono
    (APosteriori.integrable_interiorPairing_of_diagonalLipschitzHAt (jointBorel_iff.1 hJ).1 ht
      (h.diagonalLipschitzHAt hL t) hΘ hΘ' hΘ2 hΘ2')
    (integrable_dissipation_diagDiff _ _ _ β₁ β₂ C t _ _ hΘ2 hΘ2') fun _ => h.mono t _ _ _ _

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem terminalLipschitz (h : PointwiseHyps G L α β₁ β₂ C) (hL : 0 ≤ L) :
    TerminalLipschitz ℱ P T L C.g := fun ξ ξ' _ _ _ _ => ae_of_all _ fun ω =>
  (h.lip_g (ξ ω) (ξ' ω) _ _).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (w2P_nonneg _ _)) hL)

/-- **The pointwise conditions give Assumption 2.3** over every filtered probability space. -/
theorem assumption23 (h : PointwiseHyps G L α β₁ β₂ C) (hL : 0 ≤ L) : Assumption23 ℱ P T L C :=
  assumption23_iff.2 ⟨hL, ae_of_all _ fun t => h.diagonalLipschitzHAt hL t, h.terminalLipschitz hL⟩

theorem terminalMonotone (h : PointwiseHyps G L α β₁ β₂ C) (hL : 0 ≤ L) (hJ : JointBorel T C) :
    TerminalMonotone ℱ P T G α C.g := fun ξ ξ' hξ hξ' hξ2 hξ2' => by
  rw [← integral_const_mul]
  refine integral_mono ?_ (integrable_terminalPairing hJ (h.terminalLipschitz hL) hξ hξ' hξ2 hξ2')
    fun ω => h.mono_g _ _ _ _
  exact (((GX G).comp_memLp' (hξ2.sub hξ2')).integrable_norm_pow two_ne_zero).const_mul α

/-- **The pointwise conditions give Assumption 2.5** over every filtered probability space. -/
theorem assumption25 (h : PointwiseHyps G L α β₁ β₂ C) (hL : 0 ≤ L) (hJ : JointBorel T C)
    (hc : Constants n m α β₁ β₂) : Assumption25 ℱ P T G α β₁ β₂ C :=
  Assumption25.of_monotone hJ (h.assumption23 hL) hc
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact h.diagonalMonotoneAt hL hJ ht)
    (h.terminalMonotone hL hJ)

/-- **The pointwise conditions give the node hypotheses** on every grid. -/
theorem nodeHyps (h : PointwiseHyps G L α β₁ β₂ C) (hL : 0 ≤ L) (hJ : JointBorel T C)
    (hT : 0 < T) (N : ℕ) : NodeHyps ℱ P T N G L α β₁ β₂ C where
  lipschitz _ _ := h.diagonalLipschitzHAt hL _
  monotone _ hi := h.diagonalMonotoneAt hL hJ (Set.Ico_subset_Icc_self (gridPt_mem_Ico hT hi))
  terminalLipschitz := h.terminalLipschitz hL
  terminalMonotone := h.terminalMonotone hL hJ

end PointwiseHyps

/-! ### Freezing along the grid -/

/-- The index in `{0, …, N − 1}` of the cell of the uniform grid containing the time `t`. -/
noncomputable def cellIdx (T : ℝ) (N : ℕ) (t : ℝ) : ℕ := min ⌊t / (T / N)⌋₊ (N - 1)

theorem cellIdx_lt (hN : 0 < N) (T t : ℝ) : cellIdx T N t < N :=
  (min_le_right _ _).trans_lt (Nat.sub_lt hN one_pos)

theorem measurable_cellIdx (T : ℝ) (N : ℕ) : Measurable (cellIdx T N) :=
  (Nat.measurable_floor.comp (measurable_id.div_const _)).min measurable_const

/-- The node `t_i`, `i < N`, lies in the cell of index `i`. -/
theorem cellIdx_gridPt (hT : 0 < T) {i : ℕ} (hi : i < N) : cellIdx T N (gridPt T N i) = i := by
  have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.2 (Nat.zero_lt_of_lt hi))
  have h1 : ⌊gridPt T N i / (T / N)⌋₊ = i := floor_div_eq_of_mem_Ico hτ
    ⟨le_rfl, mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hτ⟩
  rw [cellIdx, h1]
  exact min_eq_left (Nat.le_sub_one_of_lt hi)

/-- **The coefficients frozen along the uniform grid**: on the cell of the node `t_i` they are
frozen at `t_i` and `μ_i`, and the terminal function is frozen at `ρ`. -/
noncomputable def gridFrozen (C : Coeffs ν n m d) (T : ℝ) (N : ℕ) (μ : ℕ → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) : Coeffs ν n m d where
  b t θ _ := freeze (C.b (gridPt T N (cellIdx T N t))) (μ (cellIdx T N t)) θ
  σ t θ _ := freeze (C.σ (gridPt T N (cellIdx T N t))) (μ (cellIdx T N t)) θ
  h t θ _ := freeze (C.h (gridPt T N (cellIdx T N t))) (μ (cellIdx T N t)) θ
  f t θ _ := freeze (C.f (gridPt T N (cellIdx T N t))) (μ (cellIdx T N t)) θ
  g x _ := freeze C.g ρ x

variable {μ : ℕ → P2 (TupleH ν n m d)} {ρ : P2 (EuclideanSpace ℝ (Fin n))}

/-- At the node `t_i` the frozen coefficients are those frozen at `t_i` and `μ_i`. -/
theorem gridFrozen_gridPt (hT : 0 < T) {i : ℕ} (hi : i < N) (θ : TupleH ν n m d)
    (η : P2 (TupleH ν n m d)) :
    (gridFrozen C T N μ ρ).b (gridPt T N i) θ η = freeze (C.b (gridPt T N i)) (μ i) θ
      ∧ (gridFrozen C T N μ ρ).σ (gridPt T N i) θ η = freeze (C.σ (gridPt T N i)) (μ i) θ
      ∧ (gridFrozen C T N μ ρ).h (gridPt T N i) θ η = freeze (C.h (gridPt T N i)) (μ i) θ
      ∧ (gridFrozen C T N μ ρ).f (gridPt T N i) θ η = freeze (C.f (gridPt T N i)) (μ i) θ := by
  simp only [gridFrozen, cellIdx_gridPt hT hi, and_self]

/-- **The coefficients frozen along the grid satisfy the pointwise conditions at every time**, with
the same constants. -/
theorem pointwiseHyps_gridFrozen (hN : 0 < N) (hL : 0 ≤ L)
    (hl : ∀ i < N, CouplingLipAt (gridPt T N i) L C)
    (hm : ∀ i < N, CouplingMonoAt (gridPt T N i) G β₁ β₂ C)
    (hlg : CouplingTerminalLipschitz L C.g) (hmg : CouplingTerminalMono25 G α C.g) :
    PointwiseHyps G L α β₁ β₂ (gridFrozen C T N μ ρ) := by
  have key := fun t => pointwiseHyps_frozenAt hL (hl _ (cellIdx_lt hN T t))
    (hm _ (cellIdx_lt hN T t)) hlg hmg (μ (cellIdx T N t)) ρ
  exact ⟨fun t => (key t).lip t, fun t => (key t).mono t, (key 0).lip_g, (key 0).mono_g⟩

/-- A family of maps indexed by the cells, each measurable, is jointly Borel. -/
theorem measurable_cellwise {W : Type*} [TopologicalSpace W] {φ : ℕ → TupleH ν n m d → W}
    (hN : 0 < N) (hφ : ∀ i < N, Continuous (φ i)) :
    Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d), borel W]
      fun p => φ (cellIdx T N p.1) p.2.1 := by
  letI : MeasurableSpace W := borel W
  haveI : BorelSpace W := ⟨rfl⟩
  rw [← BorelSpace.measurable_eq (α := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d)]
  have h1 : Measurable fun p : ℕ × TupleH ν n m d => φ (min p.1 (N - 1)) p.2 :=
    measurable_from_prod_countable_right fun i =>
      (hφ _ ((min_le_right _ _).trans_lt (Nat.sub_lt hN one_pos))).measurable
  have h2 : Measurable fun p : Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d =>
      (cellIdx T N p.1, p.2.1) :=
    ((measurable_cellIdx T N).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      measurable_snd.fst
  convert h1.comp h2 using 2 with p
  simp only [Function.comp_apply, min_eq_left (Nat.le_sub_one_of_lt (cellIdx_lt hN T _))]

/-- **The coefficients frozen along the grid are jointly Borel.** -/
theorem jointBorel_gridFrozen (hN : 0 < N) (hL : 0 ≤ L)
    (hl : ∀ i < N, CouplingLipAt (gridPt T N i) L C) (hlg : CouplingTerminalLipschitz L C.g) :
    JointBorel T (gridFrozen C T N μ ρ) where
  b_meas := measurable_cellwise (φ := fun i => freeze (C.b (gridPt T N i)) (μ i)) hN fun i hi =>
    (hl i hi).b.continuous_freeze lawDist_w2H hL tupleNorm_zero' continuous_tupleNorm' _
  σ_meas := measurable_cellwise (φ := fun i => freeze (C.σ (gridPt T N i)) (μ i)) hN fun i hi =>
    (hl i hi).σ.continuous_freeze lawDist_w2H hL tupleNorm_zero' continuous_tupleNorm' _
  h_meas := measurable_cellwise (φ := fun i => freeze (C.h (gridPt T N i)) (μ i)) hN fun i hi =>
    (hl i hi).h.continuous_freeze lawDist_w2H hL tupleNorm_zero' continuous_tupleNorm' _
  f_meas := measurable_cellwise (φ := fun i => freeze (C.f (gridPt T N i)) (μ i)) hN fun i hi =>
    (hl i hi).f.continuous_freeze lawDist_w2H hL tupleNorm_zero' continuous_tupleNorm' _
  g_meas := by
    have hc : Continuous (freeze C.g ρ) :=
      CouplingLip.continuous_freeze (N := (‖·‖)) hlg lawDist_w2P hL norm_zero continuous_norm ρ
    exact (hc.comp continuous_fst).borel_measurable

end APosteriori.FrozenLaw
