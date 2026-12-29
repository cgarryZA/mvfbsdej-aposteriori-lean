/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.FrozenLaw.Nodes
import APosteriori.HVecSolves
import APosteriori.StateIncrement

/-!
# The discrete scheme with its own laws frozen

Along a vector tuple `Θ` on the uniform grid the scheme evaluates the coefficients at the laws `μ_i`
of the node states and at the law of `X_N`. Freezing the coefficients along the grid at these laws
gives coefficients that depend neither on the law argument nor on the randomness, satisfy the
Lipschitz and `G`-monotonicity conditions at every pair of points with the constants of Assumptions
2.3 and 2.5, and take almost surely the same values along `Θ`. A solution of the scheme therefore
solves the scheme of the frozen coefficients. The origin values of the frozen coefficients at the
node `t_i` are bounded by those of the coefficients and by the energy `E‖Θ_i‖²`.

## Main definitions

* `HVecTuple.nodeLaw`, `HVecTuple.frozenCoeffs` — the laws of the node states and the coefficients
  frozen at them.

## Main statements

* `HVecTuple.solves_frozenCoeffs_iff` — `Θ` solves the scheme of `C` with a source if and only if it
  solves the scheme of the frozen coefficients with that source.
* `HVecTuple.pointwiseHyps_frozenCoeffs`, `HVecTuple.jointBorel_frozenCoeffs` — the frozen
  coefficients are admissible.
* `HVecTuple.exists_isScheme_follows_frozenCoeffs` — the exact solution of the scheme, read with the
  frozen coefficients.
* `HVecTuple.exists_origin_frozenCoeffs_sq_le` — the origin values.
-/

open MeasureTheory Filter Topology WithLp MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  APosteriori.Law APosteriori.WellPosedness APosteriori.WellPosedness.System APosteriori.FrozenLaw

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {T L α β₁ β₂ : ℝ} {C C' : Coeffs ν n m d}
  {ℱ : Filtration ℝ mΩ} {Θ : HVecTuple D n m} {s : HVecPert D n m}

/-- **The scheme along almost everywhere equal evaluations.** -/
theorem Solves.congr_coeffs (h : Θ.Solves C T s)
    (hb : ∀ i a, Θ.evalB C T i a =ᵐ[P] Θ.evalB C' T i a)
    (hs : ∀ i a, Θ.evalS C T i a =ᵐ[P] Θ.evalS C' T i a)
    (hf : ∀ i c, Θ.evalF C T i c =ᵐ[P] Θ.evalF C' T i c)
    (hg : ∀ c, Θ.evalG C c =ᵐ[P] Θ.evalG C' c) : Θ.Solves C' T s where
  forward i a := by
    obtain ⟨S, hS, hX⟩ := h.forward i a
    refine ⟨S, hS.trans (hs i a), ?_⟩
    filter_upwards [hX, hb i a] with ω h1 h2
    rw [h1, h2]
  backward i c := by
    filter_upwards [h.backward i c, hf i c] with ω h1 h2
    rw [h1, h2]
  terminal c := by
    filter_upwards [h.terminal c, hg c] with ω h1 h2
    rw [h1, h2]

variable (Θ) in
/-- The law of the node state `Θ_i`, `i < N`. -/
noncomputable def nodeLaw (i : ℕ) : P2 (TupleH ν n m d) :=
  if hi : i < N then lawP2 P (Θ.nodeState ⟨i, hi⟩) else P2.dirac 0

theorem nodeLaw_coe (i : Fin N) : Θ.nodeLaw i = lawP2 P (Θ.nodeState i) := dif_pos i.isLt

/-- **The coefficients frozen along `Θ`**: at the node `t_i` frozen at the law of the node state
`Θ_i`, with the terminal function frozen at the law of `X_N`. -/
noncomputable def frozenCoeffs (Θ : HVecTuple D n m) (C : Coeffs ν n m d) (T : ℝ) :
    Coeffs ν n m d :=
  gridFrozen C T N Θ.nodeLaw (lawP2 P (Θ.xAt (Fin.last N)))

/-- **The frozen coefficients take almost surely the values of the coefficients** along the node
states. -/
theorem ae_frozenCoeffs_eq (hT : 0 < T) (hL : 0 ≤ L) (i : Fin N)
    (hl : CouplingLipAt (gridPt T N i) L C) (η : P2 (TupleH ν n m d)) : ∀ᵐ ω ∂P,
    (Θ.frozenCoeffs C T).b (gridPt T N i) (Θ.nodeState i ω) η
        = C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 P (Θ.nodeState i))
      ∧ (Θ.frozenCoeffs C T).σ (gridPt T N i) (Θ.nodeState i ω) η
        = C.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 P (Θ.nodeState i))
      ∧ (Θ.frozenCoeffs C T).h (gridPt T N i) (Θ.nodeState i ω) η
        = C.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 P (Θ.nodeState i))
      ∧ (Θ.frozenCoeffs C T).f (gridPt T N i) (Θ.nodeState i ω) η
        = C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 P (Θ.nodeState i)) := by
  have h1 := hl.ae_freeze_eq hL (lawP2 P (Θ.nodeState i))
  rw [lawP2_law (Θ.memLp_nodeState i)] at h1
  filter_upwards [ae_of_ae_map (Θ.memLp_nodeState i).aestronglyMeasurable.aemeasurable h1]
    with ω hω
  obtain ⟨e1, e2, e3, e4⟩ := gridFrozen_gridPt (C := C) (μ := Θ.nodeLaw)
    (ρ := lawP2 P (Θ.xAt (Fin.last N))) hT i.isLt (Θ.nodeState i ω) η
  rw [nodeLaw_coe] at e1 e2 e3 e4
  exact ⟨e1.trans hω.1, e2.trans hω.2.1, e3.trans hω.2.2.1, e4.trans hω.2.2.2⟩

theorem ae_frozenCoeffs_g_eq (hL : 0 ≤ L) (hlg : CouplingTerminalLipschitz L C.g)
    (η : P2 (EuclideanSpace ℝ (Fin n))) : ∀ᵐ ω ∂P,
    (Θ.frozenCoeffs C T).g (Θ.xAt (Fin.last N) ω) η
      = C.g (Θ.xAt (Fin.last N) ω) (lawP2 P (Θ.xAt (Fin.last N))) := by
  have h1 := ae_freeze_g_eq hL hlg (lawP2 P (Θ.xAt (Fin.last N)))
  rw [lawP2_law (Θ.memLp_xAt _)] at h1
  exact ae_of_ae_map (Θ.memLp_xAt _).aestronglyMeasurable.aemeasurable h1

section Frozen

variable (hT : 0 < T) (hJ : JointBorel T C) (hreg : CoeffTimeRegular T C)
  (hU : SupportsUniform ℱ P) (h23 : Assumption23 ℱ P T L C)
include hT hJ hreg hU h23

/-- **Freezing the laws of a tuple**: `Θ` solves the scheme of `C` with the source `s` if and only
if it solves the scheme of the coefficients frozen along `Θ` with the source `s`. -/
theorem solves_frozenCoeffs_iff : Θ.Solves C T s ↔ Θ.Solves (Θ.frozenCoeffs C T) T s := by
  have hl := fun i : Fin N =>
    couplingLipAt_of_coeffTimeRegular hJ hreg hU h23 (gridPt_mem_Ico hT i.isLt)
  have hlg := (terminalLipschitz_iff_coupling hJ.measurable_g_section hU hT).1 h23.terminal
  have key := fun i : Fin N => Θ.ae_frozenCoeffs_eq hT h23.nonneg i (hl i)
    (lawP2 P (Θ.nodeState i))
  have hb : ∀ i a, Θ.evalB C T i a =ᵐ[P] Θ.evalB (Θ.frozenCoeffs C T) T i a := fun i a => by
    filter_upwards [key i] with ω hω
    simp only [evalB, hω.1]
  have hs : ∀ i a, Θ.evalS C T i a =ᵐ[P] Θ.evalS (Θ.frozenCoeffs C T) T i a := fun i a => by
    filter_upwards [key i] with ω hω
    simp only [evalS, hω.2.1, hω.2.2.1]
  have hf : ∀ i c, Θ.evalF C T i c =ᵐ[P] Θ.evalF (Θ.frozenCoeffs C T) T i c := fun i c => by
    filter_upwards [key i] with ω hω
    simp only [evalF, hω.2.2.2]
  have hg : ∀ c, Θ.evalG C c =ᵐ[P] Θ.evalG (Θ.frozenCoeffs C T) c := fun c => by
    filter_upwards [Θ.ae_frozenCoeffs_g_eq (T := T) h23.nonneg hlg
      (lawP2 P (Θ.xAt (Fin.last N)))] with ω hω
    simp only [evalG, hω]
  exact ⟨fun h => h.congr_coeffs hb hs hf hg, fun h => h.congr_coeffs (fun i a => (hb i a).symm)
    (fun i a => (hs i a).symm) (fun i c => (hf i c).symm) fun c => (hg c).symm⟩

/-- **The frozen coefficients are jointly Borel.** -/
theorem jointBorel_frozenCoeffs (hN : 0 < N) : JointBorel T (Θ.frozenCoeffs C T) :=
  jointBorel_gridFrozen hN h23.nonneg
    (fun _ hi => couplingLipAt_of_coeffTimeRegular hJ hreg hU h23 (gridPt_mem_Ico hT hi))
    ((terminalLipschitz_iff_coupling hJ.measurable_g_section hU hT).1 h23.terminal)

/-- **The frozen coefficients satisfy the pointwise conditions** with the constants of
Assumptions 2.3 and 2.5. -/
theorem pointwiseHyps_frozenCoeffs (hN : 0 < N) (h25 : Assumption25 ℱ P T G α β₁ β₂ C) :
    PointwiseHyps G L α β₁ β₂ (Θ.frozenCoeffs C T) :=
  pointwiseHyps_gridFrozen hN h23.nonneg
    (fun _ hi => couplingLipAt_of_coeffTimeRegular hJ hreg hU h23 (gridPt_mem_Ico hT hi))
    (fun _ hi => couplingMonoAt_of_coeffTimeRegular hT hJ hreg hU h23 h25 (gridPt_mem_Ico hT hi))
    ((terminalLipschitz_iff_coupling hJ.measurable_g_section hU hT).1 h23.terminal)
    ((terminal25_iff_coupling hJ.measurable_g_section hU hT).1 h25.terminal)

/-- **The exact solution of the scheme, read with the frozen coefficients**: an exact solution
following `C` has the state of an exact solution following the coefficients frozen along it. -/
theorem exists_isScheme_follows_frozenCoeffs (hN : 0 < N) (h25 : Assumption25 ℱ P T G α β₁ β₂ C)
    (hD : D.LeFiltration ℱ T) (hΘ : Θ.IsScheme) (hf : Θ.Follows C T) :
    ∃ Θ' : HVecTuple D n m, Θ'.IsScheme ∧ Θ'.Follows (Θ.frozenCoeffs C T) T
      ∧ (∀ a, (Θ'.fwd a).X = (Θ.fwd a).X) ∧ (∀ c, (Θ'.bwd c).Y = (Θ.bwd c).Y)
      ∧ (∀ c, (Θ'.bwd c).Z = (Θ.bwd c).Z) ∧ ∀ c, (Θ'.bwd c).M = (Θ.bwd c).M := by
  have hJ' := jointBorel_frozenCoeffs (Θ := Θ) hT hJ hreg hU h23 hN
  have hH : NodeHyps ℱ P T N G L α β₁ β₂ (Θ.frozenCoeffs C T) :=
    (pointwiseHyps_frozenCoeffs hT hJ hreg hU h23 hN h25).nodeHyps h23.nonneg hJ' hT N
  have h1 := (solves_frozenCoeffs_iff hT hJ hreg hU h23).1
    (solves_of_isPerturbedScheme hΘ.isPerturbedScheme_zero hf)
  have h2 := isScheme_following_of_solves_zero hT.le (hH.nodeLipschitz hJ') hD h1
  exact ⟨_, h2.1, h2.2, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **The origin values of the frozen coefficients at a node**: the sum of the norms of
`b, σ, h, f` at the origin is at most that of the coefficients at `(t_i, 0, δ₀)` plus
`L (E‖Θ_i‖²)^{1/2}`. -/
theorem sum_norm_frozenCoeffs_zero_le (i : Fin N) (η : P2 (TupleH ν n m d)) :
    ‖(Θ.frozenCoeffs C T).b (gridPt T N i) 0 η‖ + ‖(Θ.frozenCoeffs C T).σ (gridPt T N i) 0 η‖
        + ‖(Θ.frozenCoeffs C T).h (gridPt T N i) 0 η‖
        + ‖(Θ.frozenCoeffs C T).f (gridPt T N i) 0 η‖
      ≤ ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖ + ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖
        + ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖ + ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖
        + L * Real.sqrt (∫ ω, channelSq (Θ.nodeState i ω) ∂P) := by
  have hl := couplingLipAt_of_coeffTimeRegular hJ hreg hU h23 (gridPt_mem_Ico hT i.isLt)
  obtain ⟨e1, e2, e3, e4⟩ := gridFrozen_gridPt (C := C) (μ := Θ.nodeLaw)
    (ρ := lawP2 P (Θ.xAt (Fin.last N))) hT i.isLt 0 η
  rw [nodeLaw_coe] at e1 e2 e3 e4
  simp only [frozenCoeffs, e1, e2, e3, e4]
  refine (hl.sum_norm_freeze_zero_le h23.nonneg _).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) h23.nonneg) _)
  have h1 := w2H_lawP2_sq_le (Θ.memLp_nodeState i) (memLp_const (μ := P) (0 : TupleH ν n m d))
  rw [lawP2_const_zero] at h1
  simpa only [sub_zero] using h1

omit hreg in
/-- The terminal function frozen along `Θ` at the origin. -/
theorem norm_frozenCoeffs_g_zero_le (η : P2 (EuclideanSpace ℝ (Fin n))) :
    ‖(Θ.frozenCoeffs C T).g 0 η‖
      ≤ ‖C.g 0 (P2.dirac 0)‖ + L * Real.sqrt (∫ ω, ‖Θ.xAt (Fin.last N) ω‖ ^ 2 ∂P) := by
  have hlg := (terminalLipschitz_iff_coupling hJ.measurable_g_section hU hT).1 h23.terminal
  refine (norm_freeze_g_zero_le h23.nonneg hlg _).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) h23.nonneg) _)
  have h1 := w2P_lawP2_sq_le (Θ.memLp_xAt (Fin.last N))
    (memLp_const (μ := P) (0 : EuclideanSpace ℝ (Fin n)))
  rw [lawP2_const_zero] at h1
  simpa only [sub_zero] using h1

end Frozen

/-- **The origin values of the frozen coefficients are bounded by the energies of the node
states**: there is a constant depending on the coefficients, `T` and `L` alone with
`(Σ_ψ ‖ψ_i(0)‖)² ≤ K (1 + E‖Θ_i‖²)` and `|ĝ(0)|² ≤ K (1 + E|X_N|²)`, on every grid and along every
tuple. -/
theorem exists_origin_frozenCoeffs_sq_le (hT : 0 < T) (hJ : JointBorel T C)
    (hreg : CoeffTimeRegular T C) (L : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℝ mΩ}, SupportsUniform ℱ P → Assumption23 ℱ P T L C →
      ∀ {N : ℕ} {D : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
        (Θ : HVecTuple D n m),
      (∀ (i : Fin N) (η : P2 (TupleH ν n m d)),
        (‖(Θ.frozenCoeffs C T).b (gridPt T N i) 0 η‖ + ‖(Θ.frozenCoeffs C T).σ (gridPt T N i) 0 η‖
          + ‖(Θ.frozenCoeffs C T).h (gridPt T N i) 0 η‖
          + ‖(Θ.frozenCoeffs C T).f (gridPt T N i) 0 η‖) ^ 2
            ≤ K * (1 + ∫ ω, channelSq (Θ.nodeState i ω) ∂P))
      ∧ ∀ η : P2 (EuclideanSpace ℝ (Fin n)), ‖(Θ.frozenCoeffs C T).g 0 η‖ ^ 2
          ≤ K * (1 + ∫ ω, ‖Θ.xAt (Fin.last N) ω‖ ^ 2 ∂P) := by
  obtain ⟨B, hB, hle⟩ := hreg.exists_originSq_le
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖C.b t 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ t 0 (P2.dirac 0)‖ ^ 2
      + ‖C.h t 0 (P2.dirac 0)‖ ^ 2 + ‖C.f t 0 (P2.dirac 0)‖ ^ 2 ≤ B.toReal := by
    intro t ht
    have h1 := ENNReal.toReal_mono hB (hle t ht)
    unfold originSq at h1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
      (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h1
    simpa only [ENNReal.toReal_pow, toReal_enorm] using h1
  set g₀ := ‖C.g 0 (P2.dirac 0)‖
  have hB0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  refine ⟨8 * B.toReal + 2 * g₀ ^ 2 + 2 * L ^ 2, by positivity, ?_⟩
  intro Ω mΩ P _ ℱ hU h23 N D Θ
  have sq : ∀ a A e : ℝ, 0 ≤ a → 0 ≤ e → a ≤ A + L * Real.sqrt e →
      a ^ 2 ≤ 2 * A ^ 2 + 2 * L ^ 2 * e := fun a A e ha he h => by
    have h1 := pow_le_pow_left₀ ha h 2
    nlinarith [sq_nonneg (A - L * Real.sqrt e), Real.sq_sqrt he]
  constructor
  · intro i η
    have he : 0 ≤ ∫ ω, channelSq (Θ.nodeState i ω) ∂P :=
      integral_nonneg fun ω => by unfold channelSq; positivity
    refine (sq _ _ _ (by positivity) he
      (sum_norm_frozenCoeffs_zero_le hT hJ hreg hU h23 i η)).trans ?_
    have h1 := hK _ (Set.Ico_subset_Icc_self (gridPt_mem_Ico hT i.isLt))
    set b := ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖
    set σ := ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖
    set h := ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖
    set f := ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖
    have h2 : (b + σ + h + f) ^ 2 ≤ 4 * (b ^ 2 + σ ^ 2 + h ^ 2 + f ^ 2) := by
      nlinarith [sq_nonneg (b - σ), sq_nonneg (b - h), sq_nonneg (b - f), sq_nonneg (σ - h),
        sq_nonneg (σ - f), sq_nonneg (h - f)]
    nlinarith [mul_nonneg hB0 he, mul_nonneg (sq_nonneg g₀) he, sq_nonneg g₀, sq_nonneg L]
  · intro η
    have he : 0 ≤ ∫ ω, ‖Θ.xAt (Fin.last N) ω‖ ^ 2 ∂P := integral_nonneg fun ω => by positivity
    refine (sq _ _ _ (norm_nonneg _) he
      (norm_frozenCoeffs_g_zero_le hT hJ hU h23 η)).trans ?_
    nlinarith [mul_nonneg hB0 he, mul_nonneg (sq_nonneg g₀) he, sq_nonneg g₀, sq_nonneg L]

end HVecTuple

end APosteriori.CoupledFBSDEJ
