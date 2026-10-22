/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MModeEffectivity
import APosteriori.HVecRiccati
import APosteriori.Benchmark
import APosteriori.Spec.DiscreteTheorems

/-!
# The martingale of the linear benchmark vanishes

§6.1.1 of the a-posteriori paper: the exact discrete solution of the affine benchmark carries no
orthogonal martingale.

On the linear benchmark of §6.1.1 with `β₁, β₂ ≥ 0` the martingale of every exact solution
vanishes. If `Y_{i+1} = P_{i+1} X_{i+1} + p_{i+1}` with a deterministic matrix and offset, the
forward relation splits `Y_{i+1}` into an `ℱᵢ`-measurable variable and an increment
`Iᵢ (P_{i+1} sᵢ)`; the martingale increment is orthogonal to both, so it vanishes, and the
`ℱᵢ`-measurable part gives `(I + β₁ τ P_{i+1} Gᵀ) Yᵢ = (P_{i+1} + β₂ τ G) Xᵢ + r` with `r`
deterministic, since the state mean is. The block `I + β₁ τ P_{i+1} Gᵀ` is invertible along the
matrix Riccati recursion `P_N = G`, `Pᵢ = (I + β₁ τ P_{i+1} Gᵀ)⁻¹ (P_{i+1} + β₂ τ G)`, and backward
induction from `Y_N = G X_N + Ḡ G 𝔟_N` gives `Yᵢ = Pᵢ Xᵢ + pᵢ` at every node and `M ≡ 0`.

## Main statements

* `HBackwardData.dM_ae_eq_zero_of_Y_succ` — a backward state that is an `ℱᵢ`-measurable variable
  plus an increment carries no martingale increment.
* `HVecTuple.IsScheme.dM_ae_eq_zero_of_affine` — an affine backward state carries no martingale
  increment.
* `HVecTuple.exists_Y_ae_eq_riccatiMat_of_benchCoeffs` — the affine decoupling `Yᵢ = Pᵢ Xᵢ + pᵢ`
  of an exact solution of the linear benchmark.
* `HVecTuple.M_ae_eq_zero_of_benchCoeffs` — its martingale vanishes.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver APosteriori.OneStep
    MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
        MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The affine clause: the linear benchmark -/

section OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} {D : HGridDrivers μ N H}

/-- **The one-step orthogonal decomposition of a backward half**: if the backward Euler relation
holds at the node `i` and the backward state at `i + 1` is an `ℱᵢ`-measurable square-integrable
variable plus an increment, `Y_{i+1} = A + Iᵢ V`, then the martingale increment vanishes and
`Yᵢ − τ fᵢ = A`, almost everywhere. -/
theorem HBackwardData.dM_ae_eq_zero_of_Y_succ (B : HBackwardData D) (i : Fin N)
    (hB : B.Y i.succ =ᵐ[μ] fun ω => B.Y i.castSucc ω - D.τ * B.f i ω
      + (D.step i).incrFun (B.Zv i) ω + (B.M i.succ ω - B.M i.castSucc ω))
    {A : Ω → ℝ} (hA : MemLp A 2 μ) (hAm : StronglyMeasurable[D.ℱ i.castSucc] A)
    (V : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ)
    (hY : B.Y i.succ =ᵐ[μ] fun ω => A ω + (D.step i).incrFun V ω) :
    (fun ω => B.M i.succ ω - B.M i.castSucc ω) =ᵐ[μ] 0
      ∧ (fun ω => B.Y i.castSucc ω - D.τ * B.f i ω) =ᵐ[μ] A := by
  set W : Ω → ℝ := fun ω => A ω - (B.Y i.castSucc ω - D.τ * B.f i ω) with hW_def
  have hW : MemLp W 2 μ :=
    hA.sub ((B.memLp_Y i.castSucc).sub ((B.memLp_f i).const_mul D.τ))
  have hWm : StronglyMeasurable[D.ℱ i.castSucc] W :=
    hAm.sub ((B.adapted_Y i.castSucc).sub ((B.adapted_f i).const_mul D.τ))
  set dM : Lp ℝ 2 μ := (B.memLp_M i.succ).toLp _ - (B.memLp_M i.castSucc).toLp _ with hdM_def
  have hdM : dM = hW.toLp W + (D.step i).I (V - B.Zv i) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub ((B.memLp_M i.succ).toLp _) ((B.memLp_M i.castSucc).toLp _),
      (B.memLp_M i.succ).coeFn_toLp, (B.memLp_M i.castSucc).coeFn_toLp,
      Lp.coeFn_add (hW.toLp W) ((D.step i).I (V - B.Zv i)), hW.coeFn_toLp,
      (D.step i).coeFn_I_ae_eq_incrFun (V - B.Zv i), (D.step i).incrFun_sub V (B.Zv i), hB, hY]
      with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, h5, h6, h7, Pi.sub_apply]
    simp only [hW_def]
    linarith
  have h1 : inner ℝ (hW.toLp W) dM = 0 :=
    (HGridTuple.ofHalves HForwardData.zero B).isNodeMartingaleDifference_dMv.orth i hW hWm
  have h2 : inner ℝ ((D.step i).I (V - B.Zv i)) dM = 0 := B.M_orth i _
  have hdM0 : dM = 0 := by
    have h : inner ℝ dM dM = 0 := by
      nth_rewrite 1 [hdM]
      rw [inner_add_left, h1, h2, add_zero]
    exact inner_self_eq_zero.mp h
  have hW0 : hW.toLp W = 0 := by
    have e : hW.toLp W = -(D.step i).I (V - B.Zv i) := by
      rw [hdM0] at hdM
      exact eq_neg_of_add_eq_zero_left hdM.symm
    have h : inner ℝ (hW.toLp W) (hW.toLp W) = 0 := by
      nth_rewrite 2 [e]
      rw [inner_neg_right, (D.step i).inner_toLp_I_eq_zero (V - B.Zv i) hW hWm, neg_zero]
    exact inner_self_eq_zero.mp h
  refine ⟨?_, ?_⟩
  · have h0 : (dM : Ω → ℝ) =ᵐ[μ] 0 := by
      rw [hdM0]
      exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)
    filter_upwards [h0, Lp.coeFn_sub ((B.memLp_M i.succ).toLp _) ((B.memLp_M i.castSucc).toLp _),
      (B.memLp_M i.succ).coeFn_toLp, (B.memLp_M i.castSucc).coeFn_toLp] with ω h1 h2 h3 h4
    rw [hdM_def, h2, Pi.sub_apply, h3, h4] at h1
    exact h1
  · have h0 : (hW.toLp W : Ω → ℝ) =ᵐ[μ] 0 := by
      rw [hW0]
      exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)
    filter_upwards [h0, hW.coeFn_toLp] with ω h1 h2
    rw [h2, hW_def, Pi.zero_apply] at h1
    linarith

end OneStep

section Affine

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ} {D : HGridDrivers μ N H}

/-- **An affine backward state has no martingale increment**: for an exact vector solution, if
`Y_{c,i+1} = ∑ₐ P_{ca} X_{a,i+1} + p_c` almost everywhere for a deterministic matrix `P` and
offset `p`, then `ΔM_{c,i} = 0` and `Y_{c,i} − τ f_{c,i} = ∑ₐ P_{ca} (X_{a,i} + τ b_{a,i}) + p_c`
almost everywhere. -/
theorem HVecTuple.IsScheme.dM_ae_eq_zero_of_affine {Θ : HVecTuple D n m} (hs : Θ.IsScheme)
    (i : Fin N) (P : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (c : Fin m)
    (hY : (Θ.bwd c).Y i.succ =ᵐ[μ] fun ω => ∑ a, P c a * (Θ.fwd a).X i.succ ω + p c) :
    (fun ω => (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω) =ᵐ[μ] 0
      ∧ (fun ω => (Θ.bwd c).Y i.castSucc ω - D.τ * (Θ.bwd c).f i ω) =ᵐ[μ]
        fun ω => ∑ a, P c a * ((Θ.fwd a).X i.castSucc ω + D.τ * (Θ.fwd a).b i ω) + p c := by
  refine (Θ.bwd c).dM_ae_eq_zero_of_Y_succ i ((hs.bwd c).backward i) ?_ ?_
    (∑ a, P c a • (Θ.fwd a).sv i) ?_
  · exact (memLp_finsetSum _ fun a _ => (((Θ.fwd a).memLp_X i.castSucc).add
      (((Θ.fwd a).memLp_b i).const_mul D.τ)).const_mul (P c a)).add (memLp_const (p c))
  · exact (Finset.stronglyMeasurable_fun_sum _ fun a _ => (((Θ.fwd a).adapted_X i.castSucc).add
      (((Θ.fwd a).adapted_b i).const_mul D.τ)).const_mul (P c a)).add stronglyMeasurable_const
  · filter_upwards [hY, ae_all_iff.mpr fun a => hs.fwd a i,
      (D.step i).incrFun_sum_smul (fun a => P c a) fun a => (Θ.fwd a).sv i]
      with ω h1 h2 h3
    rw [h1, h3]
    simp only [h2, mul_add, Finset.sum_add_distrib]
    ring

end Affine

section Benchmark

open Matrix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {T : ℝ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable (Θ : HVecTuple D n m)

/-- The drift of the linear benchmark along the node state, in coordinates:
`b_{a,i} = ā (G⁺G mᵢ)_a − β₁ ∑_c G_{ca} Y_{c,i}`, with `mᵢ` the state mean of the law of the node
state. -/
theorem evalB_benchCoeffs (i : Fin N) (a : Fin n) (ω : Ω) :
    Θ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a ω
      = abar * kerPerpProj G (tupleMean (lawP2 μ (Θ.nodeState i))).1 a
        - β₁ * ∑ c, G c a * (Θ.bwd c).Y i.castSucc ω := by
  simp only [evalB, benchCoeffs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adjoint_GX_apply,
    nodeState, yAt_apply]

/-- The driver of the linear benchmark along the node state, in coordinates:
`f_{c,i} = β₂ ∑ₐ G_{ca} X_{a,i} + c̄ (G mᵢ)_c`. -/
theorem evalF_benchCoeffs (i : Fin N) (c : Fin m) (ω : Ω) :
    Θ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c ω
      = β₂ * ∑ a, G c a * (Θ.fwd a).X i.castSucc ω
        + cbar * GX G (tupleMean (lawP2 μ (Θ.nodeState i))).1 c := by
  simp only [evalF, benchCoeffs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, GX_apply,
    nodeState, xAt_apply]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal value of the linear benchmark along the terminal state, in coordinates:
`g_c = ∑ₐ G_{ca} X_{a,N} + Ḡ (G 𝔟_N)_c`, with `𝔟_N` the barycentre of the terminal law. -/
theorem evalG_benchCoeffs (c : Fin m) (ω : Ω) :
    Θ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c ω
      = ∑ a, G c a * (Θ.fwd a).X (Fin.last N) ω
        + Gbar * GX G (barycentre (lawP2 μ (Θ.xAt (Fin.last N)))) c := by
  simp only [evalG, benchCoeffs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, GX_apply,
    xAt_apply]

variable {Θ : HVecTuple D n m}

/-- **The affine decoupling of an exact solution of the linear benchmark**: for `β₁, β₂ ≥ 0`,
every exact solution following the benchmark coefficients has, at every node,
`Yₖ = Pₖ Xₖ + pₖ` almost everywhere, with `Pₖ` the matrix Riccati recursion `P_N = G`,
`Pᵢ = (I + β₁ τ P_{i+1} Gᵀ)⁻¹ (P_{i+1} + β₂ τ G)` and a deterministic offset `pₖ ∈ ℝᵐ`. -/
theorem exists_Y_ae_eq_riccatiMat_of_benchCoeffs (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hs : Θ.IsScheme) (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (k : Fin (N + 1)) :
    ∃ p : Fin m → ℝ, ∀ c, (Θ.bwd c).Y k =ᵐ[μ]
      fun ω => ∑ a, riccatiMat G β₁ β₂ D.τ N k c a * (Θ.fwd a).X k ω + p c := by
  induction k using Fin.reverseInduction with
  | last =>
    refine ⟨fun c => Gbar * GX G (barycentre (lawP2 μ (Θ.xAt (Fin.last N)))) c, fun c => ?_⟩
    filter_upwards [(hs.bwd c).terminal] with ω hω
    rw [hω, hf.g c, evalG_benchCoeffs, riccatiMat_last]
  | cast i ih =>
    obtain ⟨p, hp⟩ := ih
    set P' := riccatiMat G β₁ β₂ D.τ N i.succ with hP'
    set Mi : Matrix (Fin m) (Fin m) ℝ := 1 + (β₁ * D.τ) • (P' * Gᵀ) with hMi
    have hdet : IsUnit Mi.det :=
      (Matrix.isUnit_iff_isUnit_det Mi).mp (HLinearBase.isUnit_one_add_riccatiMat D hβ₁ hβ₂ i.succ)
    set mm : Fin n → ℝ := fun a => (tupleMean (lawP2 μ (Θ.nodeState i))).1 a with hmm
    set kk : Fin n → ℝ := fun a => kerPerpProj G (tupleMean (lawP2 μ (Θ.nodeState i))).1 a
      with hkk
    set r : Fin m → ℝ := p + (D.τ * abar) • (P' *ᵥ kk) + (D.τ * cbar) • (G *ᵥ mm) with hr
    refine ⟨Mi⁻¹ *ᵥ r, fun c => ?_⟩
    filter_upwards [ae_all_iff.mpr fun c => (hs.dM_ae_eq_zero_of_affine i P' p c (hp c)).2]
      with ω hω
    set y : Fin m → ℝ := fun c => (Θ.bwd c).Y i.castSucc ω with hy
    set x : Fin n → ℝ := fun a => (Θ.fwd a).X i.castSucc ω with hx
    have hω' : ∀ c, y c - D.τ * (β₂ * ∑ a, G c a * x a + cbar * ∑ a, G c a * mm a)
        = ∑ a, P' c a * (x a + D.τ * (abar * kk a - β₁ * ∑ c', G c' a * y c')) + p c := by
      intro c
      have h := hω c
      simp only [hf.f i c, hf.b i, evalF_benchCoeffs, evalB_benchCoeffs, GX_apply] at h
      exact h
    have hv : Mi *ᵥ y = (P' + (β₂ * D.τ) • G) *ᵥ x + r := by
      funext c
      have e1 : (Mi *ᵥ y) c = y c + β₁ * D.τ * ∑ a, P' c a * ∑ c', G c' a * y c' := by
        rw [hMi, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
      have e2 : ((P' + (β₂ * D.τ) • G) *ᵥ x) c
          = ∑ a, P' c a * x a + β₂ * D.τ * ∑ a, G c a * x a := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have e3 : r c = p c + D.τ * abar * ∑ a, P' c a * kk a
          + D.τ * cbar * ∑ a, G c a * mm a := by
        simp only [hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have e4 : ∑ a, P' c a * (x a + D.τ * (abar * kk a - β₁ * ∑ c', G c' a * y c'))
          = ∑ a, P' c a * x a + D.τ * abar * ∑ a, P' c a * kk a
            - D.τ * β₁ * ∑ a, P' c a * ∑ c', G c' a * y c' := by
        have hk : D.τ * abar * ∑ a, P' c a * kk a = ∑ a, D.τ * abar * (P' c a * kk a) :=
          Finset.mul_sum _ _ _
        have hS : D.τ * β₁ * ∑ a, P' c a * ∑ c', G c' a * y c'
            = ∑ a, D.τ * β₁ * (P' c a * ∑ c', G c' a * y c') :=
          Finset.mul_sum _ _ _
        rw [hk, hS, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      have h := hω' c
      rw [e4] at h
      rw [e1, Pi.add_apply, e2, e3]
      linear_combination h
    have hy' : y = riccatiMat G β₁ β₂ D.τ N i.castSucc *ᵥ x + Mi⁻¹ *ᵥ r := by
      rw [riccatiMat_castSucc, ← hP', ← hMi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, ← hv,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mi hdet, Matrix.one_mulVec]
    have hc := congrFun hy' c
    simp only [hy, hx, Pi.add_apply, Matrix.mulVec, dotProduct] at hc
    exact hc

/-- **The orthogonal martingale of an exact solution of the linear benchmark vanishes**: for
`β₁, β₂ ≥ 0`, every exact solution following the benchmark coefficients has `M ≡ 0` almost
everywhere, on every backward coordinate and at every node. -/
theorem M_ae_eq_zero_of_benchCoeffs (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (c : Fin m)
    (k : Fin (N + 1)) : (Θ.bwd c).M k =ᵐ[μ] 0 := by
  have hΔ : ∀ i : Fin N,
      (fun ω => (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω) =ᵐ[μ] 0 := fun i => by
    obtain ⟨p, hp⟩ := exists_Y_ae_eq_riccatiMat_of_benchCoeffs hβ₁ hβ₂ hs hf i.succ
    exact (hs.dM_ae_eq_zero_of_affine i _ p c (hp c)).1
  filter_upwards [(Θ.bwd c).M_zero, ae_all_iff.mpr hΔ] with ω h0 hω
  have e := cum_telescope (fun k => (Θ.bwd c).M k ω) k
  have hz : cum (fun j : Fin N => (Θ.bwd c).M j.succ ω - (Θ.bwd c).M j.castSucc ω) k = 0 := by
    unfold cum
    exact Finset.sum_eq_zero fun j _ => hω _
  rw [hz] at e
  simp only [Pi.zero_apply] at h0 ⊢
  linarith

end HVecTuple

end Benchmark

end APosteriori.CoupledFBSDEJ
