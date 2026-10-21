/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecLipschitz

/-!
# The `G`-monotonicity of the vector model from Assumption 2.5 at the nodes

Let two vector tuples with integrands in `ℝᵈ ⊕₂ L²(ν)` follow the coefficients `C` on the grid
`t_i = i T / N`, with node states `Θᵢ, Θ'ᵢ` and laws `μᵢ, μ'ᵢ`. The monotone combination of the
vector model at the node `i`, read on the mixed tuples,

`Bᵢ = ∑_c (E[(Gδbᵢ)_c δY_{c,i}] + E⟪(Gδsᵢ)_c, δZ_{c,i}⟫ − E[δf_{c,i} (GδXᵢ)_c])`,

is the expectation of the interior pairing of the interior inequality of Assumption 2.5 along the
node states,

`Bᵢ = E[⟨δb, GᵀδY⟩ + ⟨δσ, GᵀδZ⟩_F − ⟨δf, GδX⟩ + ∫_E ⟨δh(e), GᵀδU(e)⟩ ν(de)]`,

with `δψ = ψ(tᵢ, Θᵢ, μᵢ) − ψ(tᵢ, Θ'ᵢ, μ'ᵢ)`: in coordinates the pairing is the sum over the
backward coordinates `c` of `(Gδb)_c δY_c + ⟪(G(δσ, δh))_c, (δZ_{c·}, δU_c)⟫ − δf_c (GδX)_c`, and
the forward integrand `(δσ_{a·}, δh_a)` and the backward integrand `(δZ_{c·}, δU_c)` of the node
states are the integrand differences of the tuples. Likewise the expectation of the dissipation
of the interior inequality of Assumption 2.5 is
`−β₂ E|GδXᵢ|² − β₁ (E|GᵀδYᵢ|² + E|GᵀδZᵢ|²_F + E‖GᵀδUᵢ‖²_{L²(ν)})`, the right-hand side of the
`G`-monotonicity of the vector model; and at the terminal node
`∑_c E[(GδX_N)_c δg_c] = E⟨δg_T, GδX_N⟩` and `∑_c E(GδX_N)_c² = E|GδX_N|²`. Assumption 2.5 at the
nodes, applied to the node states, and its terminal half, applied to the terminal forward states,
therefore give the `G`-monotonicity of the vector model with the same `α, β₁, β₂`.

## Main statements

* `HVecTuple.Bmono_eq_integral_interiorPairing` — the monotone combination is the expectation of
  the interior pairing of the interior inequality of Assumption 2.5 along the node states.
* `HVecTuple.integral_dissipation_nodeState` — the expectation of the dissipation of the interior
  inequality of Assumption 2.5.
* `HVecTuple.eGX_last_eq_integral`, `HVecTuple.sum_inner_mixTuple_dX_dg_eq` — the terminal
  pairing.
* `HVecTuple.monotoneDiff_of_follows` — the `G`-monotonicity of the vector model for tuples
  following `C`, from Assumption 2.5 at the nodes and its terminal half.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        APosteriori
open scoped InnerProductSpace

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {Θ Θ' : HVecTuple D n m} {C : Coeffs ν n m d} {T : ℝ} (G : Matrix (Fin m) (Fin n) ℝ)

/-! ### The channel differences of the node states -/

section Channels

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- The backward integrand of the difference of two node states in coordinates is the
difference of the integrands of the backward coordinates. -/
theorem bwdIntegrandCoord_diagDiff (t : ℝ) (μ₁ μ₂ : P2 (TupleH ν n m d)) (i : Fin N) (ω : Ω)
    (k : Fin m) :
    bwdIntegrandCoord (diagDiff C t (Θ.nodeState i ω) (Θ'.nodeState i ω) μ₁ μ₂) k
      = (Θ.bwd k).Z i ω - (Θ'.bwd k).Z i ω := by
  change integrandCoordEquiv ν (Fin m) (Fin d) (Θ.zuAt i ω - Θ'.zuAt i ω) k = _
  rw [map_sub, PiLp.sub_apply, Θ.integrandCoordEquiv_zuAt, Θ'.integrandCoordEquiv_zuAt]

end Channels

section Follows

variable (h₁ : Θ.Follows C T) (h₂ : Θ'.Follows C T)
include h₁ h₂

theorem diagDiff_δb_apply (i : Fin N) (ω : Ω) (a : Fin n) :
    (diagDiff C (gridPt T N i) (Θ.nodeState i ω) (Θ'.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      (lawP2 μ (Θ'.nodeState i))).δb a = (Θ.fwd a).b i ω - (Θ'.fwd a).b i ω := by
  rw [h₁.b, h₂.b]
  rfl

theorem diagDiff_δf_apply (i : Fin N) (ω : Ω) (c : Fin m) :
    (diagDiff C (gridPt T N i) (Θ.nodeState i ω) (Θ'.nodeState i ω) (lawP2 μ (Θ.nodeState i))
      (lawP2 μ (Θ'.nodeState i))).δf c = (Θ.bwd c).f i ω - (Θ'.bwd c).f i ω := by
  rw [h₁.f, h₂.f]
  rfl

/-- The forward integrand of the coefficient differences in coordinates is the difference of the
forward integrands of the forward coordinates. -/
theorem fwdIntegrandCoord_diagDiff (i : Fin N) (ω : Ω) (a : Fin n) :
    fwdIntegrandCoord (diagDiff C (gridPt T N i) (Θ.nodeState i ω) (Θ'.nodeState i ω)
      (lawP2 μ (Θ.nodeState i)) (lawP2 μ (Θ'.nodeState i))) a
      = (Θ.fwd a).s i ω - (Θ'.fwd a).s i ω := by
  rw [h₁.s, h₂.s, evalS, evalS, integrandCoord_sub]
  rfl

end Follows

/-! ### The pairing identity -/

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The monotone combination of a mixed tuple is integrable. -/
theorem integrable_mixBmono (i : Fin N) (c : Fin m) :
    Integrable (fun ω => ((Θ.mixTuple G c).b i ω - (Θ'.mixTuple G c).b i ω)
        * ((Θ.mixTuple G c).Y i.castSucc ω - (Θ'.mixTuple G c).Y i.castSucc ω)
      + inner ℝ ((Θ.mixTuple G c).s i ω - (Θ'.mixTuple G c).s i ω)
        ((Θ.mixTuple G c).Z i ω - (Θ'.mixTuple G c).Z i ω)
      - ((Θ.mixTuple G c).f i ω - (Θ'.mixTuple G c).f i ω)
        * ((Θ.mixTuple G c).X i.castSucc ω - (Θ'.mixTuple G c).X i.castSucc ω)) μ :=
  ((((Θ.mixTuple G c).memLp_b i).sub ((Θ'.mixTuple G c).memLp_b i)).integrable_mul
      (((Θ.mixTuple G c).memLp_Y _).sub ((Θ'.mixTuple G c).memLp_Y _))).add
    (integrable_inner_of_memLp (((Θ.mixTuple G c).memLp_s i).sub ((Θ'.mixTuple G c).memLp_s i))
      (((Θ.mixTuple G c).memLp_Z i).sub ((Θ'.mixTuple G c).memLp_Z i)))
    |>.sub ((((Θ.mixTuple G c).memLp_f i).sub ((Θ'.mixTuple G c).memLp_f i)).integrable_mul
      (((Θ.mixTuple G c).memLp_X _).sub ((Θ'.mixTuple G c).memLp_X _)))

/-- **The monotone combination is the expectation of the interior pairing of the interior inequality
of Assumption 2.5**: for two vector tuples following `C` on the grid `t_i = i T / N`, at every node
`i`, `Bᵢ = E[⟨δb, GᵀδY⟩ + ⟨δσ, GᵀδZ⟩_F − ⟨δf, GδX⟩ + ∫_E ⟨δh(e), GᵀδU(e)⟩ ν(de)]`, the coefficient
differences taken at `t_i` along the node states `Θᵢ, Θ'ᵢ` and their laws. -/
theorem Bmono_eq_integral_interiorPairing (h₁ : Θ.Follows C T) (h₂ : Θ'.Follows C T)
    (i : Fin N) :
    Θ.Bmono Θ' G i
      = ∫ ω, interiorPairing (GX G) (GZ G) (GU G ν)
          (diagDiff C (gridPt T N i) (Θ.nodeState i ω) (Θ'.nodeState i ω)
            (lawP2 μ (Θ.nodeState i)) (lawP2 μ (Θ'.nodeState i))) ∂μ := by
  unfold Bmono
  simp only [HGridTuple.Bmono_eq]
  rw [← integral_finsetSum _ fun c _ => integrable_mixBmono G i c]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [interiorPairing_eq_sum_coord]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [diagDiff_δb_apply h₁ h₂, diagDiff_δf_apply h₁ h₂, fwdIntegrandCoord_diagDiff h₁ h₂,
    bwdIntegrandCoord_diagDiff]
  change (∑ a, G k a * (Θ.fwd a).b i ω - ∑ a, G k a * (Θ'.fwd a).b i ω)
        * ((Θ.bwd k).Y i.castSucc ω - (Θ'.bwd k).Y i.castSucc ω)
      + ⟪∑ a, G k a • (Θ.fwd a).s i ω - ∑ a, G k a • (Θ'.fwd a).s i ω,
        (Θ.bwd k).Z i ω - (Θ'.bwd k).Z i ω⟫_ℝ
      - ((Θ.bwd k).f i ω - (Θ'.bwd k).f i ω)
        * (∑ a, G k a * (Θ.fwd a).X i.castSucc ω - ∑ a, G k a * (Θ'.fwd a).X i.castSucc ω)
    = (∑ a, G k a * ((Θ.fwd a).b i ω - (Θ'.fwd a).b i ω))
        * ((Θ.bwd k).Y i.castSucc ω - (Θ'.bwd k).Y i.castSucc ω)
      + ⟪∑ a, G k a • ((Θ.fwd a).s i ω - (Θ'.fwd a).s i ω),
        (Θ.bwd k).Z i ω - (Θ'.bwd k).Z i ω⟫_ℝ
      - ((Θ.bwd k).f i ω - (Θ'.bwd k).f i ω)
        * ∑ a, G k a * ((Θ.fwd a).X i.castSucc ω - (Θ'.fwd a).X i.castSucc ω)
  simp only [mul_sub, smul_sub, Finset.sum_sub_distrib]

/-! ### The dissipation identity -/

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The expectation of the dissipation of the interior inequality of Assumption 2.5 along the node
states** is the right-hand side of the `G`-monotonicity of the vector model:
`E[−β₁ (|GᵀδY|² + |GᵀδZ|²_F + ‖GᵀδU‖²) − β₂ |GδX|²]
  = −β₂ E|GδXᵢ|² − β₁ (E|GᵀδYᵢ|² + ∑ₐ E‖(GᵀδZᵢ)ₐ‖²)`. -/
theorem integral_dissipation_nodeState (β₁ β₂ t : ℝ) (μ₁ μ₂ : P2 (TupleH ν n m d))
    (i : Fin N) :
    ∫ ω, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
        (diagDiff C t (Θ.nodeState i ω) (Θ'.nodeState i ω) μ₁ μ₂) ∂μ
      = -(β₂ * Θ.eGX Θ' G i.castSucc) - β₁ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i) := by
  set A : Fin m → Ω → ℝ := fun c ω =>
    (∑ a, G c a * ((Θ.fwd a).X i.castSucc ω - (Θ'.fwd a).X i.castSucc ω)) ^ 2
  set B : Fin n → Ω → ℝ := fun a ω =>
    (∑ c, G c a * ((Θ.bwd c).Y i.castSucc ω - (Θ'.bwd c).Y i.castSucc ω)) ^ 2
  set Z : Fin n → Ω → ℝ := fun a ω =>
    ‖∑ c, G c a • ((Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω)‖ ^ 2
  have hA : ∀ c, Integrable (A c) μ := fun c =>
    (memLp_finsetSum Finset.univ fun a _ =>
      (((Θ.fwd a).memLp_X _).sub ((Θ'.fwd a).memLp_X _)).const_mul (G c a)).integrable_sq
  have hB : ∀ a, Integrable (B a) μ := fun a =>
    (memLp_finsetSum Finset.univ fun c _ =>
      (((Θ.bwd c).memLp_Y _).sub ((Θ'.bwd c).memLp_Y _)).const_mul (G c a)).integrable_sq
  have hZ : ∀ a, Integrable (Z a) μ := fun a =>
    integrable_norm_sq_of_memLp (memLp_finsetSum Finset.univ fun c _ =>
      (((Θ.bwd c).memLp_Z i).sub ((Θ'.bwd c).memLp_Z i)).const_smul (G c a))
  have hAs : Integrable (fun ω => ∑ c, A c ω) μ := integrable_finsetSum _ fun c _ => hA c
  have hBs : Integrable (fun ω => ∑ a, B a ω) μ := integrable_finsetSum _ fun a _ => hB a
  have hZs : Integrable (fun ω => ∑ a, Z a ω) μ := integrable_finsetSum _ fun a _ => hZ a
  have hBZ : Integrable (fun ω => ∑ a, B a ω + ∑ a, Z a ω) μ := hBs.add hZs
  have hpt : ∀ ω, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
      (diagDiff C t (Θ.nodeState i ω) (Θ'.nodeState i ω) μ₁ μ₂)
      = -(β₂ * ∑ c, A c ω) - β₁ * (∑ a, B a ω + ∑ a, Z a ω) := fun ω => by
    rw [dissipation_eq_sum_coord]
    simp only [bwdIntegrandCoord_diagDiff]
    rfl
  have hX : Θ.eGX Θ' G i.castSucc = ∫ ω, ∑ c, A c ω ∂μ := by
    rw [integral_finsetSum _ fun c _ => hA c]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [HGridTuple.norm_dX_sq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (∑ a, G c a * (Θ.fwd a).X i.castSucc ω - ∑ a, G c a * (Θ'.fwd a).X i.castSucc ω) ^ 2
      = _
    simp only [A, mul_sub, Finset.sum_sub_distrib]
  have hY : Θ.eGtY Θ' G i.castSucc = ∫ ω, ∑ a, B a ω ∂μ := by
    rw [integral_finsetSum _ fun a _ => hB a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HGridTuple.norm_dY_sq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (∑ c, G c a * (Θ.bwd c).Y i.castSucc ω - ∑ c, G c a * (Θ'.bwd c).Y i.castSucc ω) ^ 2
      = _
    simp only [B, mul_sub, Finset.sum_sub_distrib]
  have hZU : Θ.eGtZU Θ' G i = ∫ ω, ∑ a, Z a ω ∂μ := by
    rw [integral_finsetSum _ fun a _ => hZ a]
    exact Finset.sum_congr rfl fun a _ => Θ.gtBwdTuple_eδZ Θ' G a i
  simp_rw [hpt]
  have hN : Integrable (fun ω => -(β₂ * ∑ c, A c ω)) μ := (hAs.const_mul β₂).neg
  have hM : Integrable (fun ω => β₁ * (∑ a, B a ω + ∑ a, Z a ω)) μ := hBZ.const_mul β₁
  rw [integral_sub hN hM, integral_neg, integral_const_mul,
    integral_const_mul, integral_add hBs hZs, hX, hY, hZU]

/-! ### The terminal pairing -/

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- `E|GδX_N|² = E|G (X_N − X'_N)|²`, the terminal `G`-energy of the vector model. -/
theorem eGX_last_eq_integral :
    Θ.eGX Θ' G (Fin.last N)
      = ∫ ω, ‖GX G (Θ.xAt (Fin.last N) ω - Θ'.xAt (Fin.last N) ω)‖ ^ 2 ∂μ := by
  have hA : ∀ c, Integrable (fun ω =>
      (∑ a, G c a * ((Θ.fwd a).X (Fin.last N) ω - (Θ'.fwd a).X (Fin.last N) ω)) ^ 2) μ :=
    fun c => (memLp_finsetSum Finset.univ fun a _ =>
      (((Θ.fwd a).memLp_X _).sub ((Θ'.fwd a).memLp_X _)).const_mul (G c a)).integrable_sq
  simp_rw [norm_GX_sq, PiLp.sub_apply, xAt_apply]
  rw [integral_finsetSum _ fun c _ => hA c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [HGridTuple.norm_dX_sq]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change (∑ a, G c a * (Θ.fwd a).X (Fin.last N) ω - ∑ a, G c a * (Θ'.fwd a).X (Fin.last N) ω) ^ 2
    = _
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- For two vector tuples following `C`, `∑_c E[(GδX_N)_c δg_c] = E⟨δg_T, GδX_N⟩`, with
`δg_T = g(X_N, Law X_N) − g(X'_N, Law X'_N)`. -/
theorem sum_inner_mixTuple_dX_dg_eq (h₁ : Θ.Follows C T) (h₂ : Θ'.Follows C T) :
    ∑ c, inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) (Fin.last N))
        ((Θ.mixTuple G c).dg (Θ'.mixTuple G c))
      = ∫ ω, inner ℝ (C.g (Θ.xAt (Fin.last N) ω) (lawP2 μ (Θ.xAt (Fin.last N)))
          - C.g (Θ'.xAt (Fin.last N) ω) (lawP2 μ (Θ'.xAt (Fin.last N))))
          (GX G (Θ.xAt (Fin.last N) ω - Θ'.xAt (Fin.last N) ω)) ∂μ := by
  have hP : ∀ c, Integrable (fun ω =>
      ((Θ.mixTuple G c).X (Fin.last N) ω - (Θ'.mixTuple G c).X (Fin.last N) ω)
        * ((Θ.mixTuple G c).g ω - (Θ'.mixTuple G c).g ω)) μ := fun c =>
    (((Θ.mixTuple G c).memLp_X _).sub ((Θ'.mixTuple G c).memLp_X _)).integrable_mul
      ((Θ.mixTuple G c).memLp_g.sub (Θ'.mixTuple G c).memLp_g)
  simp only [HGridTuple.inner_dX_dg]
  rw [← integral_finsetSum _ fun c _ => hP c]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (∑ a, G c a * (Θ.fwd a).X (Fin.last N) ω - ∑ a, G c a * (Θ'.fwd a).X (Fin.last N) ω)
      * ((Θ.bwd c).g ω - (Θ'.bwd c).g ω) = _
  rw [h₁.g, h₂.g, RCLike.inner_apply, conj_trivial, GX_apply]
  simp only [PiLp.sub_apply, xAt_apply, mul_sub, Finset.sum_sub_distrib, evalG]

/-! ### The `G`-monotonicity of the vector model -/

variable {ℱ : Filtration ℝ mΩ} {α β₁ β₂ : ℝ}

/-- **Assumption 2.5 at the nodes gives the `G`-monotonicity of the vector model**: for two
vector tuples following `C` on the grid `t_i = i T / N`, `T ≥ 0`, with the node σ-algebras of
the drivers inside `ℱ`, the interior inequality of Assumption 2.5 with `G, β₁, β₂` at every node
`t_i`, `i < N`, and the terminal inequality of Assumption 2.5 with `α` give the terminal and
interior `G`-monotonicity of the vector model with the same `G, α, β₁, β₂`. -/
theorem monotoneDiff_of_follows (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (hM : ∀ i < N, DiagonalMonotoneAt ℱ μ (gridPt T N i) G β₁ β₂ C)
    (hMT : TerminalMonotone ℱ μ T G α C.g) (h₁ : Θ.Follows C T) (h₂ : Θ'.Follows C T) :
    Θ.MonotoneDiff Θ' G α β₁ β₂ where
  terminal := by
    rw [eGX_last_eq_integral, sum_inner_mixTuple_dX_dg_eq G h₁ h₂]
    exact hMT _ _ ((Θ.stronglyMeasurable_xAt _).mono (hD.le_terminal hT))
      ((Θ'.stronglyMeasurable_xAt _).mono (hD.le_terminal hT)) (Θ.memLp_xAt _) (Θ'.memLp_xAt _)
  interior i := by
    rw [Bmono_eq_integral_interiorPairing G h₁ h₂ i,
      ← integral_dissipation_nodeState G β₁ β₂ (gridPt T N i) (lawP2 μ (Θ.nodeState i))
        (lawP2 μ (Θ'.nodeState i)) i]
    exact hM i i.isLt _ _ ((Θ.stronglyMeasurable_nodeState i).mono (hD.le_node i))
      ((Θ'.stronglyMeasurable_nodeState i).mono (hD.le_node i)) (Θ.memLp_nodeState i)
      (Θ'.memLp_nodeState i)

end HVecTuple

end APosteriori.CoupledFBSDEJ
