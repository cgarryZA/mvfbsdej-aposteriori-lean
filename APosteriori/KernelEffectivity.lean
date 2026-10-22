/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.IntegrandEffectivity

/-!
# Kernel perturbations of the linear benchmark

§9.1.2 of the a-posteriori paper. For the linear benchmark of §8.1.1 with a rectangular coupling
`G ∈ ℝ^{m×n}`,

`b = ā G⁺G m_X(μ) − β₁ Gᵀ y`, `σ = σ₀ − β₁ G_Zᵀ z`, `h = h₀ − β₁ G_Uᵀ u`,
`f = β₂ G x + c̄ G m_X(μ)`, `g = G x + Ḡ G 𝔟(ρ)`,

the state enters only through `G x` and the law of the state, and the value only through `Gᵀ y`:
`G⁺G` is the orthogonal projection onto `(ker G)ᗮ`, so `G⁺G x = G⁺G x'` as soon as `G x = G x'`.
Let `Θπ` be an exact discrete solution and let a candidate `Θ` have its integrands and its
martingale, its states being `X̂ᵢ = Xᵢ + vᵢ` and `Ŷᵢ = Yᵢ + wᵢ` with `G vᵢ = 0` and `Gᵀ wᵢ = 0`
almost surely at every node. Then `G 𝔼 vᵢ = 𝔼 G vᵢ = 0`, so along `Θ`, with its own laws, every
coefficient takes the value it has along `Θπ`, and the residuals of `Θ` are the differences of
the states:

`rˣ₀ = v₀`, `rʸ_T = w_N`, `Cˣᵢ = v_{i+1} − v₀`, `Cʸᵢ = w_{i+1} − w₀`.

Hence

`Eπ = E|v₀|² + E|w_N|² + maxᵢ E|v_{i+1} − v₀|² + maxᵢ E|w_{i+1} − w₀|²`,
`Dπ = maxₖ E|vₖ|² + maxₖ E|wₖ|²`.

At `w = 0` this is the printed identity for a state perturbation in `ker G` (the case `m < n`),
and at `v = 0` the analogous one for a value perturbation in `ker Gᵀ` (the case `m > n`).

## Main statements

* `kerPerpProj_eq_of_GX_eq` — `G⁺G x = G⁺G x'` when `G x = G x'`.
* `bench_b_congr_ker`, `bench_f_congr_ker`, `bench_σ_congr`, `bench_h_congr`,
  `bench_g_congr_ker` — the benchmark coefficients read the state through `G` and the value
  through `Gᵀ`.
* `HVecTuple.Dpi_Epi_bench_ker` — the two identities for a vector tuple following the benchmark.
* `HVecCand.shiftXVec`, `HVecCand.shiftYVec` — a deterministic shift of the forward or backward
  states.
* `HVecCand.eval_bench_ker` — a kernel perturbation leaves `b`, `f` and `g` unchanged.
* `HVecCand.Dpi_Epi_bench_ker` — the two identities for a bare candidate, with the estimator of
  Definition 3.9 and the true error of Definition 3.10.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            APosteriori
open scoped Matrix

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The benchmark coefficients read the state through `G` -/

section Bench

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- **`G⁺G` does not see `ker G`**: `G⁺G x = G⁺G x'` when `G x = G x'`. -/
theorem kerPerpProj_eq_of_GX_eq {x x' : EuclideanSpace ℝ (Fin n)} (h : GX G x = GX G x') :
    kerPerpProj G x = kerPerpProj G x' := by
  rw [← sub_eq_zero, ← map_sub]
  unfold kerPerpProj
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal,
    LinearMap.mem_ker]
  change GX G (x - x') = 0
  rw [map_sub, h, sub_self]

/-- The drift of the benchmark reads the value through `Gᵀ` and the law through `G m_X`. -/
theorem bench_b_congr_ker (t : ℝ) {θ θ' : TupleH ν n m d} {μ μ' : P2 (TupleH ν n m d)}
    (hy : ContinuousLinearMap.adjoint (GX G) θ.2.1 = ContinuousLinearMap.adjoint (GX G) θ'.2.1)
    (hμ : GX G (tupleMean μ).1 = GX G (tupleMean μ').1) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ μ
      = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t θ' μ' := by
  simp only [benchCoeffs, hy, kerPerpProj_eq_of_GX_eq hμ]

/-- The driver of the benchmark reads the state through `G` and the law through `G m_X`. -/
theorem bench_f_congr_ker (t : ℝ) {θ θ' : TupleH ν n m d} {μ μ' : P2 (TupleH ν n m d)}
    (hx : GX G θ.1 = GX G θ'.1) (hμ : GX G (tupleMean μ).1 = GX G (tupleMean μ').1) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ μ
      = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t θ' μ' := by
  simp only [benchCoeffs, hx, hμ]

/-- The diffusion of the benchmark reads the tuple through `z` alone. -/
theorem bench_σ_congr (t : ℝ) {θ θ' : TupleH ν n m d} (μ μ' : P2 (TupleH ν n m d))
    (hz : θ.2.2.1 = θ'.2.2.1) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ μ
      = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t θ' μ' := by
  simp only [benchCoeffs, hz]

/-- The jump coefficient of the benchmark reads the tuple through `u` alone. -/
theorem bench_h_congr (t : ℝ) {θ θ' : TupleH ν n m d} (μ μ' : P2 (TupleH ν n m d))
    (hu : θ.2.2.2 = θ'.2.2.2) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ μ
      = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t θ' μ' := by
  simp only [benchCoeffs, hu]

/-- The terminal value of the benchmark reads the state through `G` and the law through `G 𝔟`. -/
theorem bench_g_congr_ker {x x' : EuclideanSpace ℝ (Fin n)}
    {ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))} (hx : GX G x = GX G x')
    (hρ : GX G (barycentre ρ) = GX G (barycentre ρ')) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g x ρ
      = (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g x' ρ' := by
  simp only [benchCoeffs, hx, hρ]

end Bench

/-! ### Along two vector tuples -/

section Tuple

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Θ Θ' : HVecTuple D n m} {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- Tuples whose states agree after `G` almost surely have the state means of their laws agree
after `G`. -/
theorem GX_fst_tupleMean_nodeState (hX : ∀ k, ∀ᵐ ω ∂μ, GX G (Θ.xAt k ω) = GX G (Θ'.xAt k ω))
    (i : Fin N) :
    GX G (tupleMean (lawP2 μ (Θ.nodeState i))).1
      = GX G (tupleMean (lawP2 μ (Θ'.nodeState i))).1 := by
  have hi := (Θ.memLp_nodeState i).integrable one_le_two
  have hi' := (Θ'.memLp_nodeState i).integrable one_le_two
  rw [tupleMean_lawP2 (Θ.memLp_nodeState i), tupleMean_lawP2 (Θ'.memLp_nodeState i),
    fst_integral hi, fst_integral hi', ← (GX G).integral_comp_comm hi.fst,
    ← (GX G).integral_comp_comm hi'.fst]
  exact integral_congr_ae (hX i.castSucc)

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- Tuples whose terminal states agree after `G` almost surely have the barycentres of their
terminal laws agree after `G`. -/
theorem GX_barycentre_xAt (hX : ∀ k, ∀ᵐ ω ∂μ, GX G (Θ.xAt k ω) = GX G (Θ'.xAt k ω)) :
    GX G (barycentre (lawP2 μ (Θ.xAt (Fin.last N))))
      = GX G (barycentre (lawP2 μ (Θ'.xAt (Fin.last N)))) := by
  rw [barycentre_lawP2 (Θ.memLp_xAt _), barycentre_lawP2 (Θ'.memLp_xAt _),
    ← (GX G).integral_comp_comm ((Θ.memLp_xAt _).integrable one_le_two),
    ← (GX G).integral_comp_comm ((Θ'.memLp_xAt _).integrable one_le_two)]
  exact integral_congr_ae (hX _)

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem zuAt_ae_eq (hZ : ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θ'.bwd c).Z i) (i : Fin N) :
    Θ.zuAt i =ᵐ[μ] Θ'.zuAt i := by
  filter_upwards [ae_all_iff.mpr fun c => hZ c i] with ω hω
  unfold zuAt
  rw [show (fun c => (Θ.bwd c).Z i ω) = fun c => (Θ'.bwd c).Z i ω from funext hω]

theorem evalB_bench_ker_ae (hX : ∀ k, ∀ᵐ ω ∂μ, GX G (Θ.xAt k ω) = GX G (Θ'.xAt k ω))
    (hY : ∀ k, ∀ᵐ ω ∂μ, ContinuousLinearMap.adjoint (GX G) (Θ.yAt k ω)
      = ContinuousLinearMap.adjoint (GX G) (Θ'.yAt k ω)) (i : Fin N) (a : Fin n) :
    Θ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
      =ᵐ[μ] Θ'.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a := by
  filter_upwards [hY i.castSucc] with ω hω
  unfold evalB
  rw [bench_b_congr_ker _ (θ := Θ.nodeState i ω) (θ' := Θ'.nodeState i ω)
    (μ := lawP2 μ (Θ.nodeState i)) (μ' := lawP2 μ (Θ'.nodeState i)) hω
    (GX_fst_tupleMean_nodeState hX i)]

theorem evalF_bench_ker_ae (hX : ∀ k, ∀ᵐ ω ∂μ, GX G (Θ.xAt k ω) = GX G (Θ'.xAt k ω))
    (i : Fin N) (c : Fin m) :
    Θ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
      =ᵐ[μ] Θ'.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c := by
  filter_upwards [hX i.castSucc] with ω hω
  unfold evalF
  rw [bench_f_congr_ker _ (θ := Θ.nodeState i ω) (θ' := Θ'.nodeState i ω)
    (μ := lawP2 μ (Θ.nodeState i)) (μ' := lawP2 μ (Θ'.nodeState i)) hω
    (GX_fst_tupleMean_nodeState hX i)]

theorem evalS_bench_ae (hZ : ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θ'.bwd c).Z i) (i : Fin N) (a : Fin n) :
    Θ.evalS (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
      =ᵐ[μ] Θ'.evalS (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a := by
  filter_upwards [zuAt_ae_eq hZ i] with ω hω
  unfold evalS
  have hz : (Θ.nodeState i ω).2.2.1 = (Θ'.nodeState i ω).2.2.1 :=
    congrArg Prod.fst (congrArg ofLp hω)
  have hu : (Θ.nodeState i ω).2.2.2 = (Θ'.nodeState i ω).2.2.2 :=
    congrArg Prod.snd (congrArg ofLp hω)
  rw [bench_σ_congr _ (lawP2 μ (Θ.nodeState i)) (lawP2 μ (Θ'.nodeState i)) hz,
    bench_h_congr _ (lawP2 μ (Θ.nodeState i)) (lawP2 μ (Θ'.nodeState i)) hu]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem evalG_bench_ker_ae (hX : ∀ k, ∀ᵐ ω ∂μ, GX G (Θ.xAt k ω) = GX G (Θ'.xAt k ω))
    (c : Fin m) :
    Θ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
      =ᵐ[μ] Θ'.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c := by
  filter_upwards [hX (Fin.last N)] with ω hω
  unfold evalG
  rw [bench_g_congr_ker (x := Θ.xAt (Fin.last N) ω) (x' := Θ'.xAt (Fin.last N) ω)
    (ρ := lawP2 μ (Θ.xAt (Fin.last N))) (ρ' := lawP2 μ (Θ'.xAt (Fin.last N))) hω
    (GX_barycentre_xAt hX)]

/-! ### The residual paths of a kernel perturbation -/

section Residuals

variable {Θ Θπ : HVecTuple D n m}
  (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
  (hfπ : Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
  (hX : ∀ k, ∀ᵐ ω ∂μ, GX G (Θ.xAt k ω) = GX G (Θπ.xAt k ω))
  (hY : ∀ k, ∀ᵐ ω ∂μ, ContinuousLinearMap.adjoint (GX G) (Θ.yAt k ω)
    = ContinuousLinearMap.adjoint (GX G) (Θπ.yAt k ω))
  (hZ : ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θπ.bwd c).Z i)
include hf hfπ

include hX hY in
theorem db_fwdTuple_eq_zero_ker (a : Fin n) (j : Fin N) :
    (Θ.fwdTuple a).db (Θπ.fwdTuple a) j = 0 := by
  change (Θ.fwdTuple a).bv j - (Θπ.fwdTuple a).bv j = 0
  rw [sub_eq_zero]
  refine MemLp.toLp_congr _ _ ?_
  change (Θ.fwd a).b j =ᵐ[μ] (Θπ.fwd a).b j
  rw [hf.b j a, hfπ.b j a]
  exact evalB_bench_ker_ae hX hY j a

include hX in
theorem df_bwdTuple_eq_zero_ker (c : Fin m) (j : Fin N) :
    (Θ.bwdTuple c).df (Θπ.bwdTuple c) j = 0 := by
  change (Θ.bwdTuple c).fv j - (Θπ.bwdTuple c).fv j = 0
  rw [sub_eq_zero]
  refine MemLp.toLp_congr _ _ ?_
  change (Θ.bwd c).f j =ᵐ[μ] (Θπ.bwd c).f j
  rw [hf.f j c, hfπ.f j c]
  exact evalF_bench_ker_ae hX j c

include hZ in
theorem dsIncr_fwdTuple_eq_zero_ker (a : Fin n) (j : Fin N) :
    (Θ.fwdTuple a).dsIncr (Θπ.fwdTuple a) j = 0 := by
  change (D.step j).I ((Θ.fwdTuple a).sv j) - (D.step j).I ((Θπ.fwdTuple a).sv j) = 0
  rw [sub_eq_zero]
  refine congrArg _ (toLpMeas_congr _ _ _ _ _ ?_)
  change (Θ.fwd a).s j =ᵐ[μ] (Θπ.fwd a).s j
  rw [hf.s j a, hfπ.s j a]
  exact evalS_bench_ae hZ j a

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] hf hfπ in
include hZ in
theorem dzIncr_bwdTuple_eq_zero (c : Fin m) (j : Fin N) :
    (Θ.bwdTuple c).dzIncr (Θπ.bwdTuple c) j = 0 := by
  change (D.step j).I ((Θ.bwdTuple c).Zv j) - (D.step j).I ((Θπ.bwdTuple c).Zv j) = 0
  rw [sub_eq_zero]
  exact congrArg _ (toLpMeas_congr _ _ _ _ _ (hZ c j))

include hX hY hZ in
/-- **The cumulative forward residual of a kernel perturbation** is the difference of the state
perturbations: `Cˣᵢ = δX_{i+1} − δX₀`. -/
theorem CX_fwdTuple_eq_ker (hπ : Θπ.IsScheme) (a : Fin n) (i : Fin N) :
    (Θ.fwdTuple a).CX i
      = (Θ.fwdTuple a).dX (Θπ.fwdTuple a) i.succ - (Θ.fwdTuple a).dX (Θπ.fwdTuple a) 0 := by
  have e : (fun j => D.τ • (Θ.fwdTuple a).db (Θπ.fwdTuple a) j
      + (Θ.fwdTuple a).dsIncr (Θπ.fwdTuple a) j) = fun _ => 0 :=
    funext fun j => by
      rw [db_fwdTuple_eq_zero_ker hf hfπ hX hY, dsIncr_fwdTuple_eq_zero_ker hf hfπ hZ, smul_zero,
        add_zero]
  rw [HGridTuple.CX_eq _ _ (hπ.fwdTuple a) i, e]
  simp [cum]

include hX hZ in
/-- **The cumulative backward residual of a kernel perturbation** is the difference of the value
perturbations: `Cʸᵢ = δY_{i+1} − δY₀`, the martingale being that of the exact solution. -/
theorem CY_bwdTuple_eq_ker (hπ : Θπ.IsScheme)
    (hM : ∀ c k, (Θ.bwd c).M k =ᵐ[μ] (Θπ.bwd c).M k) (c : Fin m) (i : Fin N) :
    (Θ.bwdTuple c).CY i
      = (Θ.bwdTuple c).dY (Θπ.bwdTuple c) i.succ - (Θ.bwdTuple c).dY (Θπ.bwdTuple c) 0 := by
  have e : (fun j => D.τ • (Θ.bwdTuple c).df (Θπ.bwdTuple c) j
      - (Θ.bwdTuple c).dzIncr (Θπ.bwdTuple c) j) = fun _ => 0 :=
    funext fun j => by
      rw [df_bwdTuple_eq_zero_ker hf hfπ hX, dzIncr_bwdTuple_eq_zero hZ, smul_zero, sub_zero]
  have hdM : (Θ.bwdTuple c).dM (Θπ.bwdTuple c) i.succ = 0 := by
    change (Θ.bwdTuple c).Mv i.succ - (Θπ.bwdTuple c).Mv i.succ = 0
    rw [sub_eq_zero]
    exact MemLp.toLp_congr _ _ (hM c i.succ)
  rw [HGridTuple.CY_eq _ _ (hπ.bwdTuple c) i, e, hdM]
  simp [cum]

include hX in
/-- **The terminal residual of a kernel perturbation** is the terminal value perturbation:
`rʸ_T = δY_N`. -/
theorem rYT_bwdTuple_eq_ker (hπ : Θπ.IsScheme) (c : Fin m) :
    (Θ.bwdTuple c).rYT = (Θ.bwdTuple c).dY (Θπ.bwdTuple c) (Fin.last N) := by
  have hg : (Θ.bwdTuple c).gv = (Θπ.bwdTuple c).gv := by
    refine MemLp.toLp_congr _ _ ?_
    change (Θ.bwd c).g =ᵐ[μ] (Θπ.bwd c).g
    rw [hf.g c, hfπ.g c]
    exact evalG_bench_ker_ae hX c
  have h0 : (Θπ.bwdTuple c).Yv (Fin.last N) = (Θπ.bwdTuple c).gv :=
    MemLp.toLp_congr _ _ (hπ.bwd c).terminal
  change (Θ.bwdTuple c).Yv (Fin.last N) - (Θ.bwdTuple c).gv
    = (Θ.bwdTuple c).Yv (Fin.last N) - (Θπ.bwdTuple c).Yv (Fin.last N)
  rw [hg, h0]

end Residuals

/-! ### The two identities -/

section Identities

variable {Θ Θπ : HVecTuple D n m}

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The energy of a difference of two state errors:
`‖δXᵢ − δXⱼ‖² = E|(X̂ᵢ − Xᵢ) − (X̂ⱼ − Xⱼ)|²`. -/
theorem norm_dX_sub_dX_sq (Θ Θπ : HGridTuple D) (i j : Fin (N + 1)) :
    ‖Θ.dX Θπ i - Θ.dX Θπ j‖ ^ 2
      = ∫ ω, ((Θ.X i ω - Θπ.X i ω) - (Θ.X j ω - Θπ.X j ω)) ^ 2 ∂μ := by
  refine norm_sq_eq_integral_of_coeFn ?_
  filter_upwards [Lp.coeFn_sub (Θ.dX Θπ i) (Θ.dX Θπ j), Lp.coeFn_sub (Θ.Xv i) (Θπ.Xv i),
    Lp.coeFn_sub (Θ.Xv j) (Θπ.Xv j), (Θ.memLp_X i).coeFn_toLp, (Θπ.memLp_X i).coeFn_toLp,
    (Θ.memLp_X j).coeFn_toLp, (Θπ.memLp_X j).coeFn_toLp] with ω h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.sub_apply]
  change (Θ.Xv i - Θπ.Xv i) ω - (Θ.Xv j - Θπ.Xv j) ω = _
  rw [h2, h3, Pi.sub_apply, Pi.sub_apply]
  change ((Θ.memLp_X i).toLp _) ω - ((Θπ.memLp_X i).toLp _) ω
    - (((Θ.memLp_X j).toLp _) ω - ((Θπ.memLp_X j).toLp _) ω) = _
  rw [h4, h5, h6, h7]

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The energy of a difference of two value errors:
`‖δYᵢ − δYⱼ‖² = E|(Ŷᵢ − Yᵢ) − (Ŷⱼ − Yⱼ)|²`. -/
theorem norm_dY_sub_dY_sq (Θ Θπ : HGridTuple D) (i j : Fin (N + 1)) :
    ‖Θ.dY Θπ i - Θ.dY Θπ j‖ ^ 2
      = ∫ ω, ((Θ.Y i ω - Θπ.Y i ω) - (Θ.Y j ω - Θπ.Y j ω)) ^ 2 ∂μ := by
  refine norm_sq_eq_integral_of_coeFn ?_
  filter_upwards [Lp.coeFn_sub (Θ.dY Θπ i) (Θ.dY Θπ j), Lp.coeFn_sub (Θ.Yv i) (Θπ.Yv i),
    Lp.coeFn_sub (Θ.Yv j) (Θπ.Yv j), (Θ.memLp_Y i).coeFn_toLp, (Θπ.memLp_Y i).coeFn_toLp,
    (Θ.memLp_Y j).coeFn_toLp, (Θπ.memLp_Y j).coeFn_toLp] with ω h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.sub_apply]
  change (Θ.Yv i - Θπ.Yv i) ω - (Θ.Yv j - Θπ.Yv j) ω = _
  rw [h2, h3, Pi.sub_apply, Pi.sub_apply]
  change ((Θ.memLp_Y i).toLp _) ω - ((Θπ.memLp_Y i).toLp _) ω
    - (((Θ.memLp_Y j).toLp _) ω - ((Θπ.memLp_Y j).toLp _) ω) = _
  rw [h4, h5, h6, h7]

/-- **The kernel perturbation identities for a vector tuple.** Let `Θπ` solve the scheme of the
linear benchmark with coupling `G`, and let `Θ`, following the benchmark along its own states and
laws, have the integrands and the martingale of `Θπ` almost surely, and states with
`G (X̂ₖ − Xₖ) = 0` and `Gᵀ (Ŷₖ − Yₖ) = 0` almost surely at every node. Then
`Dπ = maxₖ E|δXₖ|² + maxₖ E|δYₖ|²` and
`Eπ = E|δX₀|² + E|δY_N|² + maxᵢ E|δX_{i+1} − δX₀|² + maxᵢ E|δY_{i+1} − δY₀|²`. -/
theorem Dpi_Epi_bench_ker [NeZero N] (hπ : Θπ.IsScheme)
    (hfπ : Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (hX : ∀ k, ∀ᵐ ω ∂μ, GX G (Θ.xAt k ω) = GX G (Θπ.xAt k ω))
    (hY : ∀ k, ∀ᵐ ω ∂μ, ContinuousLinearMap.adjoint (GX G) (Θ.yAt k ω)
      = ContinuousLinearMap.adjoint (GX G) (Θπ.yAt k ω))
    (hZ : ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θπ.bwd c).Z i)
    (hM : ∀ c k, (Θ.bwd c).M k =ᵐ[μ] (Θπ.bwd c).M k) :
    (Θ.apostOf Θπ).Dpi
        = Finset.univ.sup' Finset.univ_nonempty
            (fun k => ∑ a, ∫ ω, ((Θ.fwd a).X k ω - (Θπ.fwd a).X k ω) ^ 2 ∂μ)
          + Finset.univ.sup' Finset.univ_nonempty
            (fun k => ∑ c, ∫ ω, ((Θ.bwd c).Y k ω - (Θπ.bwd c).Y k ω) ^ 2 ∂μ)
      ∧ (Θ.apostOf Θπ).Epi
        = ∑ a, ∫ ω, ((Θ.fwd a).X 0 ω - (Θπ.fwd a).X 0 ω) ^ 2 ∂μ
          + ∑ c, ∫ ω, ((Θ.bwd c).Y (Fin.last N) ω - (Θπ.bwd c).Y (Fin.last N) ω) ^ 2 ∂μ
          + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∑ a, ∫ ω,
              (((Θ.fwd a).X i.succ ω - (Θπ.fwd a).X i.succ ω)
                - ((Θ.fwd a).X 0 ω - (Θπ.fwd a).X 0 ω)) ^ 2 ∂μ)
          + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∑ c, ∫ ω,
              (((Θ.bwd c).Y i.succ ω - (Θπ.bwd c).Y i.succ ω)
                - ((Θ.bwd c).Y 0 ω - (Θπ.bwd c).Y 0 ω)) ^ 2 ∂μ) := by
  refine ⟨?_, ?_⟩
  · rw [Dpi_apostOf]
    unfold HVecCand.Dpi
    have hZ' : ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.cand.Z c i ω - Θπ.cand.Z c i ω‖ ^ 2 ∂μ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ => ?_)
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
      filter_upwards [hZ c i] with ω hω
      change ‖(Θ.bwd c).Z i ω - (Θπ.bwd c).Z i ω‖ ^ 2 = 0
      rw [hω, sub_self, norm_zero]
      ring
    have hM' : ∑ c, ∫ ω, (Θ.cand.M c (Fin.last N) ω - Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂μ
        = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
      filter_upwards [hM c (Fin.last N)] with ω hω
      change ((Θ.bwd c).M (Fin.last N) ω - (Θπ.bwd c).M (Fin.last N) ω) ^ 2 = 0
      rw [hω, sub_self]
      ring
    rw [hZ', hM', add_zero, add_zero]
    rfl
  · change ∑ a, ‖(Θ.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 + ∑ c, ‖(Θ.bwdTuple c).rYT‖ ^ 2
        + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2)
        + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2) = _
    simp only [CX_fwdTuple_eq_ker hf hfπ hX hY hZ hπ, CY_bwdTuple_eq_ker hf hfπ hX hZ hπ hM,
      rYT_bwdTuple_eq_ker hf hfπ hX hπ, norm_dX_sub_dX_sq, norm_dY_sub_dY_sq,
      HGridTuple.norm_rX0_sq_eq, HGridTuple.norm_dY_sq]
    rfl

end Identities

end HVecTuple

end Tuple

namespace HVecCand
open MVFBSDEJ APosteriori

/-! ### Deterministic shifts of the states -/

section Shift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {N n m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : HGridDrivers μ N H}

/-- The candidate `Θ` with every forward state shifted by the deterministic `v`, the backward
states, the integrands and the martingales unchanged. -/
noncomputable def shiftXVec (Θ : HVecCand D n m) (v : Fin n → ℝ) : HVecCand D n m where
  X a k ω := Θ.X a k ω + v a
  Y := Θ.Y
  Z := Θ.Z
  M := Θ.M
  memLp_X a k := (Θ.memLp_X a k).add (memLp_const _)
  adapted_X a k := (Θ.adapted_X a k).add stronglyMeasurable_const
  memLp_Y := Θ.memLp_Y
  adapted_Y := Θ.adapted_Y
  memLp_Z := Θ.memLp_Z
  adapted_Z := Θ.adapted_Z
  memLp_M := Θ.memLp_M
  adapted_M := Θ.adapted_M
  M_zero := Θ.M_zero
  M_mart := Θ.M_mart
  M_orth := Θ.M_orth

/-- The candidate `Θ` with every backward state shifted by the deterministic `w`, the forward
states, the integrands and the martingales unchanged. -/
noncomputable def shiftYVec (Θ : HVecCand D n m) (w : Fin m → ℝ) : HVecCand D n m where
  X := Θ.X
  Y c k ω := Θ.Y c k ω + w c
  Z := Θ.Z
  M := Θ.M
  memLp_X := Θ.memLp_X
  adapted_X := Θ.adapted_X
  memLp_Y c k := (Θ.memLp_Y c k).add (memLp_const _)
  adapted_Y c k := (Θ.adapted_Y c k).add stronglyMeasurable_const
  memLp_Z := Θ.memLp_Z
  adapted_Z := Θ.adapted_Z
  memLp_M := Θ.memLp_M
  adapted_M := Θ.adapted_M
  M_zero := Θ.M_zero
  M_mart := Θ.M_mart
  M_orth := Θ.M_orth

end Shift

/-! ### The identities for a bare candidate -/

section Bare

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ T : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ℱ : Filtration ℝ mΩ}

/-- **A kernel perturbation leaves the drift, the driver and the terminal value unchanged**:
for a bare candidate `Θ` and a vector tuple `Θπ` with `G (X̂ₖ − Xₖ) = 0` and `Gᵀ (Ŷₖ − Yₖ) = 0`
almost surely at every node, the drift, the driver and the terminal value of the linear benchmark,
read along `Θ` with its own laws, agree almost surely with those read along `Θπ`. -/
theorem eval_bench_ker (Θπ : HVecTuple D n m) (Θ : HVecCand D n m)
    (hX : ∀ k, ∀ᵐ ω ∂μ, G *ᵥ (fun a => Θ.X a k ω) = G *ᵥ fun a => (Θπ.fwd a).X k ω)
    (hY : ∀ k, ∀ᵐ ω ∂μ, Gᵀ *ᵥ (fun c => Θ.Y c k ω) = Gᵀ *ᵥ fun c => (Θπ.bwd c).Y k ω) :
    (∀ i a, Θ.toTuple.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a
        =ᵐ[μ] Θπ.evalB (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i a)
      ∧ (∀ i c, Θ.toTuple.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c
        =ᵐ[μ] Θπ.evalF (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T i c)
      ∧ ∀ c, Θ.toTuple.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c
        =ᵐ[μ] Θπ.evalG (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) c := by
  have hX' : ∀ k, ∀ᵐ ω ∂μ, GX G (Θ.toTuple.xAt k ω) = GX G (Θπ.xAt k ω) :=
    fun k => (hX k).mono fun ω h => congrArg (toLp 2) h
  have hY' : ∀ k, ∀ᵐ ω ∂μ, ContinuousLinearMap.adjoint (GX G) (Θ.toTuple.yAt k ω)
      = ContinuousLinearMap.adjoint (GX G) (Θπ.yAt k ω) :=
    fun k => (hY k).mono fun ω h => by
      simp only [HVecTuple.yAt, adjoint_GX_toLp]
      exact congrArg (toLp 2) h
  exact ⟨fun i a => HVecTuple.evalB_bench_ker_ae hX' hY' i a,
    fun i c => HVecTuple.evalF_bench_ker_ae hX' i c, fun c => HVecTuple.evalG_bench_ker_ae hX' c⟩

/-- **The kernel perturbation identities.** On drivers whose node σ-algebras lie in the filtration
`ℱ` at the nodes of the grid `t_i = i T / N`, `T ≥ 0`, let `Θπ` solve the scheme of the linear
benchmark of §8.1.1 with coupling `G ∈ ℝ^{m×n}`, follow its coefficients and start from `ξ₀`, and
let the bare candidate `Θ` have the integrands and the martingale of `Θπ` almost surely and states
with `G (X̂ₖ − Xₖ) = 0` and `Gᵀ (Ŷₖ − Yₖ) = 0` almost surely at every node. Then the estimator of
Definition 3.9, with the coefficients read along the candidate and its own laws, and the true
error of Definition 3.10 are, with `vₖ = X̂ₖ − Xₖ` and `wₖ = Ŷₖ − Yₖ`,

`Eπ = E|v₀|² + E|w_N|² + maxᵢ E|v_{i+1} − v₀|² + maxᵢ E|w_{i+1} − w₀|²`,
`Dπ = maxₖ E|vₖ|² + maxₖ E|wₖ|²`. -/
theorem Dpi_Epi_bench_ker [NeZero N] (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    {Θπ : HVecTuple D n m} (hπ : Θπ.IsScheme)
    (hfπ : Θπ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[μ] ξ₀ a) (Θ : HVecCand D n m)
    (hX : ∀ k, ∀ᵐ ω ∂μ, G *ᵥ (fun a => Θ.X a k ω) = G *ᵥ fun a => (Θπ.fwd a).X k ω)
    (hY : ∀ k, ∀ᵐ ω ∂μ, Gᵀ *ᵥ (fun c => Θ.Y c k ω) = Gᵀ *ᵥ fun c => (Θπ.bwd c).Y k ω)
    (hZ : ∀ c i, Θ.Z c i =ᵐ[μ] (Θπ.bwd c).Z i) (hM : ∀ c k, Θ.M c k =ᵐ[μ] (Θπ.bwd c).M k) :
    Θ.Dpi Θπ.cand
        = Finset.univ.sup' Finset.univ_nonempty
            (fun k => ∑ a, ∫ ω, (Θ.X a k ω - (Θπ.fwd a).X k ω) ^ 2 ∂μ)
          + Finset.univ.sup' Finset.univ_nonempty
            (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - (Θπ.bwd c).Y k ω) ^ 2 ∂μ)
      ∧ Θ.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T ξ₀
        = ∑ a, ∫ ω, (Θ.X a 0 ω - (Θπ.fwd a).X 0 ω) ^ 2 ∂μ
          + ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - (Θπ.bwd c).Y (Fin.last N) ω) ^ 2 ∂μ
          + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∑ a, ∫ ω,
              ((Θ.X a i.succ ω - (Θπ.fwd a).X i.succ ω) - (Θ.X a 0 ω - (Θπ.fwd a).X 0 ω)) ^ 2 ∂μ)
          + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∑ c, ∫ ω,
              ((Θ.Y c i.succ ω - (Θπ.bwd c).Y i.succ ω) - (Θ.Y c 0 ω - (Θπ.bwd c).Y 0 ω)) ^ 2
                ∂μ) := by
  have hJ := APosteriori.Spec.jointBorel_bench (ν := ν) (G := G) (abar := abar) (cbar := cbar)
    (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T
  have hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i)
      (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
    fun i _ => diagonalLipschitzHAt_bench (le_max_left _ _) _
  have hLT : TerminalLipschitz ℱ μ T
      (max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g :=
    terminalLipschitz_bench (le_max_right _ _)
  have hX' : ∀ k, ∀ᵐ ω ∂μ, GX G ((Θ.follower hT hJ hD hL hLT).xAt k ω) = GX G (Θπ.xAt k ω) :=
    fun k => (hX k).mono fun ω h => congrArg (toLp 2) h
  have hY' : ∀ k, ∀ᵐ ω ∂μ,
      ContinuousLinearMap.adjoint (GX G) ((Θ.follower hT hJ hD hL hLT).yAt k ω)
        = ContinuousLinearMap.adjoint (GX G) (Θπ.yAt k ω) :=
    fun k => (hY k).mono fun ω h => by
      simp only [HVecTuple.yAt, adjoint_GX_toLp]
      exact congrArg (toLp 2) h
  obtain ⟨hDpi, hEpi⟩ := HVecTuple.Dpi_Epi_bench_ker (Θ := Θ.follower hT hJ hD hL hLT) hπ hfπ
    (Θ.follows_follower hT hJ hD hL hLT) hX' hY' hZ hM
  refine ⟨?_, ?_⟩
  · rw [← Θ.cand_follower hT hJ hD hL hLT, ← HVecTuple.Dpi_apostOf, hDpi]
    rfl
  · rw [← Θ.Epi_apostOf_follower hT hJ hD hL hLT Θπ hξ, hEpi]
    rfl

end Bare

end HVecCand

end APosteriori.CoupledFBSDEJ
