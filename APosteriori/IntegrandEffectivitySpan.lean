/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.IntegrandEffectivity

/-!
# The effectivity of an integrand-only perturbation within a span

Remark 6.1 of the a-posteriori paper for increments that satisfy the increment isometries on a
span only. Let `K` be a real inner product space, at the covariance-completed increments of §6.1.5
the feature span `V_J ⊆ L²(ν)` with the norm of `L²(ν)`, and let the drivers of the scheme carry
the integrands `ℝ ⊕₂ K`: their increments `Iᵢ` are defined for the square-integrable
`ℱᵢ`-measurable `ℝ ⊕₂ K`-valued integrands, and on these they are isometric up to `τ` and
orthogonal to the past. The scalar linear benchmark of §6.1.1 (`m = n = d = 1`, `G = 1`) with a
jump profile `h₀ ∈ K` maps these integrands to themselves: along a tuple `(X, Y, Z, U, M)` its
coefficient values are

`b = ā 𝔼X − β₁ Y`,   `(σ, h) = (σ₀ − β₁ Z, h₀ − β₁ U)`,   `f = β₂ X + c̄ 𝔼X`,   `g = X + Ḡ 𝔼X`,

and the estimator of Definition 3.7 of a candidate, with these coefficients read along the
candidate and its own law, is `Eπ = E|X₀ − ξ₀|² + E|Y_N − g|² + maxᵢ E|Cˣᵢ|² + maxᵢ E|Cʸᵢ|²`.
For a candidate with the states and the martingale of an exact solution and any integrands
`(Ẑᵢ, Ûᵢ)` in `ℝ ⊕₂ K`, the residual paths are `Cˣᵢ = β₁ ∑_{j ≤ i} Iⱼ(δZⱼ, δUⱼ)` and
`Cʸᵢ = −∑_{j ≤ i} Iⱼ(δZⱼ, δUⱼ)`, and

`Dπ = A`,   `Eπ = (1 + β₁²) A`,   `A = ∑ᵢ τ E(|δZᵢ|² + ‖δUᵢ‖²_K)`.

At `K = L²(ν)` the benchmark and the estimator written out here are the coefficients
`benchCoeffs` and the estimator `HVecCand.Epi` (`HVecTuple.follows_benchCoeffs_one_iff`,
`HVecCand.Epi_benchCoeffs_one`).

## Main definitions

* `HVecTuple.FollowsScalarBench` — the coefficient values of a tuple are those of the scalar
  linear benchmark read along it.
* `HVecCand.scalarBenchEpi` — the estimator of Definition 3.7 of a candidate for the scalar linear
  benchmark.
* `HGridDrivers.restrict` — the drivers restricted along a linear isometry of the integrands.
* `prodSubmoduleₗᵢ` — the inclusion `ℝᵈ ⊕₂ V → ℝᵈ ⊕₂ W` of a subspace `V ⊆ W`.

## Main statements

* `HVecCand.Dpi_scalarBenchEpi` — `Dπ = A` and `Eπ = (1 + β₁²) A`.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] {N : ℕ}

/-! ### Restricted drivers -/

section Restrict

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- The drivers restricted along a linear isometry `e : H' →ₗᵢ[ℝ] H`: the node σ-algebras and the
step size of `D`, and at each node the increment of `U` is the increment of `e ∘ U`. -/
noncomputable def HGridDrivers.restrict (D : HGridDrivers μ N H) (e : H' →ₗᵢ[ℝ] H) :
    HGridDrivers μ N H' where
  ℱ := D.ℱ
  le_ambient := D.le_ambient
  mono := D.mono
  τ := D.τ
  τ_pos := D.τ_pos
  step i := (D.step i).restrict e

@[simp]
theorem HGridDrivers.restrict_τ (D : HGridDrivers μ N H) (e : H' →ₗᵢ[ℝ] H) :
    (D.restrict e).τ = D.τ := rfl

variable (d : ℕ) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The inclusion `ℝᵈ ⊕₂ V → ℝᵈ ⊕₂ W` of a subspace `V` of `W`, a linear isometry. -/
noncomputable def prodSubmoduleₗᵢ (V : Submodule ℝ W) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × V) →ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × W) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × W)).symm.toLinearMap
    ∘ₗ (LinearMap.prodMap LinearMap.id V.subtype)
    ∘ₗ (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × V)).toLinearMap
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2,
      prod_norm_sq_eq_of_L2]
    rfl

@[simp]
theorem prodSubmoduleₗᵢ_apply (V : Submodule ℝ W) (z : EuclideanSpace ℝ (Fin d)) (v : V) :
    prodSubmoduleₗᵢ d V (toLp 2 (z, v)) = toLp 2 (z, (v : W)) := rfl

end Restrict

/-! ### The scalar linear benchmark on `ℝ ⊕₂ K` -/

variable {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × K))}

namespace HVecTuple
open MVFBSDEJ APosteriori

/-- The coefficient values of a tuple with one forward and one backward coordinate and
integrands in `ℝ ⊕₂ K` are those of the scalar linear benchmark of §6.1.1 (`d = 1`, `G = 1`)
with jump profile `h₀ ∈ K`, read along the tuple and the law of its state: at each node `i`,
`bᵢ = ā 𝔼Xᵢ − β₁ Yᵢ`, `sᵢ = (σ₀ − β₁ Zᵢ, h₀ − β₁ Uᵢ)` and `fᵢ = β₂ Xᵢ + c̄ 𝔼Xᵢ`, and
`g = X_N + Ḡ 𝔼X_N`. -/
structure FollowsScalarBench (Θ : HVecTuple D 1 1) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1)) (h₀ : K) : Prop where
  b : ∀ i, (Θ.fwd 0).b i
    = fun ω => abar * ∫ ω', (Θ.fwd 0).X i.castSucc ω' ∂μ - β₁ * (Θ.bwd 0).Y i.castSucc ω
  s : ∀ i, (Θ.fwd 0).s i
    = fun ω => toLp 2 (σ₀ - β₁ • ((Θ.bwd 0).Z i ω).fst, h₀ - β₁ • ((Θ.bwd 0).Z i ω).snd)
  f : ∀ i, (Θ.bwd 0).f i
    = fun ω => β₂ * (Θ.fwd 0).X i.castSucc ω + cbar * ∫ ω', (Θ.fwd 0).X i.castSucc ω' ∂μ
  g : (Θ.bwd 0).g
    = fun ω => (Θ.fwd 0).X (Fin.last N) ω + Gbar * ∫ ω', (Θ.fwd 0).X (Fin.last N) ω' ∂μ

end HVecTuple

namespace HVecCand
open MVFBSDEJ APosteriori

/-- **The estimator of Definition 3.7 for the scalar linear benchmark** on the integrands
`ℝ ⊕₂ K`, with jump profile `h₀ ∈ K` and initial datum `ξ₀`, the coefficients read along the
candidate and the law of its state:
`Eπ = E|X₀ − ξ₀|² + E|Y_N − g|² + maxᵢ E|Cˣᵢ|² + maxᵢ E|Cʸᵢ|²` with `g = X_N + Ḡ 𝔼X_N`,
`Cˣᵢ = X_{i+1} − X₀ − ∑_{j ≤ i} (τ (ā 𝔼Xⱼ − β₁ Yⱼ) + Iⱼ (σ₀ − β₁ Zⱼ, h₀ − β₁ Uⱼ))` and
`Cʸᵢ = Y_{i+1} − Y₀ + ∑_{j ≤ i} (τ (β₂ Xⱼ + c̄ 𝔼Xⱼ) − Iⱼ (Zⱼ, Uⱼ)) − M_{i+1}`. -/
noncomputable def scalarBenchEpi [NeZero N] (Θ : HVecCand D 1 1) (abar cbar Gbar β₁ β₂ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1)) (h₀ : K) (ξ₀ : Ω → ℝ) : ℝ :=
  ∫ ω, (Θ.X 0 0 ω - ξ₀ ω) ^ 2 ∂μ
    + ∫ ω, (Θ.Y 0 (Fin.last N) ω
      - (Θ.X 0 (Fin.last N) ω + Gbar * ∫ ω', Θ.X 0 (Fin.last N) ω' ∂μ)) ^ 2 ∂μ
    + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∫ ω, (Θ.X 0 i.succ ω - Θ.X 0 0 ω
      - cum (fun j => D.τ * (abar * ∫ ω', Θ.X 0 j.castSucc ω' ∂μ - β₁ * Θ.Y 0 j.castSucc ω)
        + D.incr j (fun ω' => toLp 2 (σ₀ - β₁ • (Θ.Z 0 j ω').fst, h₀ - β₁ • (Θ.Z 0 j ω').snd))
          ω) i.succ) ^ 2 ∂μ)
    + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∫ ω, (Θ.Y 0 i.succ ω - Θ.Y 0 0 ω
      + cum (fun j => D.τ * (β₂ * Θ.X 0 j.castSucc ω + cbar * ∫ ω', Θ.X 0 j.castSucc ω' ∂μ)
        - D.incr j (Θ.Z 0 j) ω) i.succ
      - Θ.M 0 i.succ ω) ^ 2 ∂μ)

/-! ### The candidate with the benchmark coefficients -/

section Tuple

variable (Θ : HVecCand D 1 1) (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1)) (h₀ : K)

/-- The forward integrand `(σ₀ − β₁ Z, h₀ − β₁ U)` is `(σ₀, h₀) − β₁ (Z, U)`. -/
theorem scalarBench_s_eq (x : WithLp 2 (EuclideanSpace ℝ (Fin 1) × K)) :
    (toLp 2 (σ₀ - β₁ • x.fst, h₀ - β₁ • x.snd) : WithLp 2 (EuclideanSpace ℝ (Fin 1) × K))
      = toLp 2 (σ₀, h₀) - β₁ • x := rfl

theorem memLp_scalarBench_s [IsFiniteMeasure μ] (i : Fin N) :
    MemLp (fun ω => (toLp 2 (σ₀ - β₁ • (Θ.Z 0 i ω).fst, h₀ - β₁ • (Θ.Z 0 i ω).snd) :
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × K))) 2 μ := by
  simp only [scalarBench_s_eq]
  exact (memLp_const _).sub ((Θ.memLp_Z 0 i).const_smul β₁)

theorem adapted_scalarBench_s (i : Fin N) :
    StronglyMeasurable[D.ℱ i.castSucc] (fun ω => (toLp 2 (σ₀ - β₁ • (Θ.Z 0 i ω).fst,
      h₀ - β₁ • (Θ.Z 0 i ω).snd) : WithLp 2 (EuclideanSpace ℝ (Fin 1) × K))) := by
  simp only [scalarBench_s_eq]
  exact stronglyMeasurable_const.sub ((Θ.adapted_Z 0 i).const_smul β₁)

/-- The vector tuple with the states, integrands and martingale of a candidate and the coefficient
values of the scalar linear benchmark read along it. -/
noncomputable def scalarBenchTuple [IsFiniteMeasure μ] : HVecTuple D 1 1 where
  fwd _ :=
    { X := Θ.X 0
      b := fun i ω => abar * ∫ ω', Θ.X 0 i.castSucc ω' ∂μ - β₁ * Θ.Y 0 i.castSucc ω
      s := fun i ω => toLp 2 (σ₀ - β₁ • (Θ.Z 0 i ω).fst, h₀ - β₁ • (Θ.Z 0 i ω).snd)
      memLp_X := Θ.memLp_X 0
      adapted_X := Θ.adapted_X 0
      memLp_b := fun _ => (memLp_const _).sub ((Θ.memLp_Y 0 _).const_mul β₁)
      adapted_b := fun _ => stronglyMeasurable_const.sub ((Θ.adapted_Y 0 _).const_mul β₁)
      memLp_s := Θ.memLp_scalarBench_s β₁ σ₀ h₀
      adapted_s := Θ.adapted_scalarBench_s β₁ σ₀ h₀ }
  bwd _ :=
    { Y := Θ.Y 0
      Z := Θ.Z 0
      M := Θ.M 0
      f := fun i ω => β₂ * Θ.X 0 i.castSucc ω + cbar * ∫ ω', Θ.X 0 i.castSucc ω' ∂μ
      g := fun ω => Θ.X 0 (Fin.last N) ω + Gbar * ∫ ω', Θ.X 0 (Fin.last N) ω' ∂μ
      memLp_Y := Θ.memLp_Y 0
      adapted_Y := Θ.adapted_Y 0
      memLp_Z := Θ.memLp_Z 0
      adapted_Z := Θ.adapted_Z 0
      memLp_M := Θ.memLp_M 0
      adapted_M := Θ.adapted_M 0
      memLp_f := fun _ => ((Θ.memLp_X 0 _).const_mul β₂).add (memLp_const _)
      adapted_f := fun _ =>
        ((Θ.adapted_X 0 _).const_mul β₂).add stronglyMeasurable_const
      memLp_g := (Θ.memLp_X 0 _).add (memLp_const _)
      adapted_g := (Θ.adapted_X 0 _).add stronglyMeasurable_const
      M_zero := Θ.M_zero 0
      M_mart := Θ.M_mart 0
      M_orth := Θ.M_orth 0 }

end Tuple

/-! ### The two identities -/

section Identities

variable [IsProbabilityMeasure μ] {abar cbar Gbar β₁ β₂ : ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1)}
  {h₀ : K} {Θπ : HVecTuple D 1 1} (Θ : HVecCand D 1 1)

omit [IsProbabilityMeasure μ] in
/-- The energy of a cumulative sum of integrand-increment differences:
`‖∑_{j < k} Iⱼ δZⱼ‖² = ∑_{j < k} τ E‖δZⱼ‖²`. -/
theorem norm_cum_dzIncr_sq (Θ' : HVecTuple D 1 1) (k : Fin (N + 1)) :
    ‖cum ((Θ'.bwdTuple 0).dzIncr (Θπ.bwdTuple 0)) k‖ ^ 2
      = cum (fun j => D.τ * (Θ'.bwdTuple 0).eδZ (Θπ.bwdTuple 0) j) k := by
  rw [((Θ'.bwdTuple 0).isNodeMartingaleDifference_dzIncr (Θπ.bwdTuple 0)).norm_cum_sq D.mono]
  simp only [HGridTuple.norm_dzIncr_sq]

variable (hπ : Θπ.IsScheme) (hfπ : Θπ.FollowsScalarBench abar cbar Gbar β₁ β₂ σ₀ h₀)
  (hX : ∀ k, Θ.X 0 k =ᵐ[μ] (Θπ.fwd 0).X k) (hY : ∀ k, Θ.Y 0 k =ᵐ[μ] (Θπ.bwd 0).Y k)
  (hM : ∀ k, Θ.M 0 k =ᵐ[μ] (Θπ.bwd 0).M k)
include hπ hfπ hX hY

/-- The forward residual path of an integrand-only perturbation:
`Cˣᵢ = β₁ ∑_{j ≤ i} Iⱼ δZⱼ`. -/
theorem CX_scalarBenchTuple (i : Fin N) :
    ((Θ.scalarBenchTuple abar cbar Gbar β₁ β₂ σ₀ h₀).fwdTuple 0).CX i
      = β₁ • cum (((Θ.scalarBenchTuple abar cbar Gbar β₁ β₂ σ₀ h₀).bwdTuple 0).dzIncr
          (Θπ.bwdTuple 0)) i.succ := by
  set Θ' := Θ.scalarBenchTuple abar cbar Gbar β₁ β₂ σ₀ h₀
  have hdX : ∀ k, (Θ'.fwdTuple 0).dX (Θπ.fwdTuple 0) k = 0 := fun k => by
    change (Θ'.fwdTuple 0).Xv k - (Θπ.fwdTuple 0).Xv k = 0
    rw [sub_eq_zero]
    exact MemLp.toLp_congr _ _ (hX k)
  have hdb : ∀ j, (Θ'.fwdTuple 0).db (Θπ.fwdTuple 0) j = 0 := fun j => by
    change (Θ'.fwdTuple 0).bv j - (Θπ.fwdTuple 0).bv j = 0
    rw [sub_eq_zero]
    refine MemLp.toLp_congr _ _ ?_
    change (fun ω => abar * ∫ ω', Θ.X 0 j.castSucc ω' ∂μ - β₁ * Θ.Y 0 j.castSucc ω)
      =ᵐ[μ] (Θπ.fwd 0).b j
    rw [hfπ.b j, integral_congr_ae (hX j.castSucc)]
    filter_upwards [hY j.castSucc] with ω hω
    rw [hω]
  have hds : ∀ j, (Θ'.fwdTuple 0).dsIncr (Θπ.fwdTuple 0) j
      = (-β₁) • (Θ'.bwdTuple 0).dzIncr (Θπ.bwdTuple 0) j := fun j => by
    rw [HGridTuple.dsIncr_eq, HGridTuple.dzIncr_eq, ← map_smul, ← toLpMeas_smul]
    refine congrArg _ (toLpMeas_congr _ _ _ _ _ (Eventually.of_forall fun ω => ?_))
    change toLp 2 (σ₀ - β₁ • (Θ.Z 0 j ω).fst, h₀ - β₁ • (Θ.Z 0 j ω).snd) - (Θπ.fwd 0).s j ω
      = (-β₁) • (Θ.Z 0 j ω - (Θπ.bwd 0).Z j ω)
    rw [hfπ.s j]
    simp only [scalarBench_s_eq]
    module
  have e : (fun j => D.τ • (Θ'.fwdTuple 0).db (Θπ.fwdTuple 0) j
      + (Θ'.fwdTuple 0).dsIncr (Θπ.fwdTuple 0) j)
      = fun j => (-β₁) • (Θ'.bwdTuple 0).dzIncr (Θπ.bwdTuple 0) j :=
    funext fun j => by rw [hdb, hds, smul_zero, zero_add]
  rw [HGridTuple.CX_eq _ _ (hπ.fwdTuple 0) i, hdX, hdX, e, cum_smul, sub_self, zero_sub,
    neg_smul, neg_neg]

include hM in
/-- The backward residual path of an integrand-only perturbation:
`Cʸᵢ = −∑_{j ≤ i} Iⱼ δZⱼ`. -/
theorem CY_scalarBenchTuple (i : Fin N) :
    ((Θ.scalarBenchTuple abar cbar Gbar β₁ β₂ σ₀ h₀).bwdTuple 0).CY i
      = (-1 : ℝ) • cum (((Θ.scalarBenchTuple abar cbar Gbar β₁ β₂ σ₀ h₀).bwdTuple 0).dzIncr
          (Θπ.bwdTuple 0)) i.succ := by
  set Θ' := Θ.scalarBenchTuple abar cbar Gbar β₁ β₂ σ₀ h₀
  have hdY : ∀ k, (Θ'.bwdTuple 0).dY (Θπ.bwdTuple 0) k = 0 := fun k => by
    change (Θ'.bwdTuple 0).Yv k - (Θπ.bwdTuple 0).Yv k = 0
    rw [sub_eq_zero]
    exact MemLp.toLp_congr _ _ (hY k)
  have hdM : ∀ k, (Θ'.bwdTuple 0).dM (Θπ.bwdTuple 0) k = 0 := fun k => by
    change (Θ'.bwdTuple 0).Mv k - (Θπ.bwdTuple 0).Mv k = 0
    rw [sub_eq_zero]
    exact MemLp.toLp_congr _ _ (hM k)
  have hdf : ∀ j, (Θ'.bwdTuple 0).df (Θπ.bwdTuple 0) j = 0 := fun j => by
    change (Θ'.bwdTuple 0).fv j - (Θπ.bwdTuple 0).fv j = 0
    rw [sub_eq_zero]
    refine MemLp.toLp_congr _ _ ?_
    change (fun ω => β₂ * Θ.X 0 j.castSucc ω + cbar * ∫ ω', Θ.X 0 j.castSucc ω' ∂μ)
      =ᵐ[μ] (Θπ.bwd 0).f j
    rw [hfπ.f j, integral_congr_ae (hX j.castSucc)]
    filter_upwards [hX j.castSucc] with ω hω
    rw [hω]
  have e : (fun j => D.τ • (Θ'.bwdTuple 0).df (Θπ.bwdTuple 0) j
      - (Θ'.bwdTuple 0).dzIncr (Θπ.bwdTuple 0) j)
      = fun j => (-1 : ℝ) • (Θ'.bwdTuple 0).dzIncr (Θπ.bwdTuple 0) j :=
    funext fun j => by rw [hdf, smul_zero, zero_sub, neg_one_smul]
  rw [HGridTuple.CY_eq _ _ (hπ.bwdTuple 0) i, hdY, hdY, hdM, e, cum_smul, sub_self, zero_add,
    sub_zero]

include hM in
/-- **Remark 6.1 within a span.** On drivers with integrands in `ℝ ⊕₂ K`, let `Θπ` solve the
scheme with the coefficient values of the scalar linear benchmark with jump profile `h₀ ∈ K` read
along it and start from `ξ₀`, and let the candidate `Θ` have the states and the martingale of `Θπ`
almost surely, its integrands being arbitrary. Then the true error of (1.2) and the estimator of
Definition 3.7, with the benchmark read along the candidate and its own law, are

`Dπ = A`,   `Eπ = (1 + β₁²) A`,   `A = ∑ᵢ τ E‖(Ẑᵢ, Ûᵢ) − (Zᵢ, Uᵢ)‖²`. -/
theorem Dpi_scalarBenchEpi [NeZero N] {ξ₀ : Ω → ℝ} (hξ : (Θπ.fwd 0).X 0 =ᵐ[μ] ξ₀) :
    Θ.Dpi Θπ.cand = ∑ i, D.τ * ∫ ω, ‖Θ.Z 0 i ω - (Θπ.bwd 0).Z i ω‖ ^ 2 ∂μ
      ∧ Θ.scalarBenchEpi abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀
        = (1 + β₁ ^ 2) * ∑ i, D.τ * ∫ ω, ‖Θ.Z 0 i ω - (Θπ.bwd 0).Z i ω‖ ^ 2 ∂μ := by
  set Θ' := Θ.scalarBenchTuple abar cbar Gbar β₁ β₂ σ₀ h₀
  have hsq0 : ∀ {f g : Ω → ℝ}, f =ᵐ[μ] g → ∫ ω, (f ω - g ω) ^ 2 ∂μ = 0 := fun hfg => by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hfg] with ω hω
    simp [hω]
  refine ⟨?_, ?_⟩
  · unfold Dpi
    simp only [Fin.sum_univ_one]
    have h1 : ∀ k, ∫ ω, (Θ.X 0 k ω - Θπ.cand.X 0 k ω) ^ 2 ∂μ = 0 := fun k => hsq0 (hX k)
    have h2 : ∀ k, ∫ ω, (Θ.Y 0 k ω - Θπ.cand.Y 0 k ω) ^ 2 ∂μ = 0 := fun k => hsq0 (hY k)
    have h3 : ∫ ω, (Θ.M 0 (Fin.last N) ω - Θπ.cand.M 0 (Fin.last N) ω) ^ 2 ∂μ = 0 :=
      hsq0 (hM _)
    simp only [h1, h2, h3, Finset.sup'_const, zero_add, add_zero]
    rfl
  · have hF : ∀ j, 0 ≤ D.τ * (Θ'.bwdTuple 0).eδZ (Θπ.bwdTuple 0) j := fun j =>
      mul_nonneg D.τ_nonneg ((Θ'.bwdTuple 0).eδZ_nonneg (Θπ.bwdTuple 0) j)
    have hX0 : ∫ ω, (Θ.X 0 0 ω - ξ₀ ω) ^ 2 ∂μ = 0 := hsq0 ((hX 0).trans hξ)
    have hT : ∫ ω, (Θ.Y 0 (Fin.last N) ω
        - (Θ.X 0 (Fin.last N) ω + Gbar * ∫ ω', Θ.X 0 (Fin.last N) ω' ∂μ)) ^ 2 ∂μ = 0 := by
      refine hsq0 ?_
      have hg := hfπ.g
      rw [integral_congr_ae (hX (Fin.last N))]
      filter_upwards [hY (Fin.last N), (hπ.bwd 0).terminal, hX (Fin.last N)] with ω h1 h2 h3
      rw [h1, h2, hg, h3]
    have hCX : ∀ i : Fin N, ∫ ω, (Θ.X 0 i.succ ω - Θ.X 0 0 ω
        - cum (fun j => D.τ * (abar * ∫ ω', Θ.X 0 j.castSucc ω' ∂μ - β₁ * Θ.Y 0 j.castSucc ω)
          + D.incr j (fun ω' => toLp 2 (σ₀ - β₁ • (Θ.Z 0 j ω').fst,
            h₀ - β₁ • (Θ.Z 0 j ω').snd)) ω) i.succ) ^ 2 ∂μ
        = β₁ ^ 2 * cum (fun j => D.τ * (Θ'.bwdTuple 0).eδZ (Θπ.bwdTuple 0) j) i.succ :=
      fun i => by
        have hn := HGridTuple.norm_CX_sq_eq (Θ'.fwdTuple 0) i
        have hs : ∀ j, (D.step j).incrFun ((Θ'.fwdTuple 0).sv j)
            = D.incr j (fun ω' => toLp 2 (σ₀ - β₁ • (Θ.Z 0 j ω').fst,
              h₀ - β₁ • (Θ.Z 0 j ω').snd)) := fun j => (D.incr_eq j _ _).symm
        simp only [hs] at hn
        rw [← norm_cum_dzIncr_sq]
        refine hn.symm.trans ?_
        rw [CX_scalarBenchTuple Θ hπ hfπ hX hY i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hCY : ∀ i : Fin N, ∫ ω, (Θ.Y 0 i.succ ω - Θ.Y 0 0 ω
        + cum (fun j => D.τ * (β₂ * Θ.X 0 j.castSucc ω + cbar * ∫ ω', Θ.X 0 j.castSucc ω' ∂μ)
          - D.incr j (Θ.Z 0 j) ω) i.succ
        - Θ.M 0 i.succ ω) ^ 2 ∂μ
        = 1 * cum (fun j => D.τ * (Θ'.bwdTuple 0).eδZ (Θπ.bwdTuple 0) j) i.succ := fun i => by
      have hn := HGridTuple.norm_CY_sq_eq (Θ'.bwdTuple 0) i
      have hz : ∀ j, (D.step j).incrFun ((Θ'.bwdTuple 0).Zv j) = D.incr j (Θ.Z 0 j) :=
        fun j => (D.incr_eq j _ _).symm
      simp only [hz] at hn
      rw [← norm_cum_dzIncr_sq, one_mul]
      refine hn.symm.trans ?_
      rw [CY_scalarBenchTuple Θ hπ hfπ hX hY hM i, norm_smul, norm_neg, norm_one, one_mul]
    unfold scalarBenchEpi
    rw [hX0, hT]
    simp only [hCX, hCY]
    rw [HVecTuple.sup'_mul_cum_succ hF (sq_nonneg β₁),
      HVecTuple.sup'_mul_cum_succ hF zero_le_one]
    have hA : ∑ j, D.τ * (Θ'.bwdTuple 0).eδZ (Θπ.bwdTuple 0) j
        = ∑ i, D.τ * ∫ ω, ‖Θ.Z 0 i ω - (Θπ.bwd 0).Z i ω‖ ^ 2 ∂μ := rfl
    rw [hA]
    ring

end Identities

end HVecCand

end APosteriori.CoupledFBSDEJ
