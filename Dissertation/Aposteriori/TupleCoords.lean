/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.System.HilbertW2
import Dissertation.WellPosedness.System.Operators

/-!
# The tuple space of the well-posedness paper in coordinates

The tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)` of the well-posedness paper, with its
Hilbert norm `(|x|² + |y|² + |z|²_F + ‖u‖²_{L²(ν)})^{1/2}`, is the `L²` product of the forward
state, the backward value and `m` copies of the integrand space `ℝᵈ × L²(ν)`, one for each
backward coordinate:

`H ≅ ℝⁿ ⊕₂ ℝᵐ ⊕₂ (ℝᵈ ⊕₂ L²(ν))^{⊕₂ m}`,   `(x, y, z, u) ↦ (x, y, (z_{k·}, u_k)_k)`,

with `z_{k·} ∈ ℝᵈ` the `k`-th row of `z` and `u_k ∈ L²(ν)` the `k`-th coordinate of `u`. The
integrand factor `ℝᵈ ⊕₂ L²(ν)` is the integrand space of the Lévy drivers of the discrete
scheme (`LevyL2Integrand d ν`), on which the `H`-valued grid tuples carry their integrands, so a
backward coordinate of a tuple is a scalar value and one such integrand. The identification is
built from two isometries: the rows of an `ι × κ` array, and the coordinates of an element of
`L²(ν; ℝ^ι)`, whose inner product is `⟪u, v⟫ = ∑ₖ ⟪u_k, v_k⟫_{L²(ν)}`.

Under this identification the coupling matrix acts coordinatewise: the `k`-th integrand of
`(G σ, G h)` is `∑ₐ G_{ka} (σ_{a·}, h_a)`. The interior pairing and the dissipation of
Assumption 2.5 therefore become sums over the backward coordinates of scalar `G`-pairings and of
`G`-mixed integrand pairings.

## Main definitions

* `lpCoord`, `lpPiEquiv` — the coordinates of `L²(ν; ℝ^ι)`, and
  `L²(ν; ℝ^ι) ≃ₗᵢ (L²(ν))^{⊕₂ ι}`.
* `rowsEquiv` — the rows of an array, `ℝ^{ι × κ} ≃ₗᵢ (ℝ^κ)^{⊕₂ ι}`.
* `integrandCoordEquiv` — `ℝ^{ι × κ} ⊕₂ L²(ν; ℝ^ι) ≃ₗᵢ (ℝ^κ ⊕₂ L²(ν))^{⊕₂ ι}`.
* `TupleCoord` — the coordinate space `ℝⁿ ⊕₂ ℝᵐ ⊕₂ (ℝᵈ ⊕₂ L²(ν))^{⊕₂ m}` of the tuple space.
* `ChannelDiffH`, `fwdIntegrandCoord`, `bwdIntegrandCoord` — the channel differences on the
  channels of the tuple space and the integrands of their coordinates.

## Main statements

* `inner_eq_sum_inner_lpCoord` — `⟪u, v⟫_{L²(ν; ℝ^ι)} = ∑ₖ ⟪u_k, v_k⟫_{L²(ν)}`.
* `integrandCoordEquiv_G` — the coupling matrix acts coordinatewise on the integrands.
* `interiorPairing_eq_sum_coord`, `dissipation_eq_sum_coord` — the interior pairing and the
  dissipation of Assumption 2.5 in coordinates.
-/

open MeasureTheory Matrix WithLp Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System
open scoped InnerProductSpace ENNReal

namespace Dissertation.Aposteriori

/-! ### The coordinates of `L²(ν; ℝ^ι)` -/

section LpCoord

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) {ι : Type*} [Fintype ι]

/-- The `k`-th coordinate `e ↦ u(e)_k` of an element `u` of `L²(ν; ℝ^ι)`. -/
noncomputable def lpCoord (k : ι) : Lp (EuclideanSpace ℝ ι) 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (EuclideanSpace.proj k).compLpL 2 ν

/-- The map `r ↦ (e ↦ r(e) eₖ)` from `L²(ν)` to `L²(ν; ℝ^ι)`: `k`-th coordinate `r`, the others
`0`. -/
noncomputable def lpSingle [DecidableEq ι] (k : ι) : Lp ℝ 2 ν →L[ℝ] Lp (EuclideanSpace ℝ ι) 2 ν :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2 ν

variable {ν}

/-- The `k`-th coordinate of `u` is `e ↦ u(e)_k`, `ν`-almost everywhere. -/
theorem coeFn_lpCoord (k : ι) (u : Lp (EuclideanSpace ℝ ι) 2 ν) :
    lpCoord ν k u =ᵐ[ν] fun e => u e k :=
  ContinuousLinearMap.coeFn_compLpL _ u

/-- **The inner product of `L²(ν; ℝ^ι)` in coordinates**: `⟪u, v⟫ = ∑ₖ ⟪u_k, v_k⟫_{L²(ν)}`. -/
theorem inner_eq_sum_inner_lpCoord (u v : Lp (EuclideanSpace ℝ ι) 2 ν) :
    ⟪u, v⟫_ℝ = ∑ k, ⟪lpCoord ν k u, lpCoord ν k v⟫_ℝ := by
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ fun k _ => L2.integrable_inner (𝕜 := ℝ) _ _]
  refine integral_congr_ae ?_
  have h : ∀ᵐ e ∂ν, ∀ k, lpCoord ν k u e = u e k ∧ lpCoord ν k v e = v e k := by
    rw [ae_all_iff]
    intro k
    filter_upwards [coeFn_lpCoord k u, coeFn_lpCoord k v] with e h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [h] with e he
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [(he k).1, (he k).2]

/-- `‖u‖²_{L²(ν; ℝ^ι)} = ∑ₖ ‖u_k‖²_{L²(ν)}`. -/
theorem norm_sq_eq_sum_norm_lpCoord_sq (u : Lp (EuclideanSpace ℝ ι) 2 ν) :
    ‖u‖ ^ 2 = ∑ k, ‖lpCoord ν k u‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact inner_eq_sum_inner_lpCoord u u

/-- The `j`-th coordinate of `e ↦ r(e) eₖ` is `r` for `j = k` and `0` otherwise. -/
theorem lpCoord_lpSingle [DecidableEq ι] (j k : ι) (r : Lp ℝ 2 ν) :
    lpCoord ν j (lpSingle ν k r) = Pi.single (M := fun _ => Lp ℝ 2 ν) k r j := by
  have hS := ContinuousLinearMap.coeFn_compLpL (μ := ν) (p := 2)
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))) r
  by_cases hjk : j = k
  · subst hjk
    rw [Pi.single_eq_same]
    ext1
    filter_upwards [coeFn_lpCoord j (lpSingle ν j r), hS] with e h1 h2
    rw [h1]
    change (lpSingle ν j r) e j = r e
    rw [lpSingle, h2]
    simp
  · rw [Pi.single_eq_of_ne hjk]
    ext1
    filter_upwards [coeFn_lpCoord j (lpSingle ν k r), hS, Lp.coeFn_zero ℝ 2 ν] with e h1 h2 h3
    rw [h1, h3]
    change (lpSingle ν k r) e j = 0
    rw [lpSingle, h2]
    simp [hjk]

variable (ν ι) in
/-- The coordinates `u ↦ (u_k)_k` as a linear isometry `L²(ν; ℝ^ι) → (L²(ν))^{⊕₂ ι}`. -/
noncomputable def lpPiIsometry :
    Lp (EuclideanSpace ℝ ι) 2 ν →ₗᵢ[ℝ] PiLp 2 (fun _ : ι => Lp ℝ 2 ν) :=
  LinearMap.isometryOfInner
    ((WithLp.linearEquiv 2 ℝ (ι → Lp ℝ 2 ν)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun k => (lpCoord ν k).toLinearMap)
    (fun u v => by
      rw [inner_eq_sum_inner_lpCoord u v, PiLp.inner_apply]
      rfl)

/-- Every family of coordinates is attained: `(r_k)_k` is the family of `∑ₖ r_k eₖ`. -/
theorem surjective_lpPiIsometry : Function.Surjective (lpPiIsometry ν ι) := by
  classical
  intro w
  refine ⟨∑ k, lpSingle ν k (w k), ?_⟩
  ext j : 1
  change lpCoord ν j (∑ k, lpSingle ν k (w k)) = w j
  rw [map_sum]
  simp_rw [lpCoord_lpSingle]
  simp [Finset.sum_pi_single]

variable (ν ι) in
/-- **The coordinates of `L²(ν; ℝ^ι)`**: `L²(ν; ℝ^ι) ≃ₗᵢ (L²(ν))^{⊕₂ ι}`, `u ↦ (u_k)_k`. -/
noncomputable def lpPiEquiv : Lp (EuclideanSpace ℝ ι) 2 ν ≃ₗᵢ[ℝ] PiLp 2 (fun _ : ι => Lp ℝ 2 ν) :=
  LinearIsometryEquiv.ofSurjective (lpPiIsometry ν ι) surjective_lpPiIsometry

@[simp]
theorem lpPiEquiv_apply (u : Lp (EuclideanSpace ℝ ι) 2 ν) (k : ι) :
    lpPiEquiv ν ι u k = lpCoord ν k u :=
  rfl

end LpCoord

/-! ### The rows of an array -/

section Rows

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- **The rows of an array**: `ℝ^{ι × κ} ≃ₗᵢ (ℝ^κ)^{⊕₂ ι}`, `z ↦ (z_{k·})_k`, for the Frobenius
norm on `ℝ^{ι × κ}`. -/
noncomputable def rowsEquiv :
    EuclideanSpace ℝ (ι × κ) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : ι => EuclideanSpace ℝ κ) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd ι κ).symm).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 fun _ _ => ℝ)

variable {ι κ}

@[simp]
theorem rowsEquiv_apply (z : EuclideanSpace ℝ (ι × κ)) (i : ι) (j : κ) :
    rowsEquiv ι κ z i j = z (i, j) :=
  rfl

@[simp]
theorem rowsEquiv_symm_apply (w : PiLp 2 (fun _ : ι => EuclideanSpace ℝ κ)) (p : ι × κ) :
    (rowsEquiv ι κ).symm w p = w p.1 p.2 :=
  rfl

end Rows

/-! ### Transposing an `L²` product of `L²` products -/

section Zip

variable {ι : Type*} [Fintype ι] (A B : ι → Type*) [∀ i, NormedAddCommGroup (A i)]
  [∀ i, InnerProductSpace ℝ (A i)] [∀ i, NormedAddCommGroup (B i)]
  [∀ i, InnerProductSpace ℝ (B i)]

/-- `(⊕₂ᵢ Aᵢ) ⊕₂ (⊕₂ᵢ Bᵢ) ≃ₗᵢ ⊕₂ᵢ (Aᵢ ⊕₂ Bᵢ)`, `(a, b) ↦ (aᵢ, bᵢ)ᵢ`. -/
noncomputable def piLpZip :
    WithLp 2 (PiLp 2 A × PiLp 2 B) ≃ₗᵢ[ℝ] PiLp 2 (fun i => WithLp 2 (A i × B i)) where
  toFun w := toLp 2 fun i => toLp 2 (w.fst i, w.snd i)
  invFun v := toLp 2 (toLp 2 fun i => (v i).fst, toLp 2 fun i => (v i).snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' w := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Finset.sum_add_distrib]

end Zip

/-! ### The integrand coordinates -/

section Integrand

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- **The integrands of the coordinates**: `ℝ^{ι × κ} ⊕₂ L²(ν; ℝ^ι) ≃ₗᵢ (ℝ^κ ⊕₂ L²(ν))^{⊕₂ ι}`,
`(z, u) ↦ (z_{k·}, u_k)_k`. For `κ = Fin d` the factor `ℝᵈ ⊕₂ L²(ν)` is the integrand space of
one coordinate. -/
noncomputable def integrandCoordEquiv :
    WithLp 2 (EuclideanSpace ℝ (ι × κ) × Lp (EuclideanSpace ℝ ι) 2 ν) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : ι => WithLp 2 (EuclideanSpace ℝ κ × Lp ℝ 2 ν)) :=
  (LinearIsometryEquiv.withLpProdCongr 2 (rowsEquiv ι κ) (lpPiEquiv ν ι)).trans (piLpZip _ _)

variable {ν ι κ}

theorem integrandCoordEquiv_apply (w : WithLp 2 (EuclideanSpace ℝ (ι × κ) ×
    Lp (EuclideanSpace ℝ ι) 2 ν)) (k : ι) :
    integrandCoordEquiv ν ι κ w k = toLp 2 (rowsEquiv ι κ w.fst k, lpCoord ν k w.snd) :=
  rfl

end Integrand

/-! ### The coordinate space of the tuple space -/

section TupleCoord

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (n m d : ℕ)

/-- The coordinate space `ℝⁿ ⊕₂ ℝᵐ ⊕₂ (ℝᵈ ⊕₂ L²(ν))^{⊕₂ m}` of the tuple space: the forward
state, the backward value, and the integrand of each backward coordinate. -/
abbrev TupleCoord : Type _ :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × WithLp 2 (EuclideanSpace ℝ (Fin m) ×
    PiLp 2 (fun _ : Fin m => WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))))

end TupleCoord

/-! ### The coupling matrix in coordinates -/

section Coupling

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  (G : Matrix (Fin m) (Fin n) ℝ)

/-- `(G x)_k = ∑ₐ G_{ka} x_a`. -/
theorem GX_apply (x : EuclideanSpace ℝ (Fin n)) (k : Fin m) : GX G x k = ∑ a, G k a * x a :=
  rfl

/-- `|G x|² = ∑ₖ (G x)_k²`. -/
theorem norm_GX_sq (x : EuclideanSpace ℝ (Fin n)) :
    ‖GX G x‖ ^ 2 = ∑ k, (∑ a, G k a * x a) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [GX_apply, Real.norm_eq_abs, sq_abs]

/-- `(Gᵀ y)_a = ∑ₖ G_{ka} y_k`. -/
theorem adjoint_GX_apply (y : EuclideanSpace ℝ (Fin m)) (a : Fin n) :
    ContinuousLinearMap.adjoint (GX G) y a = ∑ k, G k a * y k := by
  rw [adjoint_GX, GX_apply]
  rfl

/-- The rows of `G σ` are `(G σ)_{k·} = ∑ₐ G_{ka} σ_{a·}`. -/
theorem rowsEquiv_GZ (σ : EuclideanSpace ℝ (Fin n × Fin d)) (k : Fin m) :
    rowsEquiv (Fin m) (Fin d) (GZ G σ) k = ∑ a, G k a • rowsEquiv (Fin n) (Fin d) σ a := by
  refine PiLp.ext fun j => ?_
  rw [rowsEquiv_apply, ← toLp_ofLp 2 σ, GZ_toLp_apply]
  simp [mulVec, dotProduct]

/-- The coordinates of `G h ∈ L²(ν; ℝᵐ)` are `(G h)_k = ∑ₐ G_{ka} h_a`. -/
theorem lpCoord_GU (h : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (k : Fin m) :
    lpCoord ν k (GU G ν h) = ∑ a, G k a • lpCoord ν a h := by
  ext1
  have hs : ∀ᵐ e ∂ν, ∀ a, (G k a • lpCoord ν a h) e = G k a * h e a := by
    rw [ae_all_iff]
    intro a
    filter_upwards [Lp.coeFn_smul (G k a) (lpCoord ν a h), coeFn_lpCoord a h] with e h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [coeFn_lpCoord k (GU G ν h), coeFn_GU G ν h,
    Lp.coeFn_fun_finsetSum Finset.univ fun a => G k a • lpCoord ν a h, hs] with e h1 h2 h3 h4
  rw [h1, h3, h2, GX_apply]
  exact Finset.sum_congr rfl fun a _ => (h4 a).symm

/-- **The coupling matrix acts coordinatewise on the integrands**: the integrand of the backward
coordinate `k` of `(G σ, G h)` is `∑ₐ G_{ka} (σ_{a·}, h_a)`. -/
theorem integrandCoordEquiv_G (σ : EuclideanSpace ℝ (Fin n × Fin d))
    (h : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (k : Fin m) :
    integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (GZ G σ, GU G ν h)) k
      = ∑ a, G k a • integrandCoordEquiv ν (Fin n) (Fin d) (toLp 2 (σ, h)) a := by
  simp only [integrandCoordEquiv_apply, WithLp.toLp_fst, WithLp.toLp_snd, rowsEquiv_GZ,
    lpCoord_GU, ← WithLp.toLp_smul, ← WithLp.toLp_sum, Prod.smul_mk]
  congr 1
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

end Coupling

/-! ### Assumption 2.5 in coordinates -/

section Pairing

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (n m d : ℕ)

/-- The channel differences on the channels of the tuple space: `ℝⁿ`, `ℝᵐ`, `ℝ^{n×d}`,
`ℝ^{m×d}`, `L²(ν; ℝⁿ)` and `L²(ν; ℝᵐ)`. -/
abbrev ChannelDiffH : Type _ :=
  ChannelDiff (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin n × Fin d)) (EuclideanSpace ℝ (Fin m × Fin d))
    (Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (Lp (EuclideanSpace ℝ (Fin m)) 2 ν)

variable {ν n m d}

/-- The forward integrand `(δσ_{a·}, δh_a) ∈ ℝᵈ ⊕₂ L²(ν)` of the forward coordinate `a`. -/
noncomputable def fwdIntegrandCoord (c : ChannelDiffH ν n m d) (a : Fin n) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin n) (Fin d) (toLp 2 (c.δσ, c.δh)) a

/-- The backward integrand `(δZ_{k·}, δU_k) ∈ ℝᵈ ⊕₂ L²(ν)` of the backward coordinate `k`. -/
noncomputable def bwdIntegrandCoord (c : ChannelDiffH ν n m d) (k : Fin m) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (c.δZ, c.δU)) k

/-- The integrand energy is the sum of the energies of the coordinates:
`|z|²_F + ‖u‖²_{L²(ν)} = ∑ₖ ‖(z_{k·}, u_k)‖²`. -/
theorem norm_sq_add_norm_sq_eq_sum (z : EuclideanSpace ℝ (Fin m × Fin d))
    (u : Lp (EuclideanSpace ℝ (Fin m)) 2 ν) :
    ‖z‖ ^ 2 + ‖u‖ ^ 2
      = ∑ k, ‖integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (z, u)) k‖ ^ 2 := by
  rw [← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  rfl

variable (G : Matrix (Fin m) (Fin n) ℝ)

/-- **The interior pairing of Assumption 2.5 in coordinates**: with `s_a = (δσ_{a·}, δh_a)` and
`z_k = (δZ_{k·}, δU_k)` the integrands of the coordinates,
`⟨δb, GᵀδY⟩ + ⟨δσ, GᵀδZ⟩ + ⟨−δf, GδX⟩ + ⟨δh, GᵀδU⟩`
`  = ∑ₖ ((Gδb)_k δY_k + ⟪∑ₐ G_{ka} s_a, z_k⟫ − δf_k (GδX)_k)`,
the sum over the backward coordinates `k` of the scalar monotone combination of the backward
coordinate `k` with the `k`-th coordinate of the `G`-mixed forward data. -/
theorem interiorPairing_eq_sum_coord (c : ChannelDiffH ν n m d) :
    interiorPairing (GX G) (GZ G) (GU G ν) c
      = ∑ k, ((∑ a, G k a * c.δb a) * c.δY k
          + ⟪∑ a, G k a • fwdIntegrandCoord c a, bwdIntegrandCoord c k⟫_ℝ
          - c.δf k * ∑ a, G k a * c.δX a) := by
  have h1 : ⟪c.δb, ContinuousLinearMap.adjoint (GX G) c.δY⟫_ℝ
      = ∑ k, (∑ a, G k a * c.δb a) * c.δY k := by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    simp only [GX_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h3 : ⟪-c.δf, GX G c.δX⟫_ℝ = -∑ k, c.δf k * ∑ a, G k a * c.δX a := by
    rw [inner_neg_left, PiLp.inner_apply]
    simp only [GX_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h24 : ⟪c.δσ, ContinuousLinearMap.adjoint (GZ G) c.δZ⟫_ℝ
      + ⟪c.δh, ContinuousLinearMap.adjoint (GU G ν) c.δU⟫_ℝ
      = ∑ k, ⟪∑ a, G k a • fwdIntegrandCoord c a, bwdIntegrandCoord c k⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    have hp : ⟪GZ G c.δσ, c.δZ⟫_ℝ + ⟪GU G ν c.δh, c.δU⟫_ℝ
        = ⟪(toLp 2 (GZ G c.δσ, GU G ν c.δh) : WithLp 2 _), toLp 2 (c.δZ, c.δU)⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
    rw [hp, ← LinearIsometryEquiv.inner_map_map (integrandCoordEquiv ν (Fin m) (Fin d)),
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [integrandCoordEquiv_G]; rfl
  unfold interiorPairing
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← h1, ← h24, h3]
  ring

/-- **The dissipation of Assumption 2.5 in coordinates**: with `z_k = (δZ_{k·}, δU_k)` the
backward integrands,
`−β₁ (|GᵀδY|² + |GᵀδZ|² + ‖GᵀδU‖²) − β₂ |GδX|²`
`  = −β₂ ∑ₖ (GδX)_k² − β₁ (∑ₐ (GᵀδY)_a² + ∑ₐ ‖∑ₖ G_{ka} z_k‖²)`. -/
theorem dissipation_eq_sum_coord (β₁ β₂ : ℝ) (c : ChannelDiffH ν n m d) :
    dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ c
      = -(β₂ * ∑ k, (∑ a, G k a * c.δX a) ^ 2)
        - β₁ * (∑ a, (∑ k, G k a * c.δY k) ^ 2
          + ∑ a, ‖∑ k, G k a • bwdIntegrandCoord c k‖ ^ 2) := by
  have hY : ‖ContinuousLinearMap.adjoint (GX G) c.δY‖ ^ 2 = ∑ a, (∑ k, G k a * c.δY k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [adjoint_GX_apply, Real.norm_eq_abs, sq_abs]
  have hZU : ‖ContinuousLinearMap.adjoint (GZ G) c.δZ‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (GU G ν) c.δU‖ ^ 2
      = ∑ a, ‖∑ k, G k a • bwdIntegrandCoord c k‖ ^ 2 := by
    rw [adjoint_GZ, adjoint_GU, norm_sq_add_norm_sq_eq_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [integrandCoordEquiv_G]; rfl
  unfold dissipation
  rw [hY, norm_GX_sq, ← hZU]
  ring

end Pairing

end Dissertation.Aposteriori
