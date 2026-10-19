/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.TupleCoords
import Dissertation.CoupledFBSDEJ.HGridVector

/-!
# The Brownian and jump energies of the vector model in coordinates

The integrand of the backward coordinate `k` of a point `(z, u)` of `ℝ^{ι×κ} ⊕₂ L²(ν; ℝ^ι)` is the
pair `(z_{k·}, u_k)` of the `k`-th row of `z` and the `k`-th coordinate of `u`
(`integrandCoordEquiv`). The first components of the coordinates carry the Frobenius norm of `z`
and the second components the norm of `u`:

`∑ₖ |z_{k·}|² = |z|²_F`,   `∑ₖ ‖u_k‖²_{L²(ν)} = ‖u‖²_{L²(ν; ℝ^ι)}`.

So when the backward integrands of two vector tuples with integrands in `ℝᵈ ⊕₂ L²(ν)` are the
coordinates of random `Z ∈ ℝ^{m×d}` and `U ∈ L²(ν; ℝᵐ)`, the Brownian and jump energies of the
vector model, the `Apost.eδZ` and `Apost.eδU` fields of its a-posteriori record, are `E|δZᵢ|²_F` and
`E‖δUᵢ‖²_{L²(ν; ℝᵐ)}`.

## Main statements

* `sum_norm_integrandCoord_fst_sq`, `sum_norm_integrandCoord_snd_sq` — the norms of the
  components of the coordinates.
* `HVecTuple.eZ_eq_integral_of_coords`, `HVecTuple.eU_eq_integral_of_coords` — the Brownian and
  jump energies of vector tuples whose backward integrands are coordinates.
-/

open MeasureTheory WithLp Dissertation.CoupledFBSDEJ

namespace Dissertation.Aposteriori

section Components

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The first components of the coordinates of `(z, u)` carry the Frobenius norm of `z`:
`∑ₖ |z_{k·}|² = |z|²_F`. -/
theorem sum_norm_integrandCoord_fst_sq
    (w : WithLp 2 (EuclideanSpace ℝ (ι × κ) × Lp (EuclideanSpace ℝ ι) 2 ν)) :
    ∑ k, ‖(integrandCoordEquiv ν ι κ w k).fst‖ ^ 2 = ‖w.fst‖ ^ 2 := by
  simp only [integrandCoordEquiv_apply, WithLp.toLp_fst]
  rw [← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map]

/-- The second components of the coordinates of `(z, u)` carry the norm of `u`:
`∑ₖ ‖u_k‖²_{L²(ν)} = ‖u‖²_{L²(ν; ℝ^ι)}`. -/
theorem sum_norm_integrandCoord_snd_sq
    (w : WithLp 2 (EuclideanSpace ℝ (ι × κ) × Lp (EuclideanSpace ℝ ι) 2 ν)) :
    ∑ k, ‖(integrandCoordEquiv ν ι κ w k).snd‖ ^ 2 = ‖w.snd‖ ^ 2 := by
  simp only [integrandCoordEquiv_apply, WithLp.toLp_snd]
  exact (norm_sq_eq_sum_norm_lpCoord_sq _).symm

end Components

end Dissertation.Aposteriori

namespace Dissertation.CoupledFBSDEJ.HVecTuple

open Dissertation.Aposteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {E : Type*} [MeasurableSpace E]
  {ν : Measure E} {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ Θπ : HVecTuple D n m)

/-- The difference of two coordinates of points of `ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` is the coordinate of
the difference. -/
theorem integrandCoord_sub (z z' : EuclideanSpace ℝ (Fin m × Fin d))
    (u u' : Lp (EuclideanSpace ℝ (Fin m)) 2 ν) (c : Fin m) :
    integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (z, u)) c
        - integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (z', u')) c
      = integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (z - z', u - u')) c := by
  rw [← PiLp.sub_apply, ← map_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk]

variable {Θ Θπ}

/-- When the backward integrands of two vector tuples are the coordinates `(Z_{c·}, U_c)` of
random `Z ∈ ℝ^{m×d}` and `U ∈ L²(ν; ℝᵐ)`, the Brownian energy is `E|δZᵢ|²_F`. -/
theorem eZ_eq_integral_of_coords {Z Z' : Fin N → Ω → EuclideanSpace ℝ (Fin m × Fin d)}
    {U U' : Fin N → Ω → Lp (EuclideanSpace ℝ (Fin m)) 2 ν}
    (hΘ : ∀ c i ω, (Θ.bwd c).Z i ω
      = integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (Z i ω, U i ω)) c)
    (hΘπ : ∀ c i ω, (Θπ.bwd c).Z i ω
      = integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (Z' i ω, U' i ω)) c)
    (i : Fin N) : Θ.eZ Θπ i = ∫ ω, ‖Z i ω - Z' i ω‖ ^ 2 ∂μ := by
  have hint : ∀ c, Integrable
      (fun ω => ‖((Θ.bwd c).Z i ω - (Θπ.bwd c).Z i ω).fst‖ ^ 2) μ := fun c => by
    have h := ((Θ.bwd c).memLp_Z i).sub ((Θπ.bwd c).memLp_Z i)
    have h1 := (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).comp_memLp' h
    exact (memLp_two_iff_integrable_sq_norm h1.1).mp h1
  unfold eZ
  rw [← integral_finsetSum Finset.univ fun c _ => hint c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [hΘ, hΘπ, integrandCoord_sub]
  exact sum_norm_integrandCoord_fst_sq _

/-- When the backward integrands of two vector tuples are the coordinates `(Z_{c·}, U_c)` of
random `Z ∈ ℝ^{m×d}` and `U ∈ L²(ν; ℝᵐ)`, the jump energy is `E‖δUᵢ‖²_{L²(ν; ℝᵐ)}`. -/
theorem eU_eq_integral_of_coords {Z Z' : Fin N → Ω → EuclideanSpace ℝ (Fin m × Fin d)}
    {U U' : Fin N → Ω → Lp (EuclideanSpace ℝ (Fin m)) 2 ν}
    (hΘ : ∀ c i ω, (Θ.bwd c).Z i ω
      = integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (Z i ω, U i ω)) c)
    (hΘπ : ∀ c i ω, (Θπ.bwd c).Z i ω
      = integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (Z' i ω, U' i ω)) c)
    (i : Fin N) : Θ.eU Θπ i = ∫ ω, ‖U i ω - U' i ω‖ ^ 2 ∂μ := by
  have hint : ∀ c, Integrable
      (fun ω => ‖((Θ.bwd c).Z i ω - (Θπ.bwd c).Z i ω).snd‖ ^ 2) μ := fun c => by
    have h := ((Θ.bwd c).memLp_Z i).sub ((Θπ.bwd c).memLp_Z i)
    have h1 := (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).comp_memLp' h
    exact (memLp_two_iff_integrable_sq_norm h1.1).mp h1
  unfold eU
  rw [← integral_finsetSum Finset.univ fun c _ => hint c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [hΘ, hΘπ, integrandCoord_sub]
  exact sum_norm_integrandCoord_snd_sq _

end Dissertation.CoupledFBSDEJ.HVecTuple
