/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridCoefficients

/-!
# The residuals of a grid tuple as second moments of paths

Let `Iᵢ` be the `L²` increment steps of the drivers of a discrete scheme with `H`-valued
integrands. For a grid tuple `(X, Y, Z, M)` with the coefficient values `(b, s, f, g)` along it,
the squared `L²` norms of its residuals are the second moments of explicit paths:

`E|rˣ₀|² = E|X̂₀ − X₀|²`,   `E|rʸ_T|² = E|Y_N − g|²`,

`E|Cˣᵢ|² = E|X_{i+1} − X₀ − ∑_{j ≤ i} (τ bⱼ + Iⱼ sⱼ)|²`,

`E|Cʸᵢ|² = E|Y_{i+1} − Y₀ + ∑_{j ≤ i} (τ fⱼ − Iⱼ Zⱼ) − M_{i+1}|²`,

the increments entering through `ℱⱼ₊₁`-measurable representatives, and `M₀ = 0` almost surely.
The increment of an integrand is also given as a function of the integrand alone
(`HGridDrivers.incr`), the representative of `Iᵢ U` when `U` is square integrable and
`ℱᵢ`-measurable.

## Main definitions

* `HGridDrivers.incr` — the increment `Iᵢ U` of an integrand, as a function.

## Main statements

* `norm_sq_eq_integral_of_coeFn` — the squared `L²` norm is the second moment of a representative.
* `coeFn_cum_of_ae_eq` — cumulative sums of `L²` elements and of their representatives.
* `HGridTuple.norm_rX0_sq_eq`, `HGridTuple.norm_rYT_sq_eq`, `HGridTuple.norm_CX_sq_eq`,
  `HGridTuple.norm_CY_sq_eq` — the residuals as second moments of paths.
* `HGridTuple.norm_dM_sq` — the martingale error energy as a second moment.
-/

open MeasureTheory ProbabilityTheory Filter APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The increment of an integrand as a function -/

open Classical in
/-- The increment `Iᵢ U` of an integrand `U` at the node `i`, as a function: an
`ℱᵢ₊₁`-measurable representative of the increment when `U` is square integrable and
`ℱᵢ`-measurable, and `0` otherwise. -/
noncomputable def HGridDrivers.incr (D : HGridDrivers μ N H) (i : Fin N) (U : Ω → H) : Ω → ℝ :=
  if h : MemLp U 2 μ ∧ StronglyMeasurable[D.ℱ i.castSucc] U then
    (D.step i).incrFun (toLpMeas _ h.1 h.2) else 0

theorem HGridDrivers.incr_eq (D : HGridDrivers μ N H) (i : Fin N) {U : Ω → H}
    (hU : MemLp U 2 μ) (hUm : StronglyMeasurable[D.ℱ i.castSucc] U) :
    D.incr i U = (D.step i).incrFun (toLpMeas _ hU hUm) :=
  dif_pos ⟨hU, hUm⟩

/-! ### Squared `L²` norms as integrals -/

section Norms

/-- The squared `L²` norm of an element with a given representative is the second moment of the
representative. -/
theorem norm_sq_eq_integral_of_coeFn {F : Lp ℝ 2 μ} {f : Ω → ℝ} (h : (F : Ω → ℝ) =ᵐ[μ] f) :
    ‖F‖ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The cumulative sums of `L²` elements are represented by the cumulative sums of
representatives. -/
theorem coeFn_cum_of_ae_eq {F : Fin N → Lp ℝ 2 μ} {f : Fin N → Ω → ℝ}
    (h : ∀ j, (F j : Ω → ℝ) =ᵐ[μ] f j) (k : Fin (N + 1)) :
    ((cum F k : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω => cum (fun j => f j ω) k := by
  induction k using Fin.induction with
  | zero =>
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω h0
    rw [cum_zero, h0, cum_zero, Pi.zero_apply]
  | succ i ih =>
    filter_upwards [Lp.coeFn_add (cum F i.castSucc) (F i), ih, h i] with ω h1 h2 h3
    rw [cum_succ, h1, Pi.add_apply, h2, h3, cum_succ]

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} (Θ Θπ : HGridTuple D)

/-- `‖δMᵢ‖² = E|Mᵢ − M'ᵢ|²`. -/
theorem norm_dM_sq (i : Fin (N + 1)) :
    ‖Θ.dM Θπ i‖ ^ 2 = ∫ ω, (Θ.M i ω - Θπ.M i ω) ^ 2 ∂μ := by
  unfold dM Mv
  rw [← MemLp.toLp_sub (Θ.memLp_M i) (Θπ.memLp_M i), norm_toLp_sq]
  rfl

/-- The terminal residual: `E|rʸ_T|² = E|Y_N − g|²`. -/
theorem norm_rYT_sq_eq : ‖Θ.rYT‖ ^ 2 = ∫ ω, (Θ.Y (Fin.last N) ω - Θ.g ω) ^ 2 ∂μ := by
  unfold rYT Yv gv
  rw [← MemLp.toLp_sub (Θ.memLp_Y _) Θ.memLp_g, norm_toLp_sq]
  rfl

/-- The initial residual: `E|rˣ₀|² = E|X̂₀ − X₀|²`. -/
theorem norm_rX0_sq_eq : ‖Θ.rX0 Θπ‖ ^ 2 = ∫ ω, (Θ.X 0 ω - Θπ.X 0 ω) ^ 2 ∂μ :=
  Θ.norm_dX_sq Θπ 0

/-- **The cumulative forward residual as a path**:
`E|Cˣᵢ|² = E|X_{i+1} − X₀ − ∑_{j ≤ i} (τ bⱼ + Iⱼ sⱼ)|²`. -/
theorem norm_CX_sq_eq (i : Fin N) :
    ‖Θ.CX i‖ ^ 2 = ∫ ω, (Θ.X i.succ ω - Θ.X 0 ω
      - cum (fun j => D.τ * Θ.b j ω + (D.step j).incrFun (Θ.sv j) ω) i.succ) ^ 2 ∂μ := by
  have hρ : ∀ j, (Θ.ρX j : Ω → ℝ) =ᵐ[μ] fun ω => Θ.X j.succ ω - Θ.X j.castSucc ω
      - (D.τ * Θ.b j ω + (D.step j).incrFun (Θ.sv j) ω) := fun j => by
    change ((Θ.Xv j.succ - Θ.Xv j.castSucc - D.τ • Θ.bv j - Θ.sIncr j : Lp ℝ 2 μ) : Ω → ℝ)
      =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub (Θ.Xv j.succ - Θ.Xv j.castSucc - D.τ • Θ.bv j) (Θ.sIncr j),
      Lp.coeFn_sub (Θ.Xv j.succ - Θ.Xv j.castSucc) (D.τ • Θ.bv j),
      Lp.coeFn_sub (Θ.Xv j.succ) (Θ.Xv j.castSucc), Lp.coeFn_smul D.τ (Θ.bv j),
      (Θ.memLp_X j.succ).coeFn_toLp, (Θ.memLp_X j.castSucc).coeFn_toLp,
      (Θ.memLp_b j).coeFn_toLp, (D.step j).coeFn_I_ae_eq_incrFun (Θ.sv j)]
      with ω h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul]
    simp only [Xv, bv, sIncr] at h5 h6 h7 h8 ⊢
    rw [h5, h6, h7, h8]
    ring
  refine norm_sq_eq_integral_of_coeFn
    ((coeFn_cum_of_ae_eq hρ i.succ).trans (Eventually.of_forall fun ω => ?_))
  simp only
  rw [cum_sub (fun j => Θ.X j.succ ω - Θ.X j.castSucc ω), cum_telescope (fun k => Θ.X k ω)]

/-- **The cumulative backward residual as a path**:
`E|Cʸᵢ|² = E|Y_{i+1} − Y₀ + ∑_{j ≤ i} (τ fⱼ − Iⱼ Zⱼ) − M_{i+1}|²`. -/
theorem norm_CY_sq_eq (i : Fin N) :
    ‖Θ.CY i‖ ^ 2 = ∫ ω, (Θ.Y i.succ ω - Θ.Y 0 ω
      + cum (fun j => D.τ * Θ.f j ω - (D.step j).incrFun (Θ.Zv j) ω) i.succ
      - Θ.M i.succ ω) ^ 2 ∂μ := by
  have hρ : ∀ j, (Θ.ρY j : Ω → ℝ) =ᵐ[μ] fun ω => (Θ.Y j.succ ω - Θ.Y j.castSucc ω)
      + (D.τ * Θ.f j ω - (D.step j).incrFun (Θ.Zv j) ω)
      - (Θ.M j.succ ω - Θ.M j.castSucc ω) := fun j => by
    change ((Θ.Yv j.succ - Θ.Yv j.castSucc + D.τ • Θ.fv j - Θ.zIncr j - Θ.dMv j : Lp ℝ 2 μ)
      : Ω → ℝ) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub (Θ.Yv j.succ - Θ.Yv j.castSucc + D.τ • Θ.fv j - Θ.zIncr j)
        (Θ.dMv j),
      Lp.coeFn_sub (Θ.Yv j.succ - Θ.Yv j.castSucc + D.τ • Θ.fv j) (Θ.zIncr j),
      Lp.coeFn_add (Θ.Yv j.succ - Θ.Yv j.castSucc) (D.τ • Θ.fv j),
      Lp.coeFn_sub (Θ.Yv j.succ) (Θ.Yv j.castSucc), Lp.coeFn_smul D.τ (Θ.fv j),
      Lp.coeFn_sub (Θ.Mv j.succ) (Θ.Mv j.castSucc),
      (Θ.memLp_Y j.succ).coeFn_toLp, (Θ.memLp_Y j.castSucc).coeFn_toLp,
      (Θ.memLp_f j).coeFn_toLp, (D.step j).coeFn_I_ae_eq_incrFun (Θ.Zv j),
      (Θ.memLp_M j.succ).coeFn_toLp, (Θ.memLp_M j.castSucc).coeFn_toLp]
      with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.sub_apply, h5,
      Pi.smul_apply, smul_eq_mul]
    simp only [dMv] at h6 ⊢
    rw [h6, Pi.sub_apply]
    simp only [Yv, fv, zIncr, Mv] at h7 h8 h9 h10 h11 h12 ⊢
    rw [h7, h8, h9, h10, h11, h12]
    ring
  refine norm_sq_eq_integral_of_coeFn ((coeFn_cum_of_ae_eq hρ i.succ).trans ?_)
  filter_upwards [Θ.M_zero] with ω h0
  rw [cum_sub (fun j => (Θ.Y j.succ ω - Θ.Y j.castSucc ω)
      + (D.τ * Θ.f j ω - (D.step j).incrFun (Θ.Zv j) ω)),
    cum_add (fun j => Θ.Y j.succ ω - Θ.Y j.castSucc ω), cum_telescope (fun k => Θ.Y k ω),
    cum_telescope (fun k => Θ.M k ω), h0, Pi.zero_apply, sub_zero]

end HGridTuple

end Norms

end APosteriori.CoupledFBSDEJ
