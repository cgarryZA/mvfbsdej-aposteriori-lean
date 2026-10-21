/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridStability
import APosteriori.CoupledFBSDEJ.HGridEfficiency

/-!
# Coefficient-perturbation stability with Hilbert-valued integrands: the mixed energy identity

Let the integrands take values in a real inner product space `H`, with an `L²` increment step
`Iᵢ` at each node. A perturbed grid tuple solves the Euler scheme up to square-integrable adapted
defects: `χᵢ` in the drift, the `H`-valued `γᵢ` in the forward integrand, `φᵢ` in the driver, and
`ζ` at the terminal node. For the difference `δ = Θ − Θ'` of an exact solution and a perturbed
tuple, the discrete product rule, the polarised isometry `⟪Iᵢ U, Iᵢ V⟫ = τ E⟪U, V⟫` and the
orthogonality of the increments and of the martingale increments to the node σ-algebra give the
one-step identity
`⟨δXᵢ₊₁, δYᵢ₊₁⟩ − ⟨δXᵢ, δYᵢ⟩ = τ Bᵢ − τ Πᵢ + Rᵢ`
with the monotone combination `Bᵢ = ⟨δbᵢ, δYᵢ⟩ + E⟪δsᵢ, δZᵢ⟫ − ⟨δfᵢ, δXᵢ⟩`, the perturbation
pairing `Πᵢ = ⟨χᵢ, δYᵢ⟩ + E⟪γᵢ, δZᵢ⟫ + ⟨φᵢ, δXᵢ⟩` and the remainder
`Rᵢ = −τ² ⟨δbᵢ − χᵢ, δfᵢ + φᵢ⟩`; this is the scalar model with unit coupling. Summing over the
grid gives `⟨δX_N, δY_N⟩ − ⟨δX₀, δY₀⟩ = ∑ᵢ (τ Bᵢ − τ Πᵢ + Rᵢ)`, and Young's inequality bounds the
perturbation pairing by `|Πᵢ| ≤ ε (‖δXᵢ‖² + ‖δYᵢ‖² + E‖δZᵢ‖²) + (4ε)⁻¹ (‖χᵢ‖² + E‖γᵢ‖² + ‖φᵢ‖²)`.
The integrand energy `E‖δZᵢ‖²` takes the place of the Brownian and jump energies together.

## Main definitions

* `HPerturbation` — the perturbation data, with `H`-valued integrand defects.
* `HPerturbation.χv`, `HPerturbation.φv`, `HPerturbation.ζv`, `HPerturbation.γv`,
  `HPerturbation.γIncr` — the defects in `L²` and the increments of the integrand defects.
* `HPerturbation.eγ`, `HPerturbation.node` — the energy of the integrand defects and the per-node
  perturbation energy.
* `HGridDrivers.IsPast` — the `ℱᵢ`-measurable elements of `L²`.
* `HGridTuple.IsPerturbedScheme` — the perturbed Euler scheme.
* `HGridTuple.Bmono`, `HGridTuple.Ppert`, `HGridTuple.Rrem` — the monotone combination, the
  perturbation pairing and the remainder of the one-step identity.
* `HGridTuple.pairZ`, `HGridTuple.pairγ` — the integrand pairings.
* `HGridTuple.errNode` — the per-node error energy.

## Main statements

* `HGridDrivers.IsPast.inner_I`, `HGridDrivers.IsPast.inner_dMv` — the past is orthogonal to the
  node increments and to the martingale increments.
* `HGridTuple.mixed_energy_step` — the one-step mixed energy identity.
* `HGridTuple.mixed_energy_sum` — its sum over the grid.
* `HGridTuple.abs_Ppert_le`, `HGridTuple.abs_Rrem_le_raw` — the bounds on the perturbation
  pairing and the remainder.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

variable (D : HGridDrivers μ N H) in
/-- Square-integrable adapted perturbation data with `H`-valued integrand defects: the per-step
drift and integrand defects `χᵢ, γᵢ`, the per-step driver defects `φᵢ`, and the terminal defect
`ζ`. -/
structure HPerturbation where
  /-- The drift defects. -/
  χ : Fin N → Ω → ℝ
  /-- The forward-integrand defects. -/
  γ : Fin N → Ω → H
  /-- The driver defects. -/
  φ : Fin N → Ω → ℝ
  /-- The terminal defect. -/
  ζ : Ω → ℝ
  memLp_χ : ∀ i, MemLp (χ i) 2 μ
  adapted_χ : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (χ i)
  memLp_γ : ∀ i, MemLp (γ i) 2 μ
  adapted_γ : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (γ i)
  memLp_φ : ∀ i, MemLp (φ i) 2 μ
  adapted_φ : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (φ i)
  memLp_ζ : MemLp ζ 2 μ
  adapted_ζ : StronglyMeasurable[D.ℱ (Fin.last N)] ζ

namespace HPerturbation
open APosteriori

variable {D : HGridDrivers μ N H} (pert : HPerturbation D)

/-- The drift defects in `L²`. -/
noncomputable def χv (i : Fin N) : Lp ℝ 2 μ := (pert.memLp_χ i).toLp _

/-- The driver defects in `L²`. -/
noncomputable def φv (i : Fin N) : Lp ℝ 2 μ := (pert.memLp_φ i).toLp _

/-- The terminal defect in `L²`. -/
noncomputable def ζv : Lp ℝ 2 μ := pert.memLp_ζ.toLp _

/-- The integrand defects as square-integrable `ℱᵢ`-measurable integrands. -/
noncomputable def γv (i : Fin N) : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ :=
  toLpMeas _ (pert.memLp_γ i) (pert.adapted_γ i)

/-- The increment `Iᵢ γᵢ` of the integrand defects. -/
noncomputable def γIncr (i : Fin N) : Lp ℝ 2 μ := (D.step i).I (pert.γv i)

/-- The energy `E‖γᵢ‖²` of the integrand defects. -/
noncomputable def eγ (i : Fin N) : ℝ := ∫ ω, ‖pert.γ i ω‖ ^ 2 ∂μ

/-- The per-node perturbation energy `‖χᵢ‖² + E‖γᵢ‖² + ‖φᵢ‖²`. -/
noncomputable def node (i : Fin N) : ℝ := ‖pert.χv i‖ ^ 2 + pert.eγ i + ‖pert.φv i‖ ^ 2

/-- The energy of the increment of the integrand defects: `‖Iᵢ γᵢ‖² = τ E‖γᵢ‖²`. -/
theorem norm_γIncr_sq (i : Fin N) : ‖pert.γIncr i‖ ^ 2 = D.τ * pert.eγ i :=
  (D.step i).norm_I_toLpMeas_sq _ _

theorem eγ_nonneg (i : Fin N) : 0 ≤ pert.eγ i := integral_nonneg fun _ => sq_nonneg _

end HPerturbation

/-! ### The past: `ℱᵢ`-measurable elements of `L²` -/

namespace HGridDrivers
open APosteriori

variable (D : HGridDrivers μ N H) in
/-- An element of `L²` with an `ℱᵢ`-measurable representative. -/
def IsPast (i : Fin N) (x : Lp ℝ 2 μ) : Prop :=
  ∃ (A : Ω → ℝ) (hA : MemLp A 2 μ), StronglyMeasurable[D.ℱ i.castSucc] A ∧ x = hA.toLp A

namespace IsPast
open APosteriori

variable {D : HGridDrivers μ N H} {i : Fin N} {x y : Lp ℝ 2 μ}

theorem add (hx : D.IsPast i x) (hy : D.IsPast i y) : D.IsPast i (x + y) := by
  obtain ⟨A, hA, hAm, rfl⟩ := hx
  obtain ⟨B, hB, hBm, rfl⟩ := hy
  exact ⟨A + B, hA.add hB, hAm.add hBm, (hA.toLp_add hB).symm⟩

theorem sub (hx : D.IsPast i x) (hy : D.IsPast i y) : D.IsPast i (x - y) := by
  obtain ⟨A, hA, hAm, rfl⟩ := hx
  obtain ⟨B, hB, hBm, rfl⟩ := hy
  exact ⟨A - B, hA.sub hB, hAm.sub hBm, (hA.toLp_sub hB).symm⟩

theorem smul (c : ℝ) (hx : D.IsPast i x) : D.IsPast i (c • x) := by
  obtain ⟨A, hA, hAm, rfl⟩ := hx
  exact ⟨c • A, hA.const_smul c, hAm.const_smul c, (hA.toLp_const_smul c).symm⟩

/-- The past is orthogonal to the node increments. -/
theorem inner_I (hx : D.IsPast i x) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ) :
    inner ℝ x ((D.step i).I U) = 0 := by
  obtain ⟨A, hA, hAm, rfl⟩ := hx
  exact (D.step i).inner_toLp_I_eq_zero U hA hAm

/-- The past is orthogonal to the martingale increments. -/
theorem inner_dMv [IsProbabilityMeasure μ] (hx : D.IsPast i x) (Θ : HGridTuple D) :
    inner ℝ x (Θ.dMv i) = 0 := by
  obtain ⟨A, hA, hAm, rfl⟩ := hx
  exact Θ.isNodeMartingaleDifference_dMv.orth i hA hAm

end IsPast

end HGridDrivers

namespace HPerturbation
open APosteriori

variable {D : HGridDrivers μ N H} (pert : HPerturbation D)

theorem isPast_χv (i : Fin N) : D.IsPast i (pert.χv i) :=
  ⟨_, pert.memLp_χ i, pert.adapted_χ i, rfl⟩

theorem isPast_φv (i : Fin N) : D.IsPast i (pert.φv i) :=
  ⟨_, pert.memLp_φ i, pert.adapted_φ i, rfl⟩

end HPerturbation

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} (Θ Θ' : HGridTuple D) (pert : HPerturbation D)

theorem isPast_Xv (i : Fin N) : D.IsPast i (Θ.Xv i.castSucc) :=
  ⟨_, Θ.memLp_X _, Θ.adapted_X _, rfl⟩

theorem isPast_Yv (i : Fin N) : D.IsPast i (Θ.Yv i.castSucc) :=
  ⟨_, Θ.memLp_Y _, Θ.adapted_Y _, rfl⟩

theorem isPast_bv (i : Fin N) : D.IsPast i (Θ.bv i) := ⟨_, Θ.memLp_b i, Θ.adapted_b i, rfl⟩

theorem isPast_fv (i : Fin N) : D.IsPast i (Θ.fv i) := ⟨_, Θ.memLp_f i, Θ.adapted_f i, rfl⟩

theorem isPast_dX (i : Fin N) : D.IsPast i (Θ.dX Θ' i.castSucc) :=
  (Θ.isPast_Xv i).sub (Θ'.isPast_Xv i)

theorem isPast_dY (i : Fin N) : D.IsPast i (Θ.dY Θ' i.castSucc) :=
  (Θ.isPast_Yv i).sub (Θ'.isPast_Yv i)

theorem isPast_db (i : Fin N) : D.IsPast i (Θ.db Θ' i) := (Θ.isPast_bv i).sub (Θ'.isPast_bv i)

theorem isPast_df (i : Fin N) : D.IsPast i (Θ.df Θ' i) := (Θ.isPast_fv i).sub (Θ'.isPast_fv i)

/-- The martingale increments are orthogonal to the node increments. -/
theorem inner_I_dMv (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ) :
    inner ℝ ((D.step i).I U) (Θ.dMv i) = 0 :=
  Θ.M_orth i U

theorem inner_I_ddM (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ) :
    inner ℝ ((D.step i).I U) (Θ.ddM Θ' i) = 0 := by
  rw [ddM, inner_sub_right, Θ.inner_I_dMv i U, Θ'.inner_I_dMv i U, sub_zero]

/-! ### The perturbed scheme -/

/-- The tuple solves the Euler scheme perturbed by the given defects, the increments entering
through `ℱᵢ₊₁`-measurable representatives of `Iᵢ (sᵢ + γᵢ)` and `Iᵢ Zᵢ`. -/
structure IsPerturbedScheme : Prop where
  forward : ∀ i, Θ'.X i.succ =ᵐ[μ] fun ω => Θ'.X i.castSucc ω + D.τ * (Θ'.b i ω + pert.χ i ω)
    + (D.step i).incrFun (Θ'.sv i + pert.γv i) ω
  backward : ∀ i, Θ'.Y i.succ =ᵐ[μ] fun ω => Θ'.Y i.castSucc ω - D.τ * (Θ'.f i ω - pert.φ i ω)
    + (D.step i).incrFun (Θ'.Zv i) ω + (Θ'.M i.succ ω - Θ'.M i.castSucc ω)
  terminal : Θ'.Y (Fin.last N) =ᵐ[μ] fun ω => Θ'.g ω + pert.ζ ω

section Perturbed

variable {Θ' pert}

/-- The perturbed forward relation in `L²`. -/
theorem IsPerturbedScheme.Xv_succ (h : Θ'.IsPerturbedScheme pert) (i : Fin N) :
    Θ'.Xv i.succ = Θ'.Xv i.castSucc + D.τ • (Θ'.bv i + pert.χv i)
      + (Θ'.sIncr i + pert.γIncr i) := by
  refine Lp.ext ?_
  have h1 : (Θ'.Xv i.succ : Ω → ℝ) =ᵐ[μ] Θ'.X i.succ := (Θ'.memLp_X _).coeFn_toLp
  have h2 : (Θ'.Xv i.castSucc : Ω → ℝ) =ᵐ[μ] Θ'.X i.castSucc := (Θ'.memLp_X _).coeFn_toLp
  have h3 : (Θ'.bv i : Ω → ℝ) =ᵐ[μ] Θ'.b i := (Θ'.memLp_b i).coeFn_toLp
  have h4 : (pert.χv i : Ω → ℝ) =ᵐ[μ] pert.χ i := (pert.memLp_χ i).coeFn_toLp
  have h5 : ((Θ'.sIncr i + pert.γIncr i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
      (D.step i).incrFun (Θ'.sv i + pert.γv i) := by
    rw [sIncr, HPerturbation.γIncr, ← map_add]
    exact (D.step i).coeFn_I_ae_eq_incrFun _
  filter_upwards [h.forward i, h1, h2, h3, h4, h5,
    Lp.coeFn_add (Θ'.Xv i.castSucc + D.τ • (Θ'.bv i + pert.χv i)) (Θ'.sIncr i + pert.γIncr i),
    Lp.coeFn_add (Θ'.Xv i.castSucc) (D.τ • (Θ'.bv i + pert.χv i)),
    Lp.coeFn_add (Θ'.bv i) (pert.χv i),
    Lp.coeFn_smul D.τ (Θ'.bv i + pert.χv i)] with ω he h1 h2 h3 h4 h5 ha1 ha2 ha3 hs
  simp only [h1, he, ha1, Pi.add_apply, ha2, hs, Pi.smul_apply, ha3, h2, h3, h4, h5,
    smul_eq_mul]

/-- The perturbed backward relation in `L²`. -/
theorem IsPerturbedScheme.Yv_succ (h : Θ'.IsPerturbedScheme pert) (i : Fin N) :
    Θ'.Yv i.succ = Θ'.Yv i.castSucc - D.τ • (Θ'.fv i - pert.φv i) + Θ'.zIncr i + Θ'.dMv i := by
  refine Lp.ext ?_
  have h1 : (Θ'.Yv i.succ : Ω → ℝ) =ᵐ[μ] Θ'.Y i.succ := (Θ'.memLp_Y _).coeFn_toLp
  have h2 : (Θ'.Yv i.castSucc : Ω → ℝ) =ᵐ[μ] Θ'.Y i.castSucc := (Θ'.memLp_Y _).coeFn_toLp
  have h3 : (Θ'.fv i : Ω → ℝ) =ᵐ[μ] Θ'.f i := (Θ'.memLp_f i).coeFn_toLp
  have h4 : (pert.φv i : Ω → ℝ) =ᵐ[μ] pert.φ i := (pert.memLp_φ i).coeFn_toLp
  have h5 : (Θ'.zIncr i : Ω → ℝ) =ᵐ[μ] (D.step i).incrFun (Θ'.Zv i) :=
    (D.step i).coeFn_I_ae_eq_incrFun (Θ'.Zv i)
  have h6 : (Θ'.Mv i.succ : Ω → ℝ) =ᵐ[μ] Θ'.M i.succ := (Θ'.memLp_M _).coeFn_toLp
  have h7 : (Θ'.Mv i.castSucc : Ω → ℝ) =ᵐ[μ] Θ'.M i.castSucc := (Θ'.memLp_M _).coeFn_toLp
  filter_upwards [h.backward i, h1, h2, h3, h4, h5, h6, h7,
    Lp.coeFn_add (Θ'.Yv i.castSucc - D.τ • (Θ'.fv i - pert.φv i) + Θ'.zIncr i)
      (Θ'.Mv i.succ - Θ'.Mv i.castSucc),
    Lp.coeFn_add (Θ'.Yv i.castSucc - D.τ • (Θ'.fv i - pert.φv i)) (Θ'.zIncr i),
    Lp.coeFn_sub (Θ'.Yv i.castSucc) (D.τ • (Θ'.fv i - pert.φv i)),
    Lp.coeFn_sub (Θ'.fv i) (pert.φv i), Lp.coeFn_sub (Θ'.Mv i.succ) (Θ'.Mv i.castSucc),
    Lp.coeFn_smul D.τ (Θ'.fv i - pert.φv i)]
    with ω he h1 h2 h3 h4 h5 h6 h7 ha1 ha2 hs1 hs2 hs3 hs
  simp only [dMv, h1, he, ha1, Pi.add_apply, ha2, hs1, Pi.sub_apply, hs, Pi.smul_apply, hs2,
    hs3, h2, h3, h4, h5, h6, h7, smul_eq_mul]

/-- The perturbed terminal condition in `L²`. -/
theorem IsPerturbedScheme.Yv_last (h : Θ'.IsPerturbedScheme pert) :
    Θ'.Yv (Fin.last N) = Θ'.gv + pert.ζv := by
  refine Lp.ext ?_
  have h1 : (Θ'.Yv (Fin.last N) : Ω → ℝ) =ᵐ[μ] Θ'.Y (Fin.last N) := (Θ'.memLp_Y _).coeFn_toLp
  have h2 : (Θ'.gv : Ω → ℝ) =ᵐ[μ] Θ'.g := Θ'.memLp_g.coeFn_toLp
  have h3 : (pert.ζv : Ω → ℝ) =ᵐ[μ] pert.ζ := pert.memLp_ζ.coeFn_toLp
  filter_upwards [h.terminal, h1, h2, h3, Lp.coeFn_add Θ'.gv pert.ζv] with ω he h1 h2 h3 ha
  simp only [h1, he, ha, Pi.add_apply, h2, h3]

variable {Θ}

/-- The forward relation of the difference: `δXᵢ₊₁ = δXᵢ + τ (δbᵢ − χᵢ) + Iᵢ (δsᵢ − γᵢ)`. -/
theorem dX_succ (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (i : Fin N) :
    Θ.dX Θ' i.succ = Θ.dX Θ' i.castSucc + D.τ • (Θ.db Θ' i - pert.χv i)
      + (Θ.dsIncr Θ' i - pert.γIncr i) := by
  simp only [dX, db, dsIncr, hΘ.Xv_succ i, h'.Xv_succ i, smul_add, smul_sub]
  abel

/-- The backward relation of the difference:
`δYᵢ₊₁ = δYᵢ − τ (δfᵢ + φᵢ) + Iᵢ δZᵢ + ΔδMᵢ`. -/
theorem dY_succ (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) (i : Fin N) :
    Θ.dY Θ' i.succ = Θ.dY Θ' i.castSucc - D.τ • (Θ.df Θ' i + pert.φv i) + Θ.dzIncr Θ' i
      + Θ.ddM Θ' i := by
  simp only [dY, df, dzIncr, ddM, hΘ.Yv_succ i, h'.Yv_succ i, smul_add, smul_sub]
  abel

/-- The terminal difference: `δY_N = δg − ζ`. -/
theorem dY_last (hΘ : Θ.IsScheme) (h' : Θ'.IsPerturbedScheme pert) :
    Θ.dY Θ' (Fin.last N) = Θ.dg Θ' - pert.ζv := by
  have h1 : Θ.Yv (Fin.last N) = Θ.gv := by
    have := hΘ.rYT_eq_zero
    rw [rYT, sub_eq_zero] at this
    exact this
  simp only [dY, dg, h1, h'.Yv_last]
  abel

end Perturbed

/-! ### The one-step mixed energy identity -/

/-- The pairing `E⟪δsᵢ, δZᵢ⟫` of the forward-integrand and backward-integrand errors. -/
noncomputable def pairZ (i : Fin N) : ℝ :=
  ∫ ω, inner ℝ (Θ.s i ω - Θ'.s i ω) (Θ.Z i ω - Θ'.Z i ω) ∂μ

/-- The pairing `E⟪γᵢ, δZᵢ⟫` of the integrand defects and the backward-integrand errors. -/
noncomputable def pairγ (i : Fin N) : ℝ :=
  ∫ ω, inner ℝ (pert.γ i ω) (Θ.Z i ω - Θ'.Z i ω) ∂μ

/-- The monotone combination `Bᵢ = ⟨δbᵢ, δYᵢ⟩ + E⟪δsᵢ, δZᵢ⟫ − ⟨δfᵢ, δXᵢ⟩`. -/
noncomputable def Bmono (i : Fin N) : ℝ :=
  inner ℝ (Θ.db Θ' i) (Θ.dY Θ' i.castSucc) + Θ.pairZ Θ' i
    - inner ℝ (Θ.df Θ' i) (Θ.dX Θ' i.castSucc)

/-- The perturbation pairing `Πᵢ = ⟨χᵢ, δYᵢ⟩ + E⟪γᵢ, δZᵢ⟫ + ⟨φᵢ, δXᵢ⟩`. -/
noncomputable def Ppert (i : Fin N) : ℝ :=
  inner ℝ (pert.χv i) (Θ.dY Θ' i.castSucc) + Θ.pairγ Θ' pert i
    + inner ℝ (pert.φv i) (Θ.dX Θ' i.castSucc)

/-- The remainder `Rᵢ = −τ² ⟨δbᵢ − χᵢ, δfᵢ + φᵢ⟩`. -/
noncomputable def Rrem (i : Fin N) : ℝ :=
  -(D.τ ^ 2 * inner ℝ (Θ.db Θ' i - pert.χv i) (Θ.df Θ' i + pert.φv i))

/-- The polarised isometry of the increments: `⟨Iᵢ δsᵢ, Iᵢ δZᵢ⟩ = τ E⟪δsᵢ, δZᵢ⟫`. -/
theorem inner_dsIncr_dzIncr (i : Fin N) :
    inner ℝ (Θ.dsIncr Θ' i) (Θ.dzIncr Θ' i) = D.τ * Θ.pairZ Θ' i := by
  rw [dsIncr_eq, dzIncr_eq, (D.step i).inner_I_toLpMeas]
  rfl

/-- `⟨Iᵢ γᵢ, Iᵢ δZᵢ⟩ = τ E⟪γᵢ, δZᵢ⟫`. -/
theorem inner_γIncr_dzIncr (i : Fin N) :
    inner ℝ (pert.γIncr i) (Θ.dzIncr Θ' i) = D.τ * Θ.pairγ Θ' pert i := by
  rw [HPerturbation.γIncr, HPerturbation.γv, dzIncr_eq, (D.step i).inner_I_toLpMeas]
  rfl

variable {Θ Θ' pert}

/-- The one-step mixed energy identity `⟨δXᵢ₊₁, δYᵢ₊₁⟩ − ⟨δXᵢ, δYᵢ⟩ = τ Bᵢ − τ Πᵢ + Rᵢ`. -/
theorem mixed_energy_step [IsProbabilityMeasure μ] (hΘ : Θ.IsScheme)
    (h' : Θ'.IsPerturbedScheme pert) (i : Fin N) :
    inner ℝ (Θ.dX Θ' i.succ) (Θ.dY Θ' i.succ)
        - inner ℝ (Θ.dX Θ' i.castSucc) (Θ.dY Θ' i.castSucc)
      = D.τ * Θ.Bmono Θ' i - D.τ * Θ.Ppert Θ' pert i + Θ.Rrem Θ' pert i := by
  have hpX := Θ.isPast_dX Θ' i
  have hpY := Θ.isPast_dY Θ' i
  have hpb := Θ.isPast_db Θ' i
  have hpf := Θ.isPast_df Θ' i
  have hpχ := pert.isPast_χv i
  have hpφ := pert.isPast_φv i
  -- the past is orthogonal to the backward increment and to the martingale increment
  have oXz : inner ℝ (Θ.dX Θ' i.castSucc) (Θ.dzIncr Θ' i) = 0 := by
    rw [dzIncr_eq]; exact hpX.inner_I _
  have obz : inner ℝ (Θ.db Θ' i) (Θ.dzIncr Θ' i) = 0 := by
    rw [dzIncr_eq]; exact hpb.inner_I _
  have oχz : inner ℝ (pert.χv i) (Θ.dzIncr Θ' i) = 0 := by
    rw [dzIncr_eq]; exact hpχ.inner_I _
  have oXM : inner ℝ (Θ.dX Θ' i.castSucc) (Θ.ddM Θ' i) = 0 := by
    rw [ddM, inner_sub_right, hpX.inner_dMv Θ, hpX.inner_dMv Θ', sub_zero]
  have obM : inner ℝ (Θ.db Θ' i) (Θ.ddM Θ' i) = 0 := by
    rw [ddM, inner_sub_right, hpb.inner_dMv Θ, hpb.inner_dMv Θ', sub_zero]
  have oχM : inner ℝ (pert.χv i) (Θ.ddM Θ' i) = 0 := by
    rw [ddM, inner_sub_right, hpχ.inner_dMv Θ, hpχ.inner_dMv Θ', sub_zero]
  -- the forward increments are orthogonal to the past
  have osY : inner ℝ (Θ.dsIncr Θ' i) (Θ.dY Θ' i.castSucc) = 0 := by
    rw [real_inner_comm, dsIncr_eq]; exact hpY.inner_I _
  have osf : inner ℝ (Θ.dsIncr Θ' i) (Θ.df Θ' i) = 0 := by
    rw [real_inner_comm, dsIncr_eq]; exact hpf.inner_I _
  have osφ : inner ℝ (Θ.dsIncr Θ' i) (pert.φv i) = 0 := by
    rw [real_inner_comm, dsIncr_eq]; exact hpφ.inner_I _
  have oγY : inner ℝ (pert.γIncr i) (Θ.dY Θ' i.castSucc) = 0 := by
    rw [real_inner_comm, HPerturbation.γIncr]; exact hpY.inner_I _
  have oγf : inner ℝ (pert.γIncr i) (Θ.df Θ' i) = 0 := by
    rw [real_inner_comm, HPerturbation.γIncr]; exact hpf.inner_I _
  have oγφ : inner ℝ (pert.γIncr i) (pert.φv i) = 0 := by
    rw [real_inner_comm, HPerturbation.γIncr]; exact hpφ.inner_I _
  -- the forward increments are orthogonal to the martingale increment
  have osM : inner ℝ (Θ.dsIncr Θ' i) (Θ.ddM Θ' i) = 0 := by
    rw [dsIncr_eq]; exact Θ.inner_I_ddM Θ' i _
  have oγM : inner ℝ (pert.γIncr i) (Θ.ddM Θ' i) = 0 := by
    rw [HPerturbation.γIncr]; exact Θ.inner_I_ddM Θ' i _
  -- the polarised isometries
  have psz := Θ.inner_dsIncr_dzIncr Θ' i
  have pγz := Θ.inner_γIncr_dzIncr Θ' pert i
  have cXf : inner ℝ (Θ.df Θ' i) (Θ.dX Θ' i.castSucc)
      = inner ℝ (Θ.dX Θ' i.castSucc) (Θ.df Θ' i) :=
    real_inner_comm _ _
  have cXφ : inner ℝ (pert.φv i) (Θ.dX Θ' i.castSucc)
      = inner ℝ (Θ.dX Θ' i.castSucc) (pert.φv i) :=
    real_inner_comm _ _
  rw [dX_succ hΘ h' i, dY_succ hΘ h' i]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, Bmono, Ppert, Rrem, oXz, obz, oχz, oXM, obM,
    oχM, osY, osf, osφ, oγY, oγf, oγφ, osM, oγM, psz, pγz, cXf, cXφ]
  ring

end HGridTuple

/-! ### Telescoping, monotonicity and the Young estimates -/

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} (Θ Θ' : HGridTuple D) (pert : HPerturbation D)

/-- The per-node error energy `‖δXᵢ‖² + ‖δYᵢ‖² + E‖δZᵢ‖²`. -/
noncomputable def errNode (i : Fin N) : ℝ :=
  ‖Θ.dX Θ' i.castSucc‖ ^ 2 + ‖Θ.dY Θ' i.castSucc‖ ^ 2 + Θ.eδZ Θ' i

variable {Θ Θ' pert}

/-- Summing the one-step identities: `⟨δX_N, δY_N⟩ − ⟨δX₀, δY₀⟩ = ∑ᵢ (τ Bᵢ − τ Πᵢ + Rᵢ)`. -/
theorem mixed_energy_sum [IsProbabilityMeasure μ] (hΘ : Θ.IsScheme)
    (h' : Θ'.IsPerturbedScheme pert) :
    inner ℝ (Θ.dX Θ' (Fin.last N)) (Θ.dY Θ' (Fin.last N)) - inner ℝ (Θ.dX Θ' 0) (Θ.dY Θ' 0)
      = ∑ i, (D.τ * Θ.Bmono Θ' i - D.τ * Θ.Ppert Θ' pert i + Θ.Rrem Θ' pert i) := by
  rw [← sum_succ_sub_castSucc fun k => inner ℝ (Θ.dX Θ' k) (Θ.dY Θ' k)]
  exact Finset.sum_congr rfl fun i _ => mixed_energy_step hΘ h' i

/-- Young's inequality for the pairing of the integrand defects with the integrand errors:
`|E⟪γᵢ, δZᵢ⟫| ≤ ε E‖δZᵢ‖² + (4ε)⁻¹ E‖γᵢ‖²`. -/
theorem abs_pairγ_le {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    |Θ.pairγ Θ' pert i| ≤ ε * Θ.eδZ Θ' i + (4 * ε)⁻¹ * pert.eγ i := by
  have h := abs_inner_le_young (toLpMeas (D.ℱ i.castSucc) ((Θ.memLp_Z i).sub (Θ'.memLp_Z i))
    ((Θ.adapted_Z i).sub (Θ'.adapted_Z i))) (pert.γv i) hε
  rw [real_inner_comm, HPerturbation.γv, inner_toLpMeas, norm_toLpMeas_sq,
    norm_toLpMeas_sq] at h
  exact h

/-- The per-node perturbation pairing is Young-bounded:
`|Πᵢ| ≤ ε (‖δXᵢ‖² + ‖δYᵢ‖² + E‖δZᵢ‖²) + (4ε)⁻¹ (‖χᵢ‖² + E‖γᵢ‖² + ‖φᵢ‖²)`. -/
theorem abs_Ppert_le {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    |Θ.Ppert Θ' pert i| ≤ ε * Θ.errNode Θ' i + (4 * ε)⁻¹ * pert.node i := by
  have hγ := abs_pairγ_le (Θ := Θ) (Θ' := Θ') (pert := pert) hε i
  have hχ : |inner ℝ (pert.χv i) (Θ.dY Θ' i.castSucc)|
      ≤ ε * ‖Θ.dY Θ' i.castSucc‖ ^ 2 + (4 * ε)⁻¹ * ‖pert.χv i‖ ^ 2 := by
    rw [real_inner_comm]; exact abs_inner_le_young _ _ hε
  have hφ : |inner ℝ (pert.φv i) (Θ.dX Θ' i.castSucc)|
      ≤ ε * ‖Θ.dX Θ' i.castSucc‖ ^ 2 + (4 * ε)⁻¹ * ‖pert.φv i‖ ^ 2 := by
    rw [real_inner_comm]; exact abs_inner_le_young _ _ hε
  unfold Ppert errNode HPerturbation.node
  calc |inner ℝ (pert.χv i) (Θ.dY Θ' i.castSucc) + Θ.pairγ Θ' pert i
        + inner ℝ (pert.φv i) (Θ.dX Θ' i.castSucc)|
      ≤ |inner ℝ (pert.χv i) (Θ.dY Θ' i.castSucc)| + |Θ.pairγ Θ' pert i|
        + |inner ℝ (pert.φv i) (Θ.dX Θ' i.castSucc)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- The remainder through the coefficient differences and the defects:
`|Rᵢ| ≤ τ² (‖δbᵢ‖² + ‖χᵢ‖² + ‖δfᵢ‖² + ‖φᵢ‖²)`. -/
theorem abs_Rrem_le_raw (i : Fin N) :
    |Θ.Rrem Θ' pert i|
      ≤ D.τ ^ 2 * (‖Θ.db Θ' i‖ ^ 2 + ‖pert.χv i‖ ^ 2 + ‖Θ.df Θ' i‖ ^ 2 + ‖pert.φv i‖ ^ 2) := by
  unfold Rrem
  rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg D.τ)]
  have h1 := abs_real_inner_le_norm (Θ.db Θ' i - pert.χv i) (Θ.df Θ' i + pert.φv i)
  have h2 : ‖Θ.db Θ' i - pert.χv i‖ * ‖Θ.df Θ' i + pert.φv i‖
      ≤ (‖Θ.db Θ' i - pert.χv i‖ ^ 2 + ‖Θ.df Θ' i + pert.φv i‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖Θ.db Θ' i - pert.χv i‖ - ‖Θ.df Θ' i + pert.φv i‖)]
  have h3 := norm_sub_sq_le_two (Θ.db Θ' i) (pert.χv i)
  have h4 := norm_add_sq_le_two (Θ.df Θ' i) (pert.φv i)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith

end HGridTuple

end APosteriori.CoupledFBSDEJ
