/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridEfficiency
import APosteriori.OneStep.L2IncrementStep

/-!
# Grid tuples with Hilbert-valued integrands

Let `H` be a real inner product space. The drivers of a discrete scheme on `N` uniform steps of
size `τ > 0` with `H`-valued integrands are a monotone family of node σ-algebras `ℱᵢ` and, at each
node, an `L²` increment step `Iᵢ` from `ℱᵢ` to `ℱᵢ₊₁` with step size `τ`: a continuous linear map
from the square-integrable `ℱᵢ`-measurable `H`-valued integrands to `L²` with `‖Iᵢ U‖² = τ ‖U‖²`,
whose values are orthogonal to the square-integrable `ℱᵢ`-measurable variables and
`ℱᵢ₊₁`-measurable. For a Lévy driver, `H = ℝᵈ × L²(ν)` and `Iᵢ (Z, U) = Z · ΔWᵢ + ∫ U dÑᵢ`.

A grid tuple over these drivers is a square-integrable adapted family `(X, Y, Z, M)` — state,
backward value, `H`-valued integrand, and a martingale whose increments are orthogonal to every
increment `Iᵢ U` — together with the values `(b, s, f, g)` of the coefficients along it, the
forward integrand `s` being `H`-valued. The local residuals `ρˣᵢ, ρʸᵢ` are the defects of the
two Euler relations, the cumulative residual paths `Cˣᵢ, Cʸᵢ` their partial sums, and the boundary
residuals are `rʸ_T = Y_N − g` and, against an exact solution, `rˣ₀ = X̂₀ − X₀`. The increments
`Iᵢ Uᵢ` of adapted integrands are node martingale differences, and `‖Iᵢ δZᵢ‖² = τ E‖δZᵢ‖²` for
the difference `δZᵢ` of two integrands. When `H = HB × HJ` with the `L²` product norm, the
integrand energy is the sum of the energies of the two components
(`HGridTuple.eδZ_eq_integral_fst_add_snd`).

## Main definitions

* `HGridDrivers` — node σ-algebras, step size and an `L²` increment step at each node.
* `HGridTuple`, `HGridTuple.IsScheme` — grid tuples with `H`-valued integrands and the Euler
  scheme.
* `HGridTuple.Xv`, `HGridTuple.Yv`, `HGridTuple.Mv`, `HGridTuple.bv`, `HGridTuple.fv`,
  `HGridTuple.gv`, `HGridTuple.sv`, `HGridTuple.Zv` — the components and the coefficient values in
  `L²`.
* `HGridTuple.sIncr`, `HGridTuple.zIncr`, `HGridTuple.dMv` — the forward and backward increments
  and the martingale increments.
* `HGridTuple.ρX`, `HGridTuple.ρY` — the local residuals.
* `HGridTuple.CX`, `HGridTuple.CY`, `HGridTuple.rYT` — the cumulative residual paths and the
  terminal residual.
* `HGridTuple.dX`, `HGridTuple.dY`, `HGridTuple.eδZ`, `HGridTuple.rX0` — the errors of a candidate
  against an exact solution and its initial residual.
* `HGridTuple.dM`, `HGridTuple.db`, `HGridTuple.df`, `HGridTuple.dg`, `HGridTuple.dsIncr`,
  `HGridTuple.dzIncr`, `HGridTuple.ddM`, `HGridTuple.eδs` — the other differences of two tuples.

## Main statements

* `HGridDrivers.isNodeMartingaleDifference_I` — the increments of adapted integrands form a node
  martingale difference.
* `HGridTuple.IsScheme.Xv_succ`, `HGridTuple.IsScheme.Yv_succ` — the Euler relations in `L²`.
* `HGridTuple.norm_dzIncr_sq`, `HGridTuple.norm_dsIncr_sq` — `‖Iᵢ δZᵢ‖² = τ E‖δZᵢ‖²` and
  `‖Iᵢ δsᵢ‖² = τ E‖δsᵢ‖²`.
* `HGridTuple.CX_eq`, `HGridTuple.CY_eq` — the residual identities.
* `HGridTuple.eδZ_eq_integral_fst_add_snd` — the integrand energy over `HB × HJ` splits into the
  energies of the two components.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Drivers

variable (μ) in
/-- The drivers of a discrete scheme on `N` uniform steps of size `τ > 0` with integrands in `H`:
a monotone family of node σ-algebras below the ambient one and, at each node, an `L²` increment
step from the node σ-algebra to the next one with step size `τ`. -/
structure HGridDrivers (N : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The node σ-algebras. -/
  ℱ : Fin (N + 1) → MeasurableSpace Ω
  le_ambient : ∀ i, ℱ i ≤ mΩ
  mono : Monotone ℱ
  /-- The uniform step size. -/
  τ : ℝ
  τ_pos : 0 < τ
  /-- The increment step at each node. -/
  step : ∀ i : Fin N, L2IncrementStep μ H (ℱ i.castSucc) (ℱ i.succ) τ

namespace HGridDrivers
open APosteriori

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
  (D : HGridDrivers μ N H)

theorem τ_nonneg : 0 ≤ D.τ := D.τ_pos.le

/-- The increments `Iⱼ Uⱼ` of square-integrable `ℱⱼ`-measurable integrands form a node martingale
difference. -/
theorem isNodeMartingaleDifference_I (U : ∀ j : Fin N, lpMeas H ℝ (D.ℱ j.castSucc) 2 μ) :
    IsNodeMartingaleDifference D.ℱ fun j => (D.step j).I (U j) where
  orth j _ hA hAm := (D.step j).inner_toLp_I_eq_zero (U j) hA hAm
  adapted j := (D.step j).exists_stronglyMeasurable_ae_eq (U j)

end HGridDrivers

end Drivers

section Tuple

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

variable (D : HGridDrivers μ N H) in
/-- A square-integrable adapted grid tuple `(X, Y, Z, M)` with `H`-valued integrand — state,
backward value, integrand, and a martingale whose increments are orthogonal to the increments of
the steps — together with the values `(b, s, f, g)` of the coefficients along it: the drift and
the `H`-valued forward integrand at each node, the driver at each node, and the terminal value. -/
structure HGridTuple where
  /-- The forward component. -/
  X : Fin (N + 1) → Ω → ℝ
  /-- The backward component. -/
  Y : Fin (N + 1) → Ω → ℝ
  /-- The backward integrand. -/
  Z : Fin N → Ω → H
  /-- The orthogonal martingale. -/
  M : Fin (N + 1) → Ω → ℝ
  /-- The drift values along the tuple. -/
  b : Fin N → Ω → ℝ
  /-- The forward integrand values along the tuple. -/
  s : Fin N → Ω → H
  /-- The driver values along the tuple. -/
  f : Fin N → Ω → ℝ
  /-- The terminal value along the tuple. -/
  g : Ω → ℝ
  memLp_X : ∀ i, MemLp (X i) 2 μ
  adapted_X : ∀ i, StronglyMeasurable[D.ℱ i] (X i)
  memLp_Y : ∀ i, MemLp (Y i) 2 μ
  adapted_Y : ∀ i, StronglyMeasurable[D.ℱ i] (Y i)
  memLp_Z : ∀ i, MemLp (Z i) 2 μ
  adapted_Z : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (Z i)
  memLp_M : ∀ i, MemLp (M i) 2 μ
  adapted_M : ∀ i, StronglyMeasurable[D.ℱ i] (M i)
  memLp_b : ∀ i, MemLp (b i) 2 μ
  adapted_b : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (b i)
  memLp_s : ∀ i, MemLp (s i) 2 μ
  adapted_s : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (s i)
  memLp_f : ∀ i, MemLp (f i) 2 μ
  adapted_f : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (f i)
  memLp_g : MemLp g 2 μ
  adapted_g : StronglyMeasurable[D.ℱ (Fin.last N)] g
  M_zero : M 0 =ᵐ[μ] 0
  /-- The martingale property `E[Mᵢ₊₁ − Mᵢ | ℱᵢ] = 0`. -/
  M_mart : ∀ i : Fin N, μ[fun ω => M i.succ ω - M i.castSucc ω | D.ℱ i.castSucc] =ᵐ[μ] 0
  /-- The orthogonality of the martingale increments to the increments of the step:
  `⟪Iᵢ U, Mᵢ₊₁ − Mᵢ⟫ = 0` for every square-integrable `ℱᵢ`-measurable integrand `U`. -/
  M_orth : ∀ (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ),
    inner ℝ ((D.step i).I U) ((memLp_M i.succ).toLp _ - (memLp_M i.castSucc).toLp _) = 0

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} (Θ Θπ : HGridTuple D)

/-- The forward component in `L²`. -/
noncomputable def Xv (i : Fin (N + 1)) : Lp ℝ 2 μ := (Θ.memLp_X i).toLp _

/-- The backward component in `L²`. -/
noncomputable def Yv (i : Fin (N + 1)) : Lp ℝ 2 μ := (Θ.memLp_Y i).toLp _

/-- The orthogonal martingale in `L²`. -/
noncomputable def Mv (i : Fin (N + 1)) : Lp ℝ 2 μ := (Θ.memLp_M i).toLp _

/-- The drift values in `L²`. -/
noncomputable def bv (i : Fin N) : Lp ℝ 2 μ := (Θ.memLp_b i).toLp _

/-- The driver values in `L²`. -/
noncomputable def fv (i : Fin N) : Lp ℝ 2 μ := (Θ.memLp_f i).toLp _

/-- The terminal value in `L²`. -/
noncomputable def gv : Lp ℝ 2 μ := Θ.memLp_g.toLp _

/-- The forward integrand as a square-integrable `ℱᵢ`-measurable integrand. -/
noncomputable def sv (i : Fin N) : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ :=
  toLpMeas _ (Θ.memLp_s i) (Θ.adapted_s i)

/-- The backward integrand as a square-integrable `ℱᵢ`-measurable integrand. -/
noncomputable def Zv (i : Fin N) : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ :=
  toLpMeas _ (Θ.memLp_Z i) (Θ.adapted_Z i)

/-- The forward increment `Iᵢ sᵢ`. -/
noncomputable def sIncr (i : Fin N) : Lp ℝ 2 μ := (D.step i).I (Θ.sv i)

/-- The backward increment `Iᵢ Zᵢ`. -/
noncomputable def zIncr (i : Fin N) : Lp ℝ 2 μ := (D.step i).I (Θ.Zv i)

/-- The martingale increment `Mᵢ₊₁ − Mᵢ`. -/
noncomputable def dMv (i : Fin N) : Lp ℝ 2 μ := Θ.Mv i.succ - Θ.Mv i.castSucc

/-- The local forward residual `ρˣᵢ = Xᵢ₊₁ − Xᵢ − τ bᵢ − Iᵢ sᵢ`. -/
noncomputable def ρX (i : Fin N) : Lp ℝ 2 μ :=
  Θ.Xv i.succ - Θ.Xv i.castSucc - D.τ • Θ.bv i - Θ.sIncr i

/-- The local backward residual `ρʸᵢ = Yᵢ₊₁ − Yᵢ + τ fᵢ − Iᵢ Zᵢ − ΔMᵢ`. -/
noncomputable def ρY (i : Fin N) : Lp ℝ 2 μ :=
  Θ.Yv i.succ - Θ.Yv i.castSucc + D.τ • Θ.fv i - Θ.zIncr i - Θ.dMv i

/-- The cumulative forward residual `Cˣᵢ = ∑_{j ≤ i} ρˣⱼ`. -/
noncomputable def CX (i : Fin N) : Lp ℝ 2 μ := cum Θ.ρX i.succ

/-- The cumulative backward residual `Cʸᵢ = ∑_{j ≤ i} ρʸⱼ`. -/
noncomputable def CY (i : Fin N) : Lp ℝ 2 μ := cum Θ.ρY i.succ

/-- The terminal residual `rʸ_T = Y_N − g`. -/
noncomputable def rYT : Lp ℝ 2 μ := Θ.Yv (Fin.last N) - Θ.gv

/-- The tuple solves the discrete Euler scheme, the increments entering through
`ℱᵢ₊₁`-measurable representatives of `Iᵢ sᵢ` and `Iᵢ Zᵢ`. -/
structure IsScheme : Prop where
  forward : ∀ i, Θ.X i.succ =ᵐ[μ]
    fun ω => Θ.X i.castSucc ω + D.τ * Θ.b i ω + (D.step i).incrFun (Θ.sv i) ω
  backward : ∀ i, Θ.Y i.succ =ᵐ[μ] fun ω => Θ.Y i.castSucc ω - D.τ * Θ.f i ω
    + (D.step i).incrFun (Θ.Zv i) ω + (Θ.M i.succ ω - Θ.M i.castSucc ω)
  terminal : Θ.Y (Fin.last N) =ᵐ[μ] Θ.g

theorem Mv_zero : Θ.Mv 0 = 0 :=
  Lp.ext (((Θ.memLp_M 0).coeFn_toLp.trans Θ.M_zero).trans
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)).symm)

section Scheme

variable {Θ}

/-- The forward Euler relation in `L²`. -/
theorem IsScheme.Xv_succ (h : Θ.IsScheme) (i : Fin N) :
    Θ.Xv i.succ = Θ.Xv i.castSucc + D.τ • Θ.bv i + Θ.sIncr i := by
  refine Lp.ext ?_
  have h1 : (Θ.Xv i.succ : Ω → ℝ) =ᵐ[μ] Θ.X i.succ := (Θ.memLp_X _).coeFn_toLp
  have h2 : (Θ.Xv i.castSucc : Ω → ℝ) =ᵐ[μ] Θ.X i.castSucc := (Θ.memLp_X _).coeFn_toLp
  have h3 : (Θ.bv i : Ω → ℝ) =ᵐ[μ] Θ.b i := (Θ.memLp_b i).coeFn_toLp
  have h4 : (Θ.sIncr i : Ω → ℝ) =ᵐ[μ] (D.step i).incrFun (Θ.sv i) :=
    (D.step i).coeFn_I_ae_eq_incrFun (Θ.sv i)
  filter_upwards [h.forward i, h1, h2, h3, h4,
    Lp.coeFn_add (Θ.Xv i.castSucc + D.τ • Θ.bv i) (Θ.sIncr i),
    Lp.coeFn_add (Θ.Xv i.castSucc) (D.τ • Θ.bv i),
    Lp.coeFn_smul D.τ (Θ.bv i)] with ω he h1 h2 h3 h4 ha1 ha2 hs
  simp only [h1, he, ha1, Pi.add_apply, ha2, hs, Pi.smul_apply, h2, h3, h4, smul_eq_mul]

/-- The backward Euler relation in `L²`. -/
theorem IsScheme.Yv_succ (h : Θ.IsScheme) (i : Fin N) :
    Θ.Yv i.succ = Θ.Yv i.castSucc - D.τ • Θ.fv i + Θ.zIncr i + Θ.dMv i := by
  refine Lp.ext ?_
  have h1 : (Θ.Yv i.succ : Ω → ℝ) =ᵐ[μ] Θ.Y i.succ := (Θ.memLp_Y _).coeFn_toLp
  have h2 : (Θ.Yv i.castSucc : Ω → ℝ) =ᵐ[μ] Θ.Y i.castSucc := (Θ.memLp_Y _).coeFn_toLp
  have h3 : (Θ.fv i : Ω → ℝ) =ᵐ[μ] Θ.f i := (Θ.memLp_f i).coeFn_toLp
  have h4 : (Θ.zIncr i : Ω → ℝ) =ᵐ[μ] (D.step i).incrFun (Θ.Zv i) :=
    (D.step i).coeFn_I_ae_eq_incrFun (Θ.Zv i)
  have h5 : (Θ.Mv i.succ : Ω → ℝ) =ᵐ[μ] Θ.M i.succ := (Θ.memLp_M _).coeFn_toLp
  have h6 : (Θ.Mv i.castSucc : Ω → ℝ) =ᵐ[μ] Θ.M i.castSucc := (Θ.memLp_M _).coeFn_toLp
  filter_upwards [h.backward i, h1, h2, h3, h4, h5, h6,
    Lp.coeFn_add (Θ.Yv i.castSucc - D.τ • Θ.fv i + Θ.zIncr i) (Θ.Mv i.succ - Θ.Mv i.castSucc),
    Lp.coeFn_add (Θ.Yv i.castSucc - D.τ • Θ.fv i) (Θ.zIncr i),
    Lp.coeFn_sub (Θ.Yv i.castSucc) (D.τ • Θ.fv i),
    Lp.coeFn_smul D.τ (Θ.fv i), Lp.coeFn_sub (Θ.Mv i.succ) (Θ.Mv i.castSucc)]
    with ω he h1 h2 h3 h4 h5 h6 ha1 ha2 hs1 hs hs2
  simp only [dMv, h1, he, ha1, Pi.add_apply, ha2, hs1, Pi.sub_apply, hs, Pi.smul_apply, h2, h3,
    h4, hs2, h5, h6, smul_eq_mul]

theorem IsScheme.rYT_eq_zero (h : Θ.IsScheme) : Θ.rYT = 0 := by
  refine Lp.ext ?_
  have h2 : (Θ.Yv (Fin.last N) : Ω → ℝ) =ᵐ[μ] Θ.Y (Fin.last N) := (Θ.memLp_Y _).coeFn_toLp
  have h3 : (Θ.gv : Ω → ℝ) =ᵐ[μ] Θ.g := Θ.memLp_g.coeFn_toLp
  filter_upwards [Lp.coeFn_sub (Θ.Yv (Fin.last N)) Θ.gv, h2, h3, h.terminal,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω h1 h2 h3 h4 h0
  simp only [rYT, h1, Pi.sub_apply, h2, h3, h4, h0, Pi.zero_apply, sub_self]

end Scheme

/-- The martingale increments form a node martingale difference. -/
theorem isNodeMartingaleDifference_dMv [IsProbabilityMeasure μ] :
    IsNodeMartingaleDifference D.ℱ Θ.dMv where
  orth i _ hA hAm := by
    have hsub : Θ.dMv i = ((Θ.memLp_M i.succ).sub (Θ.memLp_M i.castSucc)).toLp
        (fun ω => Θ.M i.succ ω - Θ.M i.castSucc ω) :=
      ((Θ.memLp_M i.succ).toLp_sub (Θ.memLp_M i.castSucc)).symm
    rw [hsub, inner_toLp_toLp_eq_of_condExp (D.le_ambient _) hA hAm]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [Θ.M_mart i] with ω h
    simp [h]
  adapted i :=
    ⟨fun ω => Θ.M i.succ ω - Θ.M i.castSucc ω,
      (Θ.adapted_M i.succ).sub ((Θ.adapted_M i.castSucc).mono (D.mono (Fin.castSucc_le_succ i))),
      (Lp.coeFn_sub _ _).trans
        ((Θ.memLp_M i.succ).coeFn_toLp.sub (Θ.memLp_M i.castSucc).coeFn_toLp)⟩

/-- The forward increments form a node martingale difference. -/
theorem isNodeMartingaleDifference_sIncr : IsNodeMartingaleDifference D.ℱ Θ.sIncr :=
  D.isNodeMartingaleDifference_I Θ.sv

/-- The backward increments form a node martingale difference. -/
theorem isNodeMartingaleDifference_zIncr : IsNodeMartingaleDifference D.ℱ Θ.zIncr :=
  D.isNodeMartingaleDifference_I Θ.Zv

/-! ### Errors of a candidate against an exact solution -/

/-- The forward error `δXᵢ = X̂ᵢ − Xᵢ`. -/
noncomputable def dX (i : Fin (N + 1)) : Lp ℝ 2 μ := Θ.Xv i - Θπ.Xv i

/-- The backward error `δYᵢ = Ŷᵢ − Yᵢ`. -/
noncomputable def dY (i : Fin (N + 1)) : Lp ℝ 2 μ := Θ.Yv i - Θπ.Yv i

/-- The martingale error `δMᵢ = M̂ᵢ − Mᵢ`. -/
noncomputable def dM (i : Fin (N + 1)) : Lp ℝ 2 μ := Θ.Mv i - Θπ.Mv i

/-- The drift difference `δbᵢ`. -/
noncomputable def db (i : Fin N) : Lp ℝ 2 μ := Θ.bv i - Θπ.bv i

/-- The driver difference `δfᵢ`. -/
noncomputable def df (i : Fin N) : Lp ℝ 2 μ := Θ.fv i - Θπ.fv i

/-- The terminal-value difference `δg`. -/
noncomputable def dg : Lp ℝ 2 μ := Θ.gv - Θπ.gv

/-- The forward-increment difference `Iᵢ ŝᵢ − Iᵢ sᵢ`. -/
noncomputable def dsIncr (i : Fin N) : Lp ℝ 2 μ := Θ.sIncr i - Θπ.sIncr i

/-- The backward-increment difference `Iᵢ Ẑᵢ − Iᵢ Zᵢ`. -/
noncomputable def dzIncr (i : Fin N) : Lp ℝ 2 μ := Θ.zIncr i - Θπ.zIncr i

/-- The martingale-increment difference `ΔδMᵢ`. -/
noncomputable def ddM (i : Fin N) : Lp ℝ 2 μ := Θ.dMv i - Θπ.dMv i

/-- The energy `E‖δZᵢ‖²` of the integrand error. -/
noncomputable def eδZ (i : Fin N) : ℝ := ∫ ω, ‖Θ.Z i ω - Θπ.Z i ω‖ ^ 2 ∂μ

/-- The energy `E‖δsᵢ‖²` of the forward-integrand error. -/
noncomputable def eδs (i : Fin N) : ℝ := ∫ ω, ‖Θ.s i ω - Θπ.s i ω‖ ^ 2 ∂μ

/-- The initial residual `rˣ₀ = X̂₀ − X₀`. -/
noncomputable def rX0 : Lp ℝ 2 μ := Θ.Xv 0 - Θπ.Xv 0

theorem eδZ_nonneg (i : Fin N) : 0 ≤ Θ.eδZ Θπ i := integral_nonneg fun _ => sq_nonneg _

theorem dsIncr_eq (i : Fin N) :
    Θ.dsIncr Θπ i = (D.step i).I (toLpMeas _ ((Θ.memLp_s i).sub (Θπ.memLp_s i))
      ((Θ.adapted_s i).sub (Θπ.adapted_s i))) := by
  rw [(D.step i).I_toLpMeas_sub]; rfl

theorem dzIncr_eq (i : Fin N) :
    Θ.dzIncr Θπ i = (D.step i).I (toLpMeas _ ((Θ.memLp_Z i).sub (Θπ.memLp_Z i))
      ((Θ.adapted_Z i).sub (Θπ.adapted_Z i))) := by
  rw [(D.step i).I_toLpMeas_sub]; rfl

/-- The energy of the forward-increment difference: `‖Iᵢ δsᵢ‖² = τ E‖δsᵢ‖²`. -/
theorem norm_dsIncr_sq (i : Fin N) : ‖Θ.dsIncr Θπ i‖ ^ 2 = D.τ * Θ.eδs Θπ i := by
  rw [dsIncr_eq, (D.step i).norm_I_toLpMeas_sq]; rfl

/-- The energy of the backward-increment difference: `‖Iᵢ δZᵢ‖² = τ E‖δZᵢ‖²`. -/
theorem norm_dzIncr_sq (i : Fin N) : ‖Θ.dzIncr Θπ i‖ ^ 2 = D.τ * Θ.eδZ Θπ i := by
  rw [dzIncr_eq, (D.step i).norm_I_toLpMeas_sq]; rfl

theorem isNodeMartingaleDifference_dsIncr : IsNodeMartingaleDifference D.ℱ (Θ.dsIncr Θπ) :=
  Θ.isNodeMartingaleDifference_sIncr.sub Θπ.isNodeMartingaleDifference_sIncr

theorem isNodeMartingaleDifference_dzIncr : IsNodeMartingaleDifference D.ℱ (Θ.dzIncr Θπ) :=
  Θ.isNodeMartingaleDifference_zIncr.sub Θπ.isNodeMartingaleDifference_zIncr

theorem isNodeMartingaleDifference_ddM [IsProbabilityMeasure μ] :
    IsNodeMartingaleDifference D.ℱ (Θ.ddM Θπ) :=
  Θ.isNodeMartingaleDifference_dMv.sub Θπ.isNodeMartingaleDifference_dMv

/-- The martingale error is the cumulative sum of its increments. -/
theorem dM_eq_cum (i : Fin (N + 1)) : Θ.dM Θπ i = cum (Θ.ddM Θπ) i := by
  have h : Θ.ddM Θπ = fun j => Θ.dM Θπ j.succ - Θ.dM Θπ j.castSucc := by
    funext j; simp only [ddM, dMv, dM]; abel
  rw [h, cum_telescope]
  simp [dM, Mv_zero]

/-- The martingale error energy is nondecreasing along the grid. -/
theorem norm_dM_sq_le [IsProbabilityMeasure μ] (i : Fin (N + 1)) :
    ‖Θ.dM Θπ i‖ ^ 2 ≤ ‖Θ.dM Θπ (Fin.last N)‖ ^ 2 := by
  rw [Θ.dM_eq_cum Θπ i, Θ.dM_eq_cum Θπ (Fin.last N),
    (Θ.isNodeMartingaleDifference_ddM Θπ).norm_cum_sq D.mono,
    (Θ.isNodeMartingaleDifference_ddM Θπ).norm_cum_sq D.mono]
  exact cum_mono (fun _ => sq_nonneg _) (Fin.le_last i)

/-- The forward residual identity `Cˣᵢ = δXᵢ₊₁ − δX₀ − ∑_{j ≤ i} (τ δbⱼ + Iⱼ δsⱼ)`. -/
theorem CX_eq (hπ : Θπ.IsScheme) (i : Fin N) :
    Θ.CX i = Θ.dX Θπ i.succ - Θ.dX Θπ 0
      - cum (fun j => D.τ • Θ.db Θπ j + Θ.dsIncr Θπ j) i.succ := by
  have hρ : Θ.ρX = fun j => (Θ.dX Θπ j.succ - Θ.dX Θπ j.castSucc)
      - (D.τ • Θ.db Θπ j + Θ.dsIncr Θπ j) := by
    funext j
    simp only [ρX, dX, db, dsIncr, hπ.Xv_succ j, smul_sub]
    abel
  rw [CX, hρ, cum_sub, cum_telescope]

/-- The backward residual identity
`Cʸᵢ = δYᵢ₊₁ − δY₀ + ∑_{j ≤ i} (τ δfⱼ − Iⱼ δZⱼ) − δMᵢ₊₁`. -/
theorem CY_eq (hπ : Θπ.IsScheme) (i : Fin N) :
    Θ.CY i = Θ.dY Θπ i.succ - Θ.dY Θπ 0
      + cum (fun j => D.τ • Θ.df Θπ j - Θ.dzIncr Θπ j) i.succ - Θ.dM Θπ i.succ := by
  have hρ : Θ.ρY = fun j => (Θ.dY Θπ j.succ - Θ.dY Θπ j.castSucc)
      + (D.τ • Θ.df Θπ j - Θ.dzIncr Θπ j) - Θ.ddM Θπ j := by
    funext j
    simp only [ρY, dY, df, dzIncr, ddM, dMv, hπ.Yv_succ j, smul_sub]
    abel
  rw [CY, hρ, cum_sub, cum_add, cum_telescope, ← Θ.dM_eq_cum Θπ]

end HGridTuple

end Tuple

/-! ### Integrands in a product -/

section Product

variable {HB HJ : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
  [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ]

/-- The energy of a square-integrable function valued in `HB × HJ` with the `L²` product norm is
the sum of the energies of its two components. -/
theorem integral_norm_sq_withLp_prod {F : Ω → WithLp 2 (HB × HJ)} (hF : MemLp F 2 μ) :
    ∫ ω, ‖F ω‖ ^ 2 ∂μ = ∫ ω, ‖(F ω).fst‖ ^ 2 ∂μ + ∫ ω, ‖(F ω).snd‖ ^ 2 ∂μ := by
  have h1 : MemLp (fun ω => (F ω).fst) 2 μ := (WithLp.fstL 2 ℝ HB HJ).comp_memLp' hF
  have h2 : MemLp (fun ω => (F ω).snd) 2 μ := (WithLp.sndL 2 ℝ HB HJ).comp_memLp' hF
  rw [← integral_add ((memLp_two_iff_integrable_sq_norm h1.1).mp h1)
    ((memLp_two_iff_integrable_sq_norm h2.1).mp h2)]
  simp_rw [WithLp.prod_norm_sq_eq_of_L2]

/-- For integrands in `HB × HJ` with the `L²` product norm, the integrand energy `E‖δZᵢ‖²` is the
sum of the energies of the two components of `δZᵢ`. -/
theorem HGridTuple.eδZ_eq_integral_fst_add_snd {N : ℕ} {D : HGridDrivers μ N (WithLp 2 (HB × HJ))}
    (Θ Θπ : HGridTuple D) (i : Fin N) :
    Θ.eδZ Θπ i = ∫ ω, ‖(Θ.Z i ω - Θπ.Z i ω).fst‖ ^ 2 ∂μ
      + ∫ ω, ‖(Θ.Z i ω - Θπ.Z i ω).snd‖ ^ 2 ∂μ :=
  integral_norm_sq_withLp_prod ((Θ.memLp_Z i).sub (Θπ.memLp_Z i))

end Product

end APosteriori.CoupledFBSDEJ
