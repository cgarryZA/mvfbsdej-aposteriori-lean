/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridReliability
import APosteriori.CoupledFBSDEJ.HGridStabilityClosure

/-!
# The scheme-following tuple of a candidate, with Hilbert-valued integrands

Let the integrands take values in a real inner product space `H`, with an `L²` increment step
`Iᵢ` at each node. A candidate tuple `Θ` determines its scheme-following tuple `Θ̄`: the forward
and backward states are re-stepped from the candidate's initial values with the candidate's
coefficient values `(b, s, f)`, the increments `Iᵢ sᵢ` and `Iᵢ Zᵢ` entering through their
`ℱᵢ₊₁`-measurable representatives, its `Z` and `M` components are kept, and the coefficient fields
are read with values `c` along it. The scheme-following tuple solves the Euler scheme perturbed by
the coefficient defects `χ = b − c.b`, the `H`-valued `γ = s − c.s`, `φ = c.f − f` and the
terminal defect `ζ = Ȳ_N − c.g`, and the gap between the candidate and its scheme-following tuple
is the cumulative residual path: `X_k − X̄_k = ∑_{j<k} ρˣⱼ` and `Y_k − Ȳ_k = ∑_{j<k} ρʸⱼ`. The
perturbation data, and the errors of the candidate against an exact solution, are expressed
through `Θ̄`; the reliability bound (Theorem 4.1(ii)) rests on these identities.

## Main definitions

* `HCoeffData` — square-integrable adapted coefficient values along a tuple, with `H`-valued
  forward integrand.
* `HGridTuple.aux`, `HGridTuple.auxPert` — the scheme-following tuple of a candidate and its
  perturbation data.

## Main statements

* `HGridTuple.aux_isPerturbedScheme` — the scheme-following tuple solves the perturbed scheme.
* `HGridTuple.dX_aux`, `HGridTuple.dY_aux` — the residual identities.
* `HGridTuple.auxPert_χv`, `HGridTuple.auxPert_φv`, `HGridTuple.auxPert_ζv` — the perturbation
  data through the errors against the scheme-following tuple.
* `HGridTuple.dX_eq_sub_aux`, `HGridTuple.dY_eq_sub_aux`, `HGridTuple.dM_eq_neg_aux` — the errors
  against an exact solution through the scheme-following tuple.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- A cumulative sum of functions, each measurable for the node σ-algebra after its index, is
measurable for the node σ-algebra at its endpoint. -/
theorem HGridDrivers.stronglyMeasurable_cum (D : HGridDrivers μ N H) {F : Fin N → Ω → ℝ}
    (hF : ∀ j, StronglyMeasurable[D.ℱ j.succ] (F j)) (i : Fin (N + 1)) :
    StronglyMeasurable[D.ℱ i] (cum F i) := by
  unfold cum
  refine Finset.stronglyMeasurable_sum Finset.univ fun j _ => (hF _).mono (D.mono ?_)
  simp only [Fin.le_def, Fin.val_succ]
  exact j.isLt

variable (D : HGridDrivers μ N H) in
/-- Square-integrable adapted coefficient values `(b, s, f, g)` along a tuple: the drift, the
`H`-valued forward integrand and the driver at each node, and the terminal value. -/
structure HCoeffData where
  /-- The drift values. -/
  b : Fin N → Ω → ℝ
  /-- The forward integrand values. -/
  s : Fin N → Ω → H
  /-- The driver values. -/
  f : Fin N → Ω → ℝ
  /-- The terminal value. -/
  g : Ω → ℝ
  memLp_b : ∀ i, MemLp (b i) 2 μ
  adapted_b : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (b i)
  memLp_s : ∀ i, MemLp (s i) 2 μ
  adapted_s : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (s i)
  memLp_f : ∀ i, MemLp (f i) 2 μ
  adapted_f : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (f i)
  memLp_g : MemLp g 2 μ
  adapted_g : StronglyMeasurable[D.ℱ (Fin.last N)] g

namespace HGridTuple
open APosteriori

variable {D : HGridDrivers μ N H} (Θ : HGridTuple D)

section Aux

/-- The forward step functions `τ bᵢ + Iᵢ sᵢ` of a tuple, the increment entering through its
`ℱᵢ₊₁`-measurable representative. -/
noncomputable def fwdStep (i : Fin N) : Ω → ℝ := fun ω =>
  D.τ * Θ.b i ω + (D.step i).incrFun (Θ.sv i) ω

/-- The backward step functions `−τ fᵢ + Iᵢ Zᵢ + (Mᵢ₊₁ − Mᵢ)` of a tuple, the increment entering
through its `ℱᵢ₊₁`-measurable representative. -/
noncomputable def bwdStep (i : Fin N) : Ω → ℝ := fun ω =>
  -(D.τ * Θ.f i ω) + (D.step i).incrFun (Θ.Zv i) ω + (Θ.M i.succ ω - Θ.M i.castSucc ω)

theorem memLp_fwdStep (i : Fin N) : MemLp (Θ.fwdStep i) 2 μ :=
  ((Θ.memLp_b i).const_mul _).add ((D.step i).memLp_incrFun _)

theorem memLp_bwdStep (i : Fin N) : MemLp (Θ.bwdStep i) 2 μ :=
  (((Θ.memLp_f i).const_mul _).neg.add ((D.step i).memLp_incrFun _)).add
    ((Θ.memLp_M i.succ).sub (Θ.memLp_M i.castSucc))

theorem stronglyMeasurable_fwdStep (i : Fin N) :
    StronglyMeasurable[D.ℱ i.succ] (Θ.fwdStep i) := by
  have hle := D.mono (Fin.castSucc_le_succ i)
  exact (stronglyMeasurable_const.mul ((Θ.adapted_b i).mono hle)).add
    ((D.step i).stronglyMeasurable_incrFun _)

theorem stronglyMeasurable_bwdStep (i : Fin N) :
    StronglyMeasurable[D.ℱ i.succ] (Θ.bwdStep i) := by
  have hle := D.mono (Fin.castSucc_le_succ i)
  exact ((stronglyMeasurable_const.mul ((Θ.adapted_f i).mono hle)).neg.add
    ((D.step i).stronglyMeasurable_incrFun _)).add
    ((Θ.adapted_M i.succ).sub ((Θ.adapted_M i.castSucc).mono hle))

/-- The scheme-following forward state `X̄ᵢ = X₀ + ∑_{j<i} (τ bⱼ + Iⱼ sⱼ)`. -/
noncomputable def auxX (i : Fin (N + 1)) : Ω → ℝ := Θ.X 0 + cum Θ.fwdStep i

/-- The scheme-following backward state `Ȳᵢ = Y₀ + ∑_{j<i} (−τ fⱼ + Iⱼ Zⱼ + ΔMⱼ)`. -/
noncomputable def auxY (i : Fin (N + 1)) : Ω → ℝ := Θ.Y 0 + cum Θ.bwdStep i

/-- The scheme-following tuple of a candidate: its `Z` and `M` components and its initial values,
stepped with the candidate's coefficient values, and read with the coefficient values `c`. -/
noncomputable def aux (c : HCoeffData D) : HGridTuple D where
  X := Θ.auxX
  Y := Θ.auxY
  Z := Θ.Z
  M := Θ.M
  b := c.b
  s := c.s
  f := c.f
  g := c.g
  memLp_X i := (Θ.memLp_X 0).add (memLp_cum Θ.memLp_fwdStep i)
  adapted_X i := ((Θ.adapted_X 0).mono (D.mono (Fin.zero_le i))).add
    (D.stronglyMeasurable_cum Θ.stronglyMeasurable_fwdStep i)
  memLp_Y i := (Θ.memLp_Y 0).add (memLp_cum Θ.memLp_bwdStep i)
  adapted_Y i := ((Θ.adapted_Y 0).mono (D.mono (Fin.zero_le i))).add
    (D.stronglyMeasurable_cum Θ.stronglyMeasurable_bwdStep i)
  memLp_Z := Θ.memLp_Z
  adapted_Z := Θ.adapted_Z
  memLp_M := Θ.memLp_M
  adapted_M := Θ.adapted_M
  memLp_b := c.memLp_b
  adapted_b := c.adapted_b
  memLp_s := c.memLp_s
  adapted_s := c.adapted_s
  memLp_f := c.memLp_f
  adapted_f := c.adapted_f
  memLp_g := c.memLp_g
  adapted_g := c.adapted_g
  M_zero := Θ.M_zero
  M_mart := Θ.M_mart
  M_orth := Θ.M_orth

/-- The perturbation data of the scheme-following tuple read with the coefficient values `c`:
`χ = b − c.b`, `γ = s − c.s`, `φ = c.f − f`, `ζ = Ȳ_N − c.g`. -/
noncomputable def auxPert (c : HCoeffData D) : HPerturbation D where
  χ i := fun ω => Θ.b i ω - c.b i ω
  γ i := fun ω => Θ.s i ω - c.s i ω
  φ i := fun ω => c.f i ω - Θ.f i ω
  ζ := fun ω => Θ.auxY (Fin.last N) ω - c.g ω
  memLp_χ i := (Θ.memLp_b i).sub (c.memLp_b i)
  adapted_χ i := (Θ.adapted_b i).sub (c.adapted_b i)
  memLp_γ i := (Θ.memLp_s i).sub (c.memLp_s i)
  adapted_γ i := (Θ.adapted_s i).sub (c.adapted_s i)
  memLp_φ i := (c.memLp_f i).sub (Θ.memLp_f i)
  adapted_φ i := (c.adapted_f i).sub (Θ.adapted_f i)
  memLp_ζ := ((Θ.memLp_Y 0).add (memLp_cum Θ.memLp_bwdStep _)).sub c.memLp_g
  adapted_ζ := (((Θ.adapted_Y 0).mono (D.mono (Fin.zero_le _))).add
    (D.stronglyMeasurable_cum Θ.stronglyMeasurable_bwdStep _)).sub c.adapted_g

/-- The forward integrand of the scheme-following tuple plus the integrand defect is the forward
integrand of the candidate, as square-integrable `ℱᵢ`-measurable integrands. -/
theorem aux_sv_add_γv (c : HCoeffData D) (i : Fin N) :
    (Θ.aux c).sv i + (Θ.auxPert c).γv i = Θ.sv i := by
  change toLpMeas _ (c.memLp_s i) (c.adapted_s i)
      + toLpMeas _ ((Θ.memLp_s i).sub (c.memLp_s i)) ((Θ.adapted_s i).sub (c.adapted_s i))
    = toLpMeas _ (Θ.memLp_s i) (Θ.adapted_s i)
  rw [← toLpMeas_add]
  exact toLpMeas_congr _ _ _ _ _ (Filter.Eventually.of_forall fun ω => by simp)

/-- The scheme-following tuple solves the scheme perturbed by `auxPert`. -/
theorem aux_isPerturbedScheme (c : HCoeffData D) :
    (Θ.aux c).IsPerturbedScheme (Θ.auxPert c) where
  forward i := by
    rw [Θ.aux_sv_add_γv c i]
    refine Filter.Eventually.of_forall fun ω => ?_
    change Θ.auxX i.succ ω = Θ.auxX i.castSucc ω + D.τ * (c.b i ω + (Θ.b i ω - c.b i ω))
      + (D.step i).incrFun (Θ.sv i) ω
    simp only [auxX, cum_succ, fwdStep, Pi.add_apply]
    ring
  backward i := by
    refine Filter.Eventually.of_forall fun ω => ?_
    change Θ.auxY i.succ ω = Θ.auxY i.castSucc ω - D.τ * (c.f i ω - (c.f i ω - Θ.f i ω))
      + (D.step i).incrFun (Θ.Zv i) ω + (Θ.M i.succ ω - Θ.M i.castSucc ω)
    simp only [auxY, cum_succ, bwdStep, Pi.add_apply]
    ring
  terminal := by
    refine Filter.Eventually.of_forall fun ω => ?_
    change Θ.auxY (Fin.last N) ω = c.g ω + (Θ.auxY (Fin.last N) ω - c.g ω)
    ring

/-- The forward step in `L²`. -/
theorem toLp_fwdStep (i : Fin N) :
    (Θ.memLp_fwdStep i).toLp _ = D.τ • Θ.bv i + Θ.sIncr i := by
  refine Lp.ext ?_
  have h3 : (Θ.bv i : Ω → ℝ) =ᵐ[μ] Θ.b i := (Θ.memLp_b i).coeFn_toLp
  have h4 : (Θ.sIncr i : Ω → ℝ) =ᵐ[μ] (D.step i).incrFun (Θ.sv i) :=
    (D.step i).coeFn_I_ae_eq_incrFun (Θ.sv i)
  filter_upwards [(Θ.memLp_fwdStep i).coeFn_toLp, h3, h4,
    Lp.coeFn_add (D.τ • Θ.bv i) (Θ.sIncr i), Lp.coeFn_smul D.τ (Θ.bv i)] with ω h1 h3 h4 ha hs
  simp only [h1, ha, Pi.add_apply, hs, Pi.smul_apply, h3, h4, smul_eq_mul, fwdStep]

/-- The backward step in `L²`. -/
theorem toLp_bwdStep (i : Fin N) :
    (Θ.memLp_bwdStep i).toLp _ = -(D.τ • Θ.fv i) + Θ.zIncr i + Θ.dMv i := by
  refine Lp.ext ?_
  have h3 : (Θ.fv i : Ω → ℝ) =ᵐ[μ] Θ.f i := (Θ.memLp_f i).coeFn_toLp
  have h4 : (Θ.zIncr i : Ω → ℝ) =ᵐ[μ] (D.step i).incrFun (Θ.Zv i) :=
    (D.step i).coeFn_I_ae_eq_incrFun (Θ.Zv i)
  have h5 : (Θ.Mv i.succ : Ω → ℝ) =ᵐ[μ] Θ.M i.succ := (Θ.memLp_M _).coeFn_toLp
  have h6 : (Θ.Mv i.castSucc : Ω → ℝ) =ᵐ[μ] Θ.M i.castSucc := (Θ.memLp_M _).coeFn_toLp
  filter_upwards [(Θ.memLp_bwdStep i).coeFn_toLp, h3, h4, h5, h6,
    Lp.coeFn_add (-(D.τ • Θ.fv i) + Θ.zIncr i) (Θ.Mv i.succ - Θ.Mv i.castSucc),
    Lp.coeFn_add (-(D.τ • Θ.fv i)) (Θ.zIncr i), Lp.coeFn_neg (D.τ • Θ.fv i),
    Lp.coeFn_smul D.τ (Θ.fv i), Lp.coeFn_sub (Θ.Mv i.succ) (Θ.Mv i.castSucc)]
    with ω h1 h3 h4 h5 h6 ha1 ha2 hn hs hsub
  simp only [dMv, h1, ha1, Pi.add_apply, ha2, hn, Pi.neg_apply, hs, Pi.smul_apply, hsub,
    Pi.sub_apply, h3, h4, h5, h6, smul_eq_mul, bwdStep]

/-- The scheme-following forward state in `L²`: `X̄ᵢ = X₀ + ∑_{j<i} (τ bⱼ + Iⱼ sⱼ)`. -/
theorem aux_Xv (c : HCoeffData D) (i : Fin (N + 1)) :
    (Θ.aux c).Xv i = Θ.Xv 0 + cum (fun j => D.τ • Θ.bv j + Θ.sIncr j) i := by
  change ((Θ.memLp_X 0).add (memLp_cum Θ.memLp_fwdStep i)).toLp (Θ.X 0 + cum Θ.fwdStep i) = _
  rw [MemLp.toLp_add (Θ.memLp_X 0) (memLp_cum Θ.memLp_fwdStep i),
    toLp_cum Θ.fwdStep Θ.memLp_fwdStep i]
  congr 1
  unfold cum
  exact Finset.sum_congr rfl fun j _ => Θ.toLp_fwdStep _

/-- The scheme-following backward state in `L²`:
`Ȳᵢ = Y₀ + ∑_{j<i} (−τ fⱼ + Iⱼ Zⱼ + ΔMⱼ)`. -/
theorem aux_Yv (c : HCoeffData D) (i : Fin (N + 1)) :
    (Θ.aux c).Yv i = Θ.Yv 0 + cum (fun j => -(D.τ • Θ.fv j) + Θ.zIncr j + Θ.dMv j) i := by
  change ((Θ.memLp_Y 0).add (memLp_cum Θ.memLp_bwdStep i)).toLp (Θ.Y 0 + cum Θ.bwdStep i) = _
  rw [MemLp.toLp_add (Θ.memLp_Y 0) (memLp_cum Θ.memLp_bwdStep i),
    toLp_cum Θ.bwdStep Θ.memLp_bwdStep i]
  congr 1
  unfold cum
  exact Finset.sum_congr rfl fun j _ => Θ.toLp_bwdStep _

/-- The local forward residuals telescope: `∑_{j<k} ρˣⱼ = X_k − X₀ − ∑_{j<k} (τ bⱼ + Iⱼ sⱼ)`. -/
theorem cum_ρX (k : Fin (N + 1)) :
    cum Θ.ρX k = Θ.Xv k - Θ.Xv 0 - cum (fun j => D.τ • Θ.bv j + Θ.sIncr j) k := by
  have h : Θ.ρX = fun j => (Θ.Xv j.succ - Θ.Xv j.castSucc) - (D.τ • Θ.bv j + Θ.sIncr j) := by
    funext j; simp only [ρX]; abel
  rw [h, cum_sub, cum_telescope]

/-- The local backward residuals telescope:
`∑_{j<k} ρʸⱼ = Y_k − Y₀ − ∑_{j<k} (−τ fⱼ + Iⱼ Zⱼ + ΔMⱼ)`. -/
theorem cum_ρY (k : Fin (N + 1)) :
    cum Θ.ρY k = Θ.Yv k - Θ.Yv 0 - cum (fun j => -(D.τ • Θ.fv j) + Θ.zIncr j + Θ.dMv j) k := by
  have h : Θ.ρY = fun j => (Θ.Yv j.succ - Θ.Yv j.castSucc)
      - (-(D.τ • Θ.fv j) + Θ.zIncr j + Θ.dMv j) := by
    funext j; simp only [ρY]; abel
  rw [h, cum_sub, cum_telescope]

/-- The residual identity: the gap to the scheme-following tuple is the cumulative forward
residual, `X_k − X̄_k = ∑_{j<k} ρˣⱼ`. -/
theorem dX_aux (c : HCoeffData D) (k : Fin (N + 1)) : Θ.dX (Θ.aux c) k = cum Θ.ρX k := by
  rw [dX, Θ.aux_Xv c k, Θ.cum_ρX k]; abel

/-- The residual identity: `Y_k − Ȳ_k = ∑_{j<k} ρʸⱼ`. -/
theorem dY_aux (c : HCoeffData D) (k : Fin (N + 1)) : Θ.dY (Θ.aux c) k = cum Θ.ρY k := by
  rw [dY, Θ.aux_Yv c k, Θ.cum_ρY k]; abel

/-! ### The perturbation data and the errors through the scheme-following tuple -/

variable (Θπ : HGridTuple D) (c : HCoeffData D)

theorem eδZ_aux (i : Fin N) : Θ.eδZ (Θ.aux c) i = 0 := by
  unfold eδZ; simp [aux]

/-- The forward integrand defect of the auxiliary source is the drift difference. -/
theorem auxPert_χv (i : Fin N) : (Θ.auxPert c).χv i = Θ.db (Θ.aux c) i := by
  refine Lp.ext ?_
  have h1 : ((Θ.auxPert c).χv i : Ω → ℝ) =ᵐ[μ] fun ω => Θ.b i ω - c.b i ω :=
    ((Θ.auxPert c).memLp_χ i).coeFn_toLp
  have h2 : (Θ.bv i : Ω → ℝ) =ᵐ[μ] Θ.b i := (Θ.memLp_b i).coeFn_toLp
  have h3 : ((Θ.aux c).bv i : Ω → ℝ) =ᵐ[μ] c.b i := (c.memLp_b i).coeFn_toLp
  filter_upwards [h1, h2, h3, Lp.coeFn_sub (Θ.bv i) ((Θ.aux c).bv i)] with ω h1 h2 h3 h4
  simp only [db, h1, h4, Pi.sub_apply, h2, h3]

/-- The backward drift defect of the auxiliary source is minus the driver difference. -/
theorem auxPert_φv (i : Fin N) : (Θ.auxPert c).φv i = -Θ.df (Θ.aux c) i := by
  refine Lp.ext ?_
  have h1 : ((Θ.auxPert c).φv i : Ω → ℝ) =ᵐ[μ] fun ω => c.f i ω - Θ.f i ω :=
    ((Θ.auxPert c).memLp_φ i).coeFn_toLp
  have h2 : (Θ.fv i : Ω → ℝ) =ᵐ[μ] Θ.f i := (Θ.memLp_f i).coeFn_toLp
  have h3 : ((Θ.aux c).fv i : Ω → ℝ) =ᵐ[μ] c.f i := (c.memLp_f i).coeFn_toLp
  filter_upwards [h1, h2, h3, Lp.coeFn_sub (Θ.fv i) ((Θ.aux c).fv i),
    Lp.coeFn_neg (Θ.fv i - (Θ.aux c).fv i)] with ω h1 h2 h3 h4 h5
  simp only [df, h1, h5, Pi.neg_apply, h4, Pi.sub_apply, h2, h3]
  ring

/-- The terminal defect of the auxiliary source. -/
theorem auxPert_ζv :
    (Θ.auxPert c).ζv = -Θ.dY (Θ.aux c) (Fin.last N) + Θ.rYT + Θ.dg (Θ.aux c) := by
  refine Lp.ext ?_
  have h1 : ((Θ.auxPert c).ζv : Ω → ℝ) =ᵐ[μ] fun ω => Θ.auxY (Fin.last N) ω - c.g ω :=
    (Θ.auxPert c).memLp_ζ.coeFn_toLp
  have h2 : (Θ.Yv (Fin.last N) : Ω → ℝ) =ᵐ[μ] Θ.Y (Fin.last N) := (Θ.memLp_Y _).coeFn_toLp
  have h3 : ((Θ.aux c).Yv (Fin.last N) : Ω → ℝ) =ᵐ[μ] Θ.auxY (Fin.last N) :=
    ((Θ.aux c).memLp_Y _).coeFn_toLp
  have h4 : (Θ.gv : Ω → ℝ) =ᵐ[μ] Θ.g := Θ.memLp_g.coeFn_toLp
  have h5 : ((Θ.aux c).gv : Ω → ℝ) =ᵐ[μ] c.g := c.memLp_g.coeFn_toLp
  have hdY : (Θ.dY (Θ.aux c) (Fin.last N) : Ω → ℝ)
      =ᵐ[μ] (Θ.Yv (Fin.last N) : Ω → ℝ) - ((Θ.aux c).Yv (Fin.last N) : Ω → ℝ) :=
    Lp.coeFn_sub _ _
  have hrYT : (Θ.rYT : Ω → ℝ) =ᵐ[μ] (Θ.Yv (Fin.last N) : Ω → ℝ) - (Θ.gv : Ω → ℝ) :=
    Lp.coeFn_sub _ _
  have hdg : (Θ.dg (Θ.aux c) : Ω → ℝ) =ᵐ[μ] (Θ.gv : Ω → ℝ) - ((Θ.aux c).gv : Ω → ℝ) :=
    Lp.coeFn_sub _ _
  filter_upwards [h1, h2, h3, h4, h5, hdY, hrYT, hdg,
    Lp.coeFn_add (-Θ.dY (Θ.aux c) (Fin.last N) + Θ.rYT) (Θ.dg (Θ.aux c)),
    Lp.coeFn_add (-Θ.dY (Θ.aux c) (Fin.last N)) Θ.rYT,
    Lp.coeFn_neg (Θ.dY (Θ.aux c) (Fin.last N))]
    with ω h1 h2 h3 h4 h5 hdY hrYT hdg ha1 ha2 hn
  simp only [h1, ha1, Pi.add_apply, ha2, hn, Pi.neg_apply, hdY, Pi.sub_apply, hrYT, hdg, h2, h3,
    h4, h5]
  ring

theorem aux_Xv_zero : (Θ.aux c).Xv 0 = Θ.Xv 0 := by rw [Θ.aux_Xv c 0, cum_zero, add_zero]

theorem dX_zero_aux : Θπ.dX (Θ.aux c) 0 = -Θ.rX0 Θπ := by
  rw [dX, Θ.aux_Xv_zero c, rX0]; abel

/-- The forward error against `Θπ` through the auxiliary tuple. -/
theorem dX_eq_sub_aux (k : Fin (N + 1)) : Θ.dX Θπ k = Θ.dX (Θ.aux c) k - Θπ.dX (Θ.aux c) k := by
  simp only [dX]; abel

/-- The backward error against `Θπ` through the auxiliary tuple. -/
theorem dY_eq_sub_aux (k : Fin (N + 1)) : Θ.dY Θπ k = Θ.dY (Θ.aux c) k - Θπ.dY (Θ.aux c) k := by
  simp only [dY]; abel

theorem eδZ_eq_aux (i : Fin N) : Θ.eδZ Θπ i = Θπ.eδZ (Θ.aux c) i := by
  unfold eδZ
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change ‖Θ.Z i ω - Θπ.Z i ω‖ ^ 2 = ‖Θπ.Z i ω - Θ.Z i ω‖ ^ 2
  rw [norm_sub_rev]

/-- The martingale error against `Θπ` through the auxiliary tuple. -/
theorem dM_eq_neg_aux (k : Fin (N + 1)) : Θ.dM Θπ k = -Θπ.dM (Θ.aux c) k := by
  simp only [dM]
  change Θ.Mv k - Θπ.Mv k = -(Θπ.Mv k - Θ.Mv k)
  abel

end Aux

end HGridTuple

end APosteriori.CoupledFBSDEJ
