/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorStabilityPert
import APosteriori.CoordGBounds
import APosteriori.CoupledFBSDEJ.HGridCoefficients

/-!
# The `G`-weighted energy of the vector model with Hilbert-valued integrands

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node, and let
`G ∈ ℝ^{m×n}` be the coupling matrix. For an exact vector tuple `Θ` and a perturbed vector tuple
`Θ'`, the `G`-weighted energy of Proposition 3.5,

`E_G = α E|GδX_N|² + β₂ ∑ᵢ τ E|GδXᵢ|² + β₁ ∑ᵢ τ (E|GᵀδYᵢ|² + ∑ₐ E‖(GᵀδZᵢ)ₐ‖²)`,

is read on the mixed tuples — the backward coordinate `c` with the forward half `(G X)_c`, and the
forward coordinate `a` with the backward half `(Gᵀ Y)_a` — and at a Lévy driver with
`H = ℝᵈ × L²(ν)` its last sum is `E|GᵀδZᵢ|²_F + E‖GᵀδUᵢ‖²_{L²(ν)}`. The monotonicity of the
coefficient differences along the two tuples (Assumption 2.5) is stated through the monotone
combinations of the mixed tuples summed over `c`, which are the printed
`⟨δbᵢ, GᵀδYᵢ⟩ + E⟪δsᵢ, GᵀδZᵢ⟫ − ⟨δfᵢ, GδXᵢ⟩`.

The coupling matrix enters the estimates through two inequalities only. With `‖G‖` the operator
norm of `x ↦ G x` on `ℝⁿ`, every `G`-combination of `L²` elements, and pointwise of `H`-valued
integrands, obeys `∑_c ‖(G v)_c‖² ≤ ‖G‖² ∑ₐ ‖vₐ‖²`; this bounds `E|GδX_k|²`, the mixed drift
differences and the mixed defects. The rank inequalities of Assumption 2.4 — `|v|² ≤ c_G |Gᵀv|²`
(Case A, `n ≥ m`) or `|x|² ≤ c_G |Gx|²` (Case B, `m ≥ n`) — hold on every inner product space, and
give `E|δY_k|² ≤ c_G E|GᵀδY_k|²`, `∑_c E‖δZ_{c,i}‖² ≤ c_G ∑ₐ E‖(GᵀδZᵢ)ₐ‖²` and
`E|δX_k|² ≤ c_G E|GδX_k|²`. The bounds are stated for any `g ≥ ‖G‖`.

## Main definitions

* `HVecTuple.dataSq`, `HVecTuple.SX`, `HVecTuple.SY`, `HVecTuple.SZU`, `HVecTuple.Xmax`,
  `HVecTuple.Ymax`, `HVecTuple.errSum` — the aggregates of the stability estimate.
* `HVecTuple.eGX`, `HVecTuple.eGtY`, `HVecTuple.eGtZU`, `HVecTuple.energyG` — the `G`-weighted
  energies.
* `HVecTuple.Bmono`, `HVecTuple.MonotoneDiff` — the monotone combination and Assumption 2.5
  along the two tuples.

## Main statements

* `HVecTuple.mixTuple_dX`, `HVecTuple.mixTuple_db`, `HVecPert.mixPert_χv`,
  `HVecTuple.gtBwdTuple_dY`, `HVecTuple.gtBwdTuple_eδZ` — the mixed tuples through the
  coordinate tuples.
* `sum_integral_norm_sq_le_of_pointwise` — pointwise quadratic inequalities lifted to energies.
* `HVecTuple.eGX_le`, `HVecTuple.sum_norm_mixTuple_db_sq_le`,
  `HVecPert.sum_norm_mixPert_χv_sq_le`, `HVecPert.sum_mixPert_eγ_le` — the operator-norm bounds.
* `HVecTuple.eY_le_of_rankA`, `HVecTuple.eZU_le_of_rankA`, `HVecTuple.eX_le_of_rankB` — the
  rank inequalities in `L²`.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### Energies of finite families -/

/-- A pointwise quadratic inequality between finite families of square-integrable functions with
values in an inner product space holds for their energies. -/
theorem sum_integral_norm_sq_le_of_pointwise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ] {F : ι → Ω → E}
    {F' : κ → Ω → E} (hF : ∀ a, MemLp (F a) 2 μ) (hF' : ∀ b, MemLp (F' b) 2 μ) {K : ℝ}
    (h : ∀ ω, ∑ a, ‖F a ω‖ ^ 2 ≤ K * ∑ b, ‖F' b ω‖ ^ 2) :
    ∑ a, ∫ ω, ‖F a ω‖ ^ 2 ∂μ ≤ K * ∑ b, ∫ ω, ‖F' b ω‖ ^ 2 ∂μ := by
  have hi : ∀ a, Integrable (fun ω => ‖F a ω‖ ^ 2) μ :=
    fun a => (memLp_two_iff_integrable_sq_norm (hF a).1).mp (hF a)
  have hi' : ∀ b, Integrable (fun ω => ‖F' b ω‖ ^ 2) μ :=
    fun b => (memLp_two_iff_integrable_sq_norm (hF' b).1).mp (hF' b)
  rw [← integral_finsetSum Finset.univ fun a _ => hi a,
    ← integral_finsetSum Finset.univ fun b _ => hi' b, ← integral_const_mul]
  exact integral_mono (integrable_finsetSum Finset.univ fun a _ => hi a)
    ((integrable_finsetSum Finset.univ fun b _ => hi' b).const_mul _) h

/-- The operator-norm bound for any `g ≥ ‖G‖`: `∑_c ‖∑ₐ G_{ca} vₐ‖² ≤ g² ∑ₐ ‖vₐ‖²`. -/
theorem sum_norm_sum_smul_sq_le_of_opNorm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {g : ℝ} (hg : ‖GX G‖ ≤ g)
    (v : Fin n → V) : ∑ c, ‖∑ a, G c a • v a‖ ^ 2 ≤ g ^ 2 * ∑ a, ‖v a‖ ^ 2 :=
  (sum_norm_sum_smul_sq_le_opNorm G v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hg 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (Θ Θ' : HVecTuple D n m) (pert : HVecPert D n m)

/-! ### The aggregates -/

section Aggregates

/-- The data of the stability estimate `E|δX₀|² + E|ζ|² + P`. -/
noncomputable def dataSq : ℝ := Θ.eX Θ' 0 + pert.pζ + pert.normSq

/-- The mesh-weighted forward error `∑ᵢ τ E|δXᵢ|²`. -/
noncomputable def SX : ℝ := ∑ i : Fin N, D.τ * Θ.eX Θ' i.castSucc

/-- The mesh-weighted backward error `∑ᵢ τ E|δYᵢ|²`. -/
noncomputable def SY : ℝ := ∑ i : Fin N, D.τ * Θ.eY Θ' i.castSucc

/-- The mesh-weighted integrand error `∑ᵢ τ ∑_c E‖δZ_{c,i}‖²`; at a Lévy driver,
`∑ᵢ τ (E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)})`. -/
noncomputable def SZU : ℝ := ∑ i : Fin N, D.τ * Θ.eZU Θ' i

/-- The maximal forward error `max_k E|δX_k|²`. -/
noncomputable def Xmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (Θ.eX Θ')

/-- The maximal backward error `max_k E|δY_k|²`. -/
noncomputable def Ymax : ℝ := Finset.univ.sup' Finset.univ_nonempty (Θ.eY Θ')

/-- The total error `S = ∑ᵢ τ (E|δXᵢ|² + E|δYᵢ|² + ∑_c E‖δZ_{c,i}‖²)`. -/
noncomputable def errSum : ℝ := ∑ i : Fin N, D.τ * Θ.errNode Θ' i

variable (G : Matrix (Fin m) (Fin n) ℝ)

/-- `E|GδX_k|²`, read on the mixed tuples. -/
noncomputable def eGX (k : Fin (N + 1)) : ℝ :=
  ∑ c, ‖(Θ.mixTuple G c).dX (Θ'.mixTuple G c) k‖ ^ 2

/-- `E|GᵀδY_k|²`, read on the `Gᵀ`-combined backward tuples. -/
noncomputable def eGtY [IsFiniteMeasure μ] (k : Fin (N + 1)) : ℝ :=
  ∑ a, ‖(Θ.gtBwdTuple G a).dY (Θ'.gtBwdTuple G a) k‖ ^ 2

/-- `∑ₐ E‖(GᵀδZᵢ)ₐ‖²`, read on the `Gᵀ`-combined backward tuples; at a Lévy driver,
`E|GᵀδZᵢ|²_F + E‖GᵀδUᵢ‖²_{L²(ν)}`. -/
noncomputable def eGtZU [IsFiniteMeasure μ] (i : Fin N) : ℝ :=
  ∑ a, (Θ.gtBwdTuple G a).eδZ (Θ'.gtBwdTuple G a) i

/-- The `G`-weighted energy
`E_G = α E|GδX_N|² + β₂ ∑ᵢ τ E|GδXᵢ|² + β₁ ∑ᵢ τ (E|GᵀδYᵢ|² + ∑ₐ E‖(GᵀδZᵢ)ₐ‖²)`. -/
noncomputable def energyG [IsFiniteMeasure μ] (α β₁ β₂ : ℝ) : ℝ :=
  α * Θ.eGX Θ' G (Fin.last N) + β₂ * ∑ i : Fin N, D.τ * Θ.eGX Θ' G i.castSucc
    + β₁ * ∑ i : Fin N, D.τ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i)

/-- The monotone combination `Bᵢ = ⟨δbᵢ, GᵀδYᵢ⟩ + E⟪δsᵢ, GᵀδZᵢ⟫ − ⟨δfᵢ, GδXᵢ⟩`, read on the
mixed tuples as `∑_c (⟨(Gδbᵢ)_c, δY_{c,i}⟩ + E⟪(Gδsᵢ)_c, δZ_{c,i}⟫ − ⟨δf_{c,i}, (GδXᵢ)_c⟩)`. -/
noncomputable def Bmono (i : Fin N) : ℝ := ∑ c, (Θ.mixTuple G c).Bmono (Θ'.mixTuple G c) i

/-- Terminal and interior `G`-monotonicity of the coefficient differences along the two tuples
(Assumption 2.5): `α E|GδX_N|² ≤ E⟨GδX_N, δg⟩` and
`Bᵢ ≤ −β₂ E|GδXᵢ|² − β₁ (E|GᵀδYᵢ|² + ∑ₐ E‖(GᵀδZᵢ)ₐ‖²)`. -/
structure MonotoneDiff [IsFiniteMeasure μ] (α β₁ β₂ : ℝ) : Prop where
  terminal : α * Θ.eGX Θ' G (Fin.last N)
    ≤ ∑ c, inner ℝ ((Θ.mixTuple G c).dX (Θ'.mixTuple G c) (Fin.last N))
      ((Θ.mixTuple G c).dg (Θ'.mixTuple G c))
  interior : ∀ i, Θ.Bmono Θ' G i
    ≤ -(β₂ * Θ.eGX Θ' G i.castSucc) - β₁ * (Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i)

end Aggregates

/-! ### Facts about the aggregates -/

section Facts

theorem le_Xmax (k : Fin (N + 1)) : Θ.eX Θ' k ≤ Θ.Xmax Θ' :=
  Finset.le_sup' (Θ.eX Θ') (Finset.mem_univ k)

theorem le_Ymax (k : Fin (N + 1)) : Θ.eY Θ' k ≤ Θ.Ymax Θ' :=
  Finset.le_sup' (Θ.eY Θ') (Finset.mem_univ k)

theorem Xmax_nonneg : 0 ≤ Θ.Xmax Θ' := (Θ.eX_nonneg Θ' 0).trans (Θ.le_Xmax Θ' 0)

theorem Ymax_nonneg : 0 ≤ Θ.Ymax Θ' := (Θ.eY_nonneg Θ' 0).trans (Θ.le_Ymax Θ' 0)

theorem SX_le : Θ.SX Θ' ≤ (N : ℝ) * D.τ * Θ.Xmax Θ' :=
  HGridTuple.sum_mul_le_of_le (D := D) (fun i : Fin N => Θ.eX Θ' i.castSucc) fun i =>
    Θ.le_Xmax Θ' i.castSucc

theorem SY_le : Θ.SY Θ' ≤ (N : ℝ) * D.τ * Θ.Ymax Θ' :=
  HGridTuple.sum_mul_le_of_le (D := D) (fun i : Fin N => Θ.eY Θ' i.castSucc) fun i =>
    Θ.le_Ymax Θ' i.castSucc

theorem SX_nonneg : 0 ≤ Θ.SX Θ' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg D.τ_nonneg (Θ.eX_nonneg Θ' _)

theorem SY_nonneg : 0 ≤ Θ.SY Θ' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg D.τ_nonneg (Θ.eY_nonneg Θ' _)

theorem SZU_nonneg : 0 ≤ Θ.SZU Θ' :=
  Finset.sum_nonneg fun i _ => mul_nonneg D.τ_nonneg (Θ.eZU_nonneg Θ' i)

theorem errSum_eq : Θ.errSum Θ' = Θ.SX Θ' + Θ.SY Θ' + Θ.SZU Θ' := by
  unfold errSum SX SY SZU errNode
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem errSum_nonneg : 0 ≤ Θ.errSum Θ' :=
  Finset.sum_nonneg fun i _ => mul_nonneg D.τ_nonneg (Θ.errNode_nonneg Θ' i)

theorem eX_zero_le_dataSq : Θ.eX Θ' 0 ≤ Θ.dataSq Θ' pert := by
  unfold dataSq; linarith [pert.pζ_nonneg, pert.normSq_nonneg]

theorem pζ_le_dataSq : pert.pζ ≤ Θ.dataSq Θ' pert := by
  unfold dataSq; linarith [Θ.eX_nonneg Θ' 0, pert.normSq_nonneg]

theorem normSq_le_dataSq : pert.normSq ≤ Θ.dataSq Θ' pert := by
  unfold dataSq; linarith [Θ.eX_nonneg Θ' 0, pert.pζ_nonneg]

theorem dataSq_nonneg : 0 ≤ Θ.dataSq Θ' pert := by
  unfold dataSq; linarith [Θ.eX_nonneg Θ' 0, pert.pζ_nonneg, pert.normSq_nonneg]

variable (G : Matrix (Fin m) (Fin n) ℝ)

theorem eGX_nonneg (k : Fin (N + 1)) : 0 ≤ Θ.eGX Θ' G k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eGt_nonneg [IsFiniteMeasure μ] (i : Fin N) :
    0 ≤ Θ.eGtY Θ' G i.castSucc + Θ.eGtZU Θ' G i :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun a _ => (Θ.gtBwdTuple G a).eδZ_nonneg _ i)

end Facts

/-! ### The mixed tuples through the coordinate tuples -/

section Mixed

variable (G : Matrix (Fin m) (Fin n) ℝ)

theorem mixTuple_Xv (c : Fin m) (k : Fin (N + 1)) :
    (Θ.mixTuple G c).Xv k = ∑ a, G c a • (Θ.fwdTuple a).Xv k :=
  toLp_lin (fun a => G c a) (fun a => (Θ.fwd a).X k) (fun a => (Θ.fwd a).memLp_X k) _

theorem mixTuple_bv (c : Fin m) (i : Fin N) :
    (Θ.mixTuple G c).bv i = ∑ a, G c a • (Θ.fwdTuple a).bv i :=
  toLp_lin (fun a => G c a) (fun a => (Θ.fwd a).b i) (fun a => (Θ.fwd a).memLp_b i) _

/-- `(GδX_k)_c = ∑ₐ G_{ca} δX_{a,k}` in `L²`. -/
theorem mixTuple_dX (c : Fin m) (k : Fin (N + 1)) :
    (Θ.mixTuple G c).dX (Θ'.mixTuple G c) k
      = ∑ a, G c a • (Θ.fwdTuple a).dX (Θ'.fwdTuple a) k := by
  unfold HGridTuple.dX
  rw [mixTuple_Xv, mixTuple_Xv, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => (smul_sub _ _ _).symm

/-- `(Gδbᵢ)_c = ∑ₐ G_{ca} δb_{a,i}` in `L²`. -/
theorem mixTuple_db (c : Fin m) (i : Fin N) :
    (Θ.mixTuple G c).db (Θ'.mixTuple G c) i
      = ∑ a, G c a • (Θ.fwdTuple a).db (Θ'.fwdTuple a) i := by
  unfold HGridTuple.db
  rw [mixTuple_bv, mixTuple_bv, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => (smul_sub _ _ _).symm

theorem mixTuple_dY (c : Fin m) (k : Fin (N + 1)) :
    (Θ.mixTuple G c).dY (Θ'.mixTuple G c) k = (Θ.bwdTuple c).dY (Θ'.bwdTuple c) k := rfl

theorem mixTuple_df (c : Fin m) (i : Fin N) :
    (Θ.mixTuple G c).df (Θ'.mixTuple G c) i = (Θ.bwdTuple c).df (Θ'.bwdTuple c) i := rfl

theorem gtBwdTuple_Yv [IsFiniteMeasure μ] (a : Fin n) (k : Fin (N + 1)) :
    (Θ.gtBwdTuple G a).Yv k = ∑ c, G c a • (Θ.bwdTuple c).Yv k :=
  toLp_lin (fun c => G c a) (fun c => (Θ.bwd c).Y k) (fun c => (Θ.bwd c).memLp_Y k) _

/-- `(GᵀδY_k)ₐ = ∑_c G_{ca} δY_{c,k}` in `L²`. -/
theorem gtBwdTuple_dY [IsFiniteMeasure μ] (a : Fin n) (k : Fin (N + 1)) :
    (Θ.gtBwdTuple G a).dY (Θ'.gtBwdTuple G a) k
      = ∑ c, G c a • (Θ.bwdTuple c).dY (Θ'.bwdTuple c) k := by
  unfold HGridTuple.dY
  rw [gtBwdTuple_Yv, gtBwdTuple_Yv, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => (smul_sub _ _ _).symm

/-- `E‖(GᵀδZᵢ)ₐ‖² = E‖∑_c G_{ca} δZ_{c,i}‖²`. -/
theorem gtBwdTuple_eδZ [IsFiniteMeasure μ] (a : Fin n) (i : Fin N) :
    (Θ.gtBwdTuple G a).eδZ (Θ'.gtBwdTuple G a) i
      = ∫ ω, ‖∑ c, G c a • ((Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω)‖ ^ 2 ∂μ := by
  unfold HGridTuple.eδZ
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [gtBwdTuple, HGridTuple.ofHalves, HBackwardData.lin, ← Finset.sum_sub_distrib,
    smul_sub]

end Mixed

end HVecTuple

namespace HVecPert
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (pert : HVecPert D n m)
  (G : Matrix (Fin m) (Fin n) ℝ)

/-- `(Gχᵢ)_c = ∑ₐ G_{ca} χ_{a,i}` in `L²`. -/
theorem mixPert_χv (c : Fin m) (i : Fin N) :
    (pert.mixPert G c).χv i = ∑ a, G c a • (pert.fwdPert a).χv i :=
  toLp_lin (fun a => G c a) (fun a => (pert.fwd a).χ i) (fun a => (pert.fwd a).memLp_χ i) _

theorem mixPert_φv (c : Fin m) (i : Fin N) :
    (pert.mixPert G c).φv i = (pert.bwdPert c).φv i := rfl

variable {G} {g : ℝ} (hg : ‖GX G‖ ≤ g)
include hg

/-- `E|Gχᵢ|² ≤ g² E|χᵢ|²` for `g ≥ ‖G‖`. -/
theorem sum_norm_mixPert_χv_sq_le (i : Fin N) :
    ∑ c, ‖(pert.mixPert G c).χv i‖ ^ 2 ≤ g ^ 2 * pert.pχ i := by
  unfold pχ
  simp only [mixPert_χv]
  exact sum_norm_sum_smul_sq_le_of_opNorm_le hg _

/-- `∑_c E‖(Gγᵢ)_c‖² ≤ g² ∑ₐ E‖γ_{a,i}‖²` for `g ≥ ‖G‖`. -/
theorem sum_mixPert_eγ_le (i : Fin N) :
    ∑ c, (pert.mixPert G c).eγ i ≤ g ^ 2 * pert.pγ i := by
  change ∑ c, ∫ ω, ‖∑ a, G c a • (pert.fwd a).γ i ω‖ ^ 2 ∂μ
    ≤ g ^ 2 * ∑ a, ∫ ω, ‖(pert.fwd a).γ i ω‖ ^ 2 ∂μ
  exact sum_integral_norm_sq_le_of_pointwise
    (F := fun c ω => ∑ a, G c a • (pert.fwd a).γ i ω) (F' := fun a => (pert.fwd a).γ i)
    (fun c => memLp_finsetSum Finset.univ fun a _ => ((pert.fwd a).memLp_γ i).const_smul (G c a))
    (fun a => (pert.fwd a).memLp_γ i)
    (fun ω => sum_norm_sum_smul_sq_le_of_opNorm_le hg fun a => (pert.fwd a).γ i ω)

end HVecPert

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (Θ Θ' : HVecTuple D n m)

/-! ### The operator-norm bounds -/

section OpNorm

variable {G : Matrix (Fin m) (Fin n) ℝ} {g : ℝ} (hg : ‖GX G‖ ≤ g)
include hg

/-- `E|GδX_k|² ≤ g² E|δX_k|²` for `g ≥ ‖G‖`. -/
theorem eGX_le (k : Fin (N + 1)) : Θ.eGX Θ' G k ≤ g ^ 2 * Θ.eX Θ' k := by
  unfold eGX eX
  simp only [mixTuple_dX]
  exact sum_norm_sum_smul_sq_le_of_opNorm_le hg _

/-- `E|Gδbᵢ|² ≤ g² E|δbᵢ|²` for `g ≥ ‖G‖`. -/
theorem sum_norm_mixTuple_db_sq_le (i : Fin N) :
    ∑ c, ‖(Θ.mixTuple G c).db (Θ'.mixTuple G c) i‖ ^ 2
      ≤ g ^ 2 * ∑ a, ‖(Θ.fwdTuple a).db (Θ'.fwdTuple a) i‖ ^ 2 := by
  simp only [mixTuple_db]
  exact sum_norm_sum_smul_sq_le_of_opNorm_le hg _

end OpNorm

/-! ### The rank inequalities in `L²` -/

section Rank

variable {G : Matrix (Fin m) (Fin n) ℝ} {cG : ℝ}

/-- Case A: `E|δY_k|² ≤ c_G E|GᵀδY_k|²`. -/
theorem eY_le_of_rankA [IsFiniteMeasure μ] (hA : VecTuple.RankA G cG) (k : Fin (N + 1)) :
    Θ.eY Θ' k ≤ cG * Θ.eGtY Θ' G k := by
  unfold eY eGtY
  simp only [gtBwdTuple_dY]
  exact hA.sum_norm_sq_le _

/-- Case A: `∑_c E‖δZ_{c,i}‖² ≤ c_G ∑ₐ E‖(GᵀδZᵢ)ₐ‖²`; at a Lévy driver,
`E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)} ≤ c_G (E|GᵀδZᵢ|²_F + E‖GᵀδUᵢ‖²_{L²(ν)})`. -/
theorem eZU_le_of_rankA [IsFiniteMeasure μ] (hA : VecTuple.RankA G cG) (i : Fin N) :
    Θ.eZU Θ' i ≤ cG * Θ.eGtZU Θ' G i := by
  unfold eZU eGtZU
  simp only [gtBwdTuple_eδZ]
  exact sum_integral_norm_sq_le_of_pointwise
    (fun c => ((Θ.bwd c).memLp_Z i).sub ((Θ'.bwd c).memLp_Z i))
    (fun a => memLp_finsetSum Finset.univ fun c _ =>
      (((Θ.bwd c).memLp_Z i).sub ((Θ'.bwd c).memLp_Z i)).const_smul (G c a))
    (fun ω => hA.sum_norm_sq_le fun c => (Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω)

/-- Case B: `E|δX_k|² ≤ c_G E|GδX_k|²`. -/
theorem eX_le_of_rankB (hB : VecTuple.RankB G cG) (k : Fin (N + 1)) :
    Θ.eX Θ' k ≤ cG * Θ.eGX Θ' G k := by
  unfold eX eGX
  simp only [mixTuple_dX]
  exact hB.sum_norm_sq_le _

end Rank

end HVecTuple

end APosteriori.CoupledFBSDEJ
