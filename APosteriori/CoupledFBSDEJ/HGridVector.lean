/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridPertHalves

/-!
# The vector-valued discrete model with Hilbert-valued integrands

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node. A grid tuple
with `n` forward and `m` backward coordinates is a family of forward halves and a family of
backward halves with `H`-valued integrands over common drivers. At a Lévy driver with
`H = ℝᵈ × L²(ν)`, the integrand of the backward coordinate `c` is the pair `(Z_{c·}, U_c)` of the
`c`-th row of `Z ∈ ℝ^{m×d}` and the `c`-th coordinate of `U ∈ L²(ν; ℝᵐ)`, and the forward
integrand of the forward coordinate `a` is `(σ_{a·}, h_a)`. The coordinate tuples — a forward
coordinate with the zero backward half, a backward coordinate with the zero forward half — are
grid tuples with `H`-valued integrands, and the Euler relations of the vector tuple are the
relations of its coordinate tuples. The coupling matrix `G ∈ ℝ^{m×n}` enters through the mixed
tuples: the backward coordinate `c` with the forward half `(G X)_c`, and the forward coordinate
`a` with the backward half `(Gᵀ Y)_a`.

The error energies, the residuals and the a-posteriori record of a vector candidate against an
exact vector solution are the sums over the coordinates of those of the coordinate tuples. For
integrands in `HB × HJ` with the `L²` product norm the integrand energy splits into its first and
second components, at a Lévy driver the Brownian energy `E|δZᵢ|²_F` and the jump energy
`E‖δUᵢ‖²_{L²(ν)}`, and these are the `Apost.eδZ` and `Apost.eδU` fields of the record. The residual
bounds of the coordinate tuples, summed over the coordinates, and the Lipschitz bounds on the vector
coefficient differences give the tuple-level form of the efficiency estimate of Theorem 4.1(i),
`Eπ ≤ C_eff(L, Nτ) Dπ`, with the constant `GridTuple.effConst`: it depends on the constant `L` of
the squared Lipschitz bounds and the horizon `Nτ` only.

## Main definitions

* `HVecTuple`, `HVecTuple.fwdTuple`, `HVecTuple.bwdTuple`, `HVecTuple.mixTuple`,
  `HVecTuple.gtBwdTuple` — the vector tuple and its coordinate and mixed tuples.
* `HVecTuple.IsScheme` — the Euler scheme of the vector tuple.
* `HVecTuple.eX`, `HVecTuple.eY`, `HVecTuple.eZU`, `HVecTuple.eMN`, `HVecTuple.errNode` — the
  error energies.
* `HVecTuple.eZ`, `HVecTuple.eU` — the Brownian and jump energies, for integrands in a product.
* `HVecTuple.apostOf` — the a-posteriori record of a vector candidate against an exact vector
  solution.
* `HVecTuple.LipschitzDiff` — the Lipschitz bounds on the vector coefficient differences.

## Main statements

* `HVecTuple.IsScheme.fwdTuple`, `HVecTuple.IsScheme.bwdTuple`, `HVecTuple.IsScheme.mixTuple` —
  the Euler scheme on the coordinate tuples and on the mixed tuples `(G X)_c`.
* `HVecTuple.eZ_add_eU` — the Brownian and jump energies add up to the integrand energy.
* `HVecTuple.efficiency` — the tuple-level form of Theorem 4.1(i), `Eπ ≤ C_eff(L, Nτ) Dπ`.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

variable (D : HGridDrivers μ N H) in
/-- A vector-valued grid tuple with `H`-valued integrands: `n` forward coordinates and `m`
backward coordinates over common drivers. -/
structure HVecTuple (n m : ℕ) where
  /-- The forward coordinates. -/
  fwd : Fin n → HForwardData D
  /-- The backward coordinates. -/
  bwd : Fin m → HBackwardData D

namespace HVecTuple
open APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (Θ Θπ : HVecTuple D n m)

/-- The grid tuple of the forward coordinate `a`, with the zero backward half. -/
def fwdTuple (a : Fin n) : HGridTuple D := HGridTuple.ofHalves (Θ.fwd a) HBackwardData.zero

/-- The grid tuple of the backward coordinate `c`, with the zero forward half. -/
def bwdTuple (c : Fin m) : HGridTuple D := HGridTuple.ofHalves HForwardData.zero (Θ.bwd c)

/-- The grid tuple of the backward coordinate `c` with the forward half `(G X)_c`. -/
noncomputable def mixTuple (G : Matrix (Fin m) (Fin n) ℝ) (c : Fin m) : HGridTuple D :=
  HGridTuple.ofHalves (HForwardData.lin (fun a => G c a) Θ.fwd) (Θ.bwd c)

/-- The grid tuple with the backward half `(Gᵀ Y)_a` and the zero forward half. -/
noncomputable def gtBwdTuple [IsFiniteMeasure μ] (G : Matrix (Fin m) (Fin n) ℝ) (a : Fin n) :
    HGridTuple D :=
  HGridTuple.ofHalves HForwardData.zero (HBackwardData.lin (fun c => G c a) Θ.bwd)

/-- The vector tuple solves the discrete Euler scheme: every forward coordinate satisfies the
forward relation and every backward coordinate the backward relation and the terminal
condition. -/
structure IsScheme : Prop where
  fwd : ∀ a, (Θ.fwd a).IsScheme
  bwd : ∀ c, (Θ.bwd c).IsScheme

variable {Θ}

/-- Each forward coordinate of a solution of the scheme solves the scalar scheme. -/
theorem IsScheme.fwdTuple (h : Θ.IsScheme) (a : Fin n) : (Θ.fwdTuple a).IsScheme :=
  (HGridTuple.isScheme_ofHalves_iff _ _).mpr ⟨h.fwd a, HBackwardData.isScheme_zero⟩

/-- Each backward coordinate of a solution of the scheme solves the scalar scheme. -/
theorem IsScheme.bwdTuple (h : Θ.IsScheme) (c : Fin m) : (Θ.bwdTuple c).IsScheme :=
  (HGridTuple.isScheme_ofHalves_iff _ _).mpr ⟨HForwardData.isScheme_zero, h.bwd c⟩

/-- Each coupled coordinate of a solution of the scheme solves the scalar scheme. -/
theorem IsScheme.mixTuple (h : Θ.IsScheme) (G : Matrix (Fin m) (Fin n) ℝ) (c : Fin m) :
    (Θ.mixTuple G c).IsScheme :=
  (HGridTuple.isScheme_ofHalves_iff _ _).mpr ⟨HForwardData.IsScheme.lin h.fwd, h.bwd c⟩

variable (Θ)

/-! ### Error energies -/

/-- The forward error energy `E|δXₖ|² = ∑ₐ ‖δX_{a,k}‖²`. -/
noncomputable def eX (k : Fin (N + 1)) : ℝ := ∑ a, ‖(Θ.fwdTuple a).dX (Θπ.fwdTuple a) k‖ ^ 2

/-- The backward error energy `E|δYₖ|² = ∑_c ‖δY_{c,k}‖²`. -/
noncomputable def eY (k : Fin (N + 1)) : ℝ := ∑ c, ‖(Θ.bwdTuple c).dY (Θπ.bwdTuple c) k‖ ^ 2

/-- The integrand error energy `∑_c E‖δZ_{c,i}‖²`; at a Lévy driver,
`E[|δZᵢ|²_F + ‖δUᵢ‖²_{L²(ν)}]`. -/
noncomputable def eZU (i : Fin N) : ℝ := ∑ c, (Θ.bwdTuple c).eδZ (Θπ.bwdTuple c) i

/-- The terminal martingale error energy `E|δM_N|²`. -/
noncomputable def eMN : ℝ := ∑ c, ‖(Θ.bwdTuple c).dM (Θπ.bwdTuple c) (Fin.last N)‖ ^ 2

/-- The error energy at a node, `E|δXᵢ|² + E|δYᵢ|² + ∑_c E‖δZ_{c,i}‖²`. -/
noncomputable def errNode (i : Fin N) : ℝ :=
  Θ.eX Θπ i.castSucc + Θ.eY Θπ i.castSucc + Θ.eZU Θπ i

theorem eX_nonneg (k : Fin (N + 1)) : 0 ≤ Θ.eX Θπ k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eY_nonneg (k : Fin (N + 1)) : 0 ≤ Θ.eY Θπ k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eZU_nonneg (i : Fin N) : 0 ≤ Θ.eZU Θπ i :=
  Finset.sum_nonneg fun c _ => (Θ.bwdTuple c).eδZ_nonneg (Θπ.bwdTuple c) i

theorem eMN_nonneg : 0 ≤ Θ.eMN Θπ := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem errNode_nonneg (i : Fin N) : 0 ≤ Θ.errNode Θπ i :=
  add_nonneg (add_nonneg (Θ.eX_nonneg Θπ _) (Θ.eY_nonneg Θπ _)) (Θ.eZU_nonneg Θπ i)

/-- The squared Lipschitz bounds on the vector coefficient differences along the two tuples,
with constant `L`, in terms of the error energies at the same node: the drift energy
`∑ₐ ‖δb_{a,i}‖²`, the forward-integrand energy `∑ₐ E‖δs_{a,i}‖²` and the driver energy
`∑_c ‖δf_{c,i}‖²` by `L` times the node energy, and the terminal energy `∑_c ‖δg_c‖²` by `L`
times the terminal forward energy. -/
structure LipschitzDiff (L : ℝ) : Prop where
  b : ∀ i, ∑ a, ‖(Θ.fwdTuple a).db (Θπ.fwdTuple a) i‖ ^ 2 ≤ L * Θ.errNode Θπ i
  s : ∀ i, ∑ a, (Θ.fwdTuple a).eδs (Θπ.fwdTuple a) i ≤ L * Θ.errNode Θπ i
  f : ∀ i, ∑ c, ‖(Θ.bwdTuple c).df (Θπ.bwdTuple c) i‖ ^ 2 ≤ L * Θ.errNode Θπ i
  g : ∑ c, ‖(Θ.bwdTuple c).dg (Θπ.bwdTuple c)‖ ^ 2 ≤ L * Θ.eX Θπ (Fin.last N)

/-- A sum over the coordinates of mesh-weighted node sums, reindexed. -/
theorem sum_sum_mul_comm {ι : Type*} [Fintype ι] (C : ι → Fin N → ℝ) :
    ∑ a, ∑ j, D.τ * C a j = ∑ j, D.τ * ∑ a, C a j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]

end HVecTuple

/-! ### The Brownian and jump energies and the a-posteriori record -/

namespace HVecTuple
open APosteriori

variable {HB HJ : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
  [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ] {D : HGridDrivers μ N (WithLp 2 (HB × HJ))}
  {n m : ℕ} (Θ Θπ : HVecTuple D n m)

/-- The energy `∑_c E‖(δZ_{c,i})₁‖²` of the first integrand components; at a Lévy driver the
Brownian-integrand error energy `E|δZᵢ|²_F`. -/
noncomputable def eZ (i : Fin N) : ℝ :=
  ∑ c, ∫ ω, ‖((Θ.bwd c).Z i ω - (Θπ.bwd c).Z i ω).fst‖ ^ 2 ∂μ

/-- The energy `∑_c E‖(δZ_{c,i})₂‖²` of the second integrand components; at a Lévy driver the
jump-integrand error energy `E‖δUᵢ‖²_{L²(ν)}`. -/
noncomputable def eU (i : Fin N) : ℝ :=
  ∑ c, ∫ ω, ‖((Θ.bwd c).Z i ω - (Θπ.bwd c).Z i ω).snd‖ ^ 2 ∂μ

/-- The Brownian and jump energies add up to the integrand energy. -/
theorem eZ_add_eU (i : Fin N) : Θ.eZ Θπ i + Θ.eU Θπ i = Θ.eZU Θπ i := by
  unfold eZ eU eZU
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ =>
    ((Θ.bwdTuple c).eδZ_eq_integral_fst_add_snd (Θπ.bwdTuple c) i).symm

/-- The a-posteriori energy record of a vector candidate against an exact vector solution: every
field the sum over the coordinates of the one of the coordinate tuples, with the integrand
energy split into the Brownian energy `Apost.eδZ` and the jump energy `Apost.eδU`. -/
noncomputable def apostOf : Apost N where
  τ := D.τ
  eδX := Θ.eX Θπ
  eδY := Θ.eY Θπ
  eδZ := Θ.eZ Θπ
  eδU := Θ.eU Θπ
  eδMN := Θ.eMN Θπ
  erX0 := ∑ a, ‖(Θ.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2
  erYT := ∑ c, ‖(Θ.bwdTuple c).rYT‖ ^ 2
  eCX i := ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2
  eCY i := ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2
  eρX i := ∑ a, ‖(Θ.fwdTuple a).ρX i‖ ^ 2
  eρY i := ∑ c, ‖(Θ.bwdTuple c).ρY i‖ ^ 2

/-! ### Efficiency -/

section Efficiency

/-- The components of the true discrete error are bounded by it. -/
theorem le_Dpi :
    (∀ k, Θ.eX Θπ k ≤ (Θ.apostOf Θπ).Dpi) ∧ (∀ k, Θ.eY Θπ k ≤ (Θ.apostOf Θπ).Dpi)
      ∧ (∑ i, D.τ * Θ.eZU Θπ i) ≤ (Θ.apostOf Θπ).Dpi
      ∧ Θ.eMN Θπ ≤ (Θ.apostOf Θπ).Dpi ∧ 0 ≤ (Θ.apostOf Θπ).Dpi := by
  have hD : (Θ.apostOf Θπ).Dpi
      = Finset.univ.sup' Finset.univ_nonempty (Θ.eX Θπ)
        + Finset.univ.sup' Finset.univ_nonempty (Θ.eY Θπ)
        + (∑ i, D.τ * (Θ.eZ Θπ i + Θ.eU Θπ i)) + Θ.eMN Θπ := rfl
  simp only [eZ_add_eU] at hD
  have hX : ∀ k, Θ.eX Θπ k ≤ Finset.univ.sup' Finset.univ_nonempty (Θ.eX Θπ) :=
    fun k => Finset.le_sup' (Θ.eX Θπ) (Finset.mem_univ k)
  have hY : ∀ k, Θ.eY Θπ k ≤ Finset.univ.sup' Finset.univ_nonempty (Θ.eY Θπ) :=
    fun k => Finset.le_sup' (Θ.eY Θπ) (Finset.mem_univ k)
  have hX0 := (Θ.eX_nonneg Θπ 0).trans (hX 0)
  have hY0 := (Θ.eY_nonneg Θπ 0).trans (hY 0)
  have hZU : 0 ≤ ∑ i, D.τ * Θ.eZU Θπ i :=
    Finset.sum_nonneg fun i _ => mul_nonneg D.τ_nonneg (Θ.eZU_nonneg Θπ i)
  have hM := Θ.eMN_nonneg Θπ
  rw [hD]
  exact ⟨fun k => by linarith [hX k], fun k => by linarith [hY k], by linarith, by linarith,
    by linarith⟩

/-- The mesh-weighted sum of the error energies at the nodes is bounded by `(2T + 1) Dπ`,
`T = N τ`. -/
theorem sum_errNode_le :
    ∑ j, D.τ * Θ.errNode Θπ j ≤ (2 * ((N : ℝ) * D.τ) + 1) * (Θ.apostOf Θπ).Dpi := by
  obtain ⟨hX, hY, hZU, -, -⟩ := Θ.le_Dpi Θπ
  have h1 := HGridTuple.sum_mul_le_of_le (D := D) (fun j : Fin N => Θ.eX Θπ j.castSucc)
    fun j => hX j.castSucc
  have h2 := HGridTuple.sum_mul_le_of_le (D := D) (fun j : Fin N => Θ.eY Θπ j.castSucc)
    fun j => hY j.castSucc
  have hsplit : ∑ j : Fin N, D.τ * Θ.errNode Θπ j
      = ∑ j : Fin N, D.τ * Θ.eX Θπ j.castSucc + ∑ j : Fin N, D.τ * Θ.eY Θπ j.castSucc
        + ∑ j : Fin N, D.τ * Θ.eZU Θπ j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold errNode; ring
  rw [hsplit]
  linarith

/-- A family bounded by the Lipschitz right-hand side has mesh-weighted sum `≤ L (2T + 1) Dπ`. -/
theorem sum_le_of_lipBound {L : ℝ} (hL : 0 ≤ L) (F : Fin N → ℝ)
    (hF : ∀ j, F j ≤ L * Θ.errNode Θπ j) :
    ∑ j, D.τ * F j ≤ L * (2 * ((N : ℝ) * D.τ) + 1) * (Θ.apostOf Θπ).Dpi := by
  have h := Θ.sum_errNode_le Θπ
  calc ∑ j, D.τ * F j ≤ ∑ j, D.τ * (L * Θ.errNode Θπ j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hF j) D.τ_nonneg
    _ = L * ∑ j, D.τ * Θ.errNode Θπ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ L * ((2 * ((N : ℝ) * D.τ) + 1) * (Θ.apostOf Θπ).Dpi) := mul_le_mul_of_nonneg_left h hL
    _ = L * (2 * ((N : ℝ) * D.τ) + 1) * (Θ.apostOf Θπ).Dpi := by ring

/-- The initial residual is bounded by the true discrete error. -/
theorem erX0_le : (Θ.apostOf Θπ).erX0 ≤ (Θ.apostOf Θπ).Dpi := (Θ.le_Dpi Θπ).1 0

/-- The terminal residual against an exact solution: `E|rʸ_T|² ≤ 2 (1 + L) Dπ`. -/
theorem erYT_le (hπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L) (hLip : Θ.LipschitzDiff Θπ L) :
    (Θ.apostOf Θπ).erYT ≤ 2 * (1 + L) * (Θ.apostOf Θπ).Dpi := by
  obtain ⟨hX, hY, -, -, hD0⟩ := Θ.le_Dpi Θπ
  have h1 : ∑ c, ‖(Θ.bwdTuple c).rYT‖ ^ 2
      ≤ ∑ c, 2 * (‖(Θ.bwdTuple c).dY (Θπ.bwdTuple c) (Fin.last N)‖ ^ 2
        + ‖(Θ.bwdTuple c).dg (Θπ.bwdTuple c)‖ ^ 2) :=
    Finset.sum_le_sum fun c _ =>
      (Θ.bwdTuple c).norm_rYT_sq_le_raw (Θπ.bwdTuple c) (hπ.bwdTuple c)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
  change ∑ c, ‖(Θ.bwdTuple c).rYT‖ ^ 2 ≤ _
  have h2 := hLip.g
  have h3 := hX (Fin.last N)
  have h4 := hY (Fin.last N)
  have h5 : L * Θ.eX Θπ (Fin.last N) ≤ L * (Θ.apostOf Θπ).Dpi :=
    mul_le_mul_of_nonneg_left h3 hL
  unfold eY at h4
  linarith

/-- The cumulative forward residual against an exact solution:
`E|Cˣᵢ|² ≤ 4 (2 + (T + 1) (2T + 1) L) Dπ`. -/
theorem eCX_le (hπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L) (hLip : Θ.LipschitzDiff Θπ L)
    (i : Fin N) :
    (Θ.apostOf Θπ).eCX i
      ≤ 4 * (2 + ((N : ℝ) * D.τ + 1) * (2 * ((N : ℝ) * D.τ) + 1) * L) * (Θ.apostOf Θπ).Dpi := by
  obtain ⟨hX, -, -, -, hD0⟩ := Θ.le_Dpi Θπ
  have hT : 0 ≤ (N : ℝ) * D.τ := mul_nonneg (Nat.cast_nonneg _) D.τ_nonneg
  have h1 : ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2
      ≤ ∑ a, 4 * (‖(Θ.fwdTuple a).dX (Θπ.fwdTuple a) i.succ‖ ^ 2
        + ‖(Θ.fwdTuple a).dX (Θπ.fwdTuple a) 0‖ ^ 2
        + (N : ℝ) * D.τ * ∑ j, D.τ * ‖(Θ.fwdTuple a).db (Θπ.fwdTuple a) j‖ ^ 2
        + ∑ j, D.τ * (Θ.fwdTuple a).eδs (Θπ.fwdTuple a) j) :=
    Finset.sum_le_sum fun a _ =>
      (Θ.fwdTuple a).norm_CX_sq_le_raw (Θπ.fwdTuple a) (hπ.fwdTuple a) i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_sum_mul_comm, sum_sum_mul_comm] at h1
  change ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2 ≤ _
  have hb := Θ.sum_le_of_lipBound Θπ hL
    (fun j => ∑ a, ‖(Θ.fwdTuple a).db (Θπ.fwdTuple a) j‖ ^ 2) hLip.b
  have hs := Θ.sum_le_of_lipBound Θπ hL
    (fun j => ∑ a, (Θ.fwdTuple a).eδs (Θπ.fwdTuple a) j) hLip.s
  have hTb := mul_le_mul_of_nonneg_left hb hT
  have hXs := hX i.succ
  have hX0 := hX 0
  unfold eX at hXs hX0
  linarith

/-- The cumulative backward residual against an exact solution:
`E|Cʸᵢ|² ≤ 4 (5 + 2T (2T + 1) L) Dπ`. -/
theorem eCY_le [IsProbabilityMeasure μ] (hπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θπ L) (i : Fin N) :
    (Θ.apostOf Θπ).eCY i
      ≤ 4 * (5 + 2 * ((N : ℝ) * D.τ) * (2 * ((N : ℝ) * D.τ) + 1) * L) * (Θ.apostOf Θπ).Dpi := by
  obtain ⟨-, hY, hZU, hM, hD0⟩ := Θ.le_Dpi Θπ
  have hT : 0 ≤ (N : ℝ) * D.τ := mul_nonneg (Nat.cast_nonneg _) D.τ_nonneg
  have h1 : ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2
      ≤ ∑ c, 4 * (‖(Θ.bwdTuple c).dY (Θπ.bwdTuple c) i.succ‖ ^ 2
        + ‖(Θ.bwdTuple c).dY (Θπ.bwdTuple c) 0‖ ^ 2
        + 2 * ((N : ℝ) * D.τ * ∑ j, D.τ * ‖(Θ.bwdTuple c).df (Θπ.bwdTuple c) j‖ ^ 2
          + ∑ j, D.τ * (Θ.bwdTuple c).eδZ (Θπ.bwdTuple c) j)
        + ‖(Θ.bwdTuple c).dM (Θπ.bwdTuple c) (Fin.last N)‖ ^ 2) :=
    Finset.sum_le_sum fun c _ =>
      (Θ.bwdTuple c).norm_CY_sq_le_raw (Θπ.bwdTuple c) (hπ.bwdTuple c) i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sum_mul_comm,
    sum_sum_mul_comm] at h1
  change ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2 ≤ _
  have hf := Θ.sum_le_of_lipBound Θπ hL
    (fun j => ∑ c, ‖(Θ.bwdTuple c).df (Θπ.bwdTuple c) j‖ ^ 2) hLip.f
  have hTf := mul_le_mul_of_nonneg_left hf hT
  have hYs := hY i.succ
  have hY0 := hY 0
  unfold eY at hYs hY0
  unfold eMN at hM
  unfold eZU at hZU
  linarith

/-- Efficiency of the a posteriori estimator in the vector model with `H`-valued integrands, the
tuple-level form of Theorem 4.1(i): `Eπ ≤ C_eff(L, Nτ) Dπ` on any grid, for a vector candidate
against an exact vector solution under the squared Lipschitz bounds on the vector coefficient
differences, with
`C_eff(L, T) = 1 + 2 (1 + L) + 4 (2 + (T + 1) (2T + 1) L) + 4 (5 + 2T (2T + 1) L)`. -/
theorem efficiency [IsProbabilityMeasure μ] [NeZero N] (hπ : Θπ.IsScheme) {L : ℝ}
    (hL : 0 ≤ L) (hLip : Θ.LipschitzDiff Θπ L) :
    (Θ.apostOf Θπ).Epi ≤ GridTuple.effConst L ((N : ℝ) * D.τ) * (Θ.apostOf Θπ).Dpi := by
  have hE : (Θ.apostOf Θπ).Epi = (Θ.apostOf Θπ).erX0 + (Θ.apostOf Θπ).erYT
      + Finset.univ.sup' Finset.univ_nonempty (Θ.apostOf Θπ).eCX
      + Finset.univ.sup' Finset.univ_nonempty (Θ.apostOf Θπ).eCY := rfl
  have h1 := Θ.erX0_le Θπ
  have h2 := Θ.erYT_le Θπ hπ hL hLip
  have h3 : Finset.univ.sup' Finset.univ_nonempty (Θ.apostOf Θπ).eCX
      ≤ 4 * (2 + ((N : ℝ) * D.τ + 1) * (2 * ((N : ℝ) * D.τ) + 1) * L) * (Θ.apostOf Θπ).Dpi :=
    Finset.sup'_le _ _ fun i _ => Θ.eCX_le Θπ hπ hL hLip i
  have h4 : Finset.univ.sup' Finset.univ_nonempty (Θ.apostOf Θπ).eCY
      ≤ 4 * (5 + 2 * ((N : ℝ) * D.τ) * (2 * ((N : ℝ) * D.τ) + 1) * L) * (Θ.apostOf Θπ).Dpi :=
    Finset.sup'_le _ _ fun i _ => Θ.eCY_le Θπ hπ hL hLip i
  rw [hE, GridTuple.effConst]
  linarith

end Efficiency

end HVecTuple

end APosteriori.CoupledFBSDEJ
