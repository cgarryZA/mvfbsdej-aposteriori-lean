/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorStabilityMesh
import APosteriori.CoupledFBSDEJ.HGridReliability

/-!
# The scheme-following tuple of a vector candidate with Hilbert-valued integrands

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node. A vector
candidate `Θ` with `n` forward and `m` backward coordinates, which need not solve the Euler
scheme, determines its scheme-following vector tuple `Θ̄` coordinate by coordinate. On the
forward coordinate `a` the state is re-stepped from the candidate's initial value with the
candidate's drift and `H`-valued forward integrand, `X̄_{a,k} = X_{a,0} + ∑_{j<k} (τ b_{a,j} +
Iⱼ s_{a,j})`; on the backward coordinate `c` with the candidate's driver, integrand and
martingale, `Ȳ_{c,k} = Y_{c,0} + ∑_{j<k} (−τ f_{c,j} + Iⱼ Z_{c,j} + ΔM_{c,j})`. The integrands and
the martingale parts are kept, and the coefficient fields are read with coefficient values `c`
along `Θ̄`. At a Lévy driver with `H = ℝᵈ × L²(ν)`, the integrand of the backward coordinate `c`
is the pair `(Z_{c·}, U_c)` and the forward integrand of the forward coordinate `a` is
`(σ_{a·}, h_a)`, so the Brownian and the jump integrands are both kept.

The scheme-following tuple solves the Euler scheme perturbed by the coefficient defects
`χ_a = b_a − c.b_a`, the `H`-valued `γ_a = s_a − c.s_a`, `φ_c = c.f_c − f_c` and the terminal
defects `ζ_c = Ȳ_{c,N} − c.g_c`, and the gap between the candidate and its scheme-following tuple
is the cumulative residual path of each coordinate. Under the vector Lipschitz bounds of the
candidate against `Θ̄`, the perturbation norm and the terminal-defect energy are controlled by the
maximal cumulative residual energies `max_i E|Cˣᵢ|² = max_i ∑ₐ E|Cˣ_{a,i}|²` and `max_i E|Cʸᵢ|²`:
`P ≤ 3 L T (max E|Cˣ|² + max E|Cʸ|²)` and `E|ζ|² ≤ 4 (max E|Cʸ|² + E|rʸ_T|² + L max E|Cˣ|²)`,
`T = N τ`. With the triangle inequality through `Θ̄`, a stability estimate of an exact vector
solution against `Θ̄` with constant `C` bounds the error of the candidate by
`4 + 2 C (9 + 4L + 6LT)` times `E|rˣ₀|² + E|rʸ_T|² + max E|Cˣ|² + max E|Cʸ|²`.

## Main definitions

* `HFwdCoeff`, `HBwdCoeff`, `HCoeffData.ofHalves` — the halves of the coefficient values.
* `HPerturbation.fwdHalf`, `HPerturbation.bwdHalf` — the halves of perturbation data.
* `HVecCoeffData` — coefficient values along a vector tuple.
* `HVecTuple.aux`, `HVecTuple.auxPert` — the scheme-following tuple of a vector candidate and
  its perturbation data.
* `HVecTuple.cX`, `HVecTuple.cY` — the maximal cumulative residual energies.

## Main statements

* `HVecTuple.aux_isPerturbedScheme` — the scheme-following tuple solves the perturbed scheme.
* `HVecTuple.eX_aux_le`, `HVecTuple.eY_aux_le` — the gap to the scheme-following tuple.
* `HVecTuple.normSq_auxPert_le`, `HVecTuple.pζ_auxPert_le` — the perturbation data through the
  residuals.
* `HVecTuple.error_le_of_stability` — the error of a candidate from a stability estimate along
  its scheme-following tuple.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### Halves of the coefficient values -/

variable (D : HGridDrivers μ N H) in
/-- The forward coefficient values along a tuple with `H`-valued integrands: the drift and the
`H`-valued forward integrand at each node, square-integrable and adapted. -/
structure HFwdCoeff where
  /-- The drift values. -/
  b : Fin N → Ω → ℝ
  /-- The forward integrand values. -/
  s : Fin N → Ω → H
  memLp_b : ∀ i, MemLp (b i) 2 μ
  adapted_b : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (b i)
  memLp_s : ∀ i, MemLp (s i) 2 μ
  adapted_s : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (s i)

variable (D : HGridDrivers μ N H) in
/-- The backward coefficient values along a tuple: the driver at each node and the terminal
value, square-integrable and adapted. -/
structure HBwdCoeff where
  /-- The driver values. -/
  f : Fin N → Ω → ℝ
  /-- The terminal value. -/
  g : Ω → ℝ
  memLp_f : ∀ i, MemLp (f i) 2 μ
  adapted_f : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (f i)
  memLp_g : MemLp g 2 μ
  adapted_g : StronglyMeasurable[D.ℱ (Fin.last N)] g

variable {D : HGridDrivers μ N H}

/-- The coefficient values assembled from their halves. -/
def HCoeffData.ofHalves (cF : HFwdCoeff D) (cB : HBwdCoeff D) : HCoeffData D :=
  ⟨cF.b, cF.s, cB.f, cB.g, cF.memLp_b, cF.adapted_b, cF.memLp_s, cF.adapted_s, cB.memLp_f,
    cB.adapted_f, cB.memLp_g, cB.adapted_g⟩

/-- The zero forward coefficient values. -/
def HFwdCoeff.zero : HFwdCoeff D :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ => MemLp.zero, fun _ => stronglyMeasurable_const,
    fun _ => MemLp.zero, fun _ => stronglyMeasurable_const⟩

/-- The zero backward coefficient values. -/
def HBwdCoeff.zero : HBwdCoeff D :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ => MemLp.zero, fun _ => stronglyMeasurable_const, MemLp.zero,
    stronglyMeasurable_const⟩

/-- The forward defects of perturbation data. -/
def HPerturbation.fwdHalf (P : HPerturbation D) : HFwdPert D :=
  ⟨P.χ, P.γ, P.memLp_χ, P.adapted_χ, P.memLp_γ, P.adapted_γ⟩

/-- The backward defects of perturbation data. -/
def HPerturbation.bwdHalf (P : HPerturbation D) : HBwdPert D :=
  ⟨P.φ, P.ζ, P.memLp_φ, P.adapted_φ, P.memLp_ζ, P.adapted_ζ⟩

variable (D) in
/-- Coefficient values along a vector tuple with `H`-valued integrands: forward values on every
forward coordinate and backward values on every backward coordinate. -/
structure HVecCoeffData (n m : ℕ) where
  /-- The forward coefficient values. -/
  fwd : Fin n → HFwdCoeff D
  /-- The backward coefficient values. -/
  bwd : Fin m → HBwdCoeff D

namespace HVecCoeffData
open MVFBSDEJ APosteriori

variable {n m : ℕ} (c : HVecCoeffData D n m)

/-- The coefficient values of the forward coordinate `a`, with zero backward half. -/
def fwdCoeff (a : Fin n) : HCoeffData D := HCoeffData.ofHalves (c.fwd a) HBwdCoeff.zero

/-- The coefficient values of the backward coordinate `c'`, with zero forward half. -/
def bwdCoeff (c' : Fin m) : HCoeffData D := HCoeffData.ofHalves HFwdCoeff.zero (c.bwd c')

end HVecCoeffData

/-! ### The scheme-following tuple of a vector candidate -/

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {n m : ℕ} (Θ Θπ : HVecTuple D n m) (c : HVecCoeffData D n m)

/-- The scheme-following tuple of a vector candidate: on each forward coordinate the forward
half of the scheme-following tuple of that coordinate, on each backward coordinate the backward
half of that of the backward coordinate. -/
noncomputable def aux : HVecTuple D n m where
  fwd a := ((Θ.fwdTuple a).aux (c.fwdCoeff a)).fwd
  bwd c' := ((Θ.bwdTuple c').aux (c.bwdCoeff c')).bwd

/-- The perturbation data of the scheme-following tuple, coordinate by coordinate. -/
noncomputable def auxPert : HVecPert D n m where
  fwd a := ((Θ.fwdTuple a).auxPert (c.fwdCoeff a)).fwdHalf
  bwd c' := ((Θ.bwdTuple c').auxPert (c.bwdCoeff c')).bwdHalf

/-- The scheme-following tuple solves the scheme perturbed by `auxPert`. -/
theorem aux_isPerturbedScheme : (Θ.aux c).IsPerturbedScheme (Θ.auxPert c) where
  fwd a := ((Θ.fwdTuple a).aux_isPerturbedScheme (c.fwdCoeff a)).forward
  bwd c' := ⟨((Θ.bwdTuple c').aux_isPerturbedScheme (c.bwdCoeff c')).backward,
    ((Θ.bwdTuple c').aux_isPerturbedScheme (c.bwdCoeff c')).terminal⟩

/-- The scheme-following tuple keeps the integrands, so there is no integrand energy between it
and the candidate. -/
theorem eZU_aux (i : Fin N) : Θ.eZU (Θ.aux c) i = 0 := by
  unfold eZU
  refine Finset.sum_eq_zero fun c' _ => ?_
  change (Θ.bwdTuple c').eδZ ((Θ.bwdTuple c').aux (c.bwdCoeff c')) i = 0
  exact HGridTuple.eδZ_aux _ _ i

theorem pχ_auxPert (i : Fin N) :
    (Θ.auxPert c).pχ i
      = ∑ a, ‖(Θ.fwdTuple a).db ((Θ.fwdTuple a).aux (c.fwdCoeff a)) i‖ ^ 2 := by
  unfold HVecPert.pχ
  refine Finset.sum_congr rfl fun a _ => ?_
  change ‖((Θ.fwdTuple a).auxPert (c.fwdCoeff a)).χv i‖ ^ 2 = _
  rw [HGridTuple.auxPert_χv]

theorem pγ_auxPert (i : Fin N) :
    (Θ.auxPert c).pγ i = ∑ a, (Θ.fwdTuple a).eδs ((Θ.fwdTuple a).aux (c.fwdCoeff a)) i :=
  rfl

theorem pφ_auxPert (i : Fin N) :
    (Θ.auxPert c).pφ i
      = ∑ c', ‖(Θ.bwdTuple c').df ((Θ.bwdTuple c').aux (c.bwdCoeff c')) i‖ ^ 2 := by
  unfold HVecPert.pφ
  refine Finset.sum_congr rfl fun c' _ => ?_
  change ‖((Θ.bwdTuple c').auxPert (c.bwdCoeff c')).φv i‖ ^ 2 = _
  rw [HGridTuple.auxPert_φv, norm_neg]

theorem pζ_auxPert :
    (Θ.auxPert c).pζ
      = ∑ c', ‖-(Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) (Fin.last N)
        + (Θ.bwdTuple c').rYT + (Θ.bwdTuple c').dg ((Θ.bwdTuple c').aux (c.bwdCoeff c'))‖ ^ 2 := by
  unfold HVecPert.pζ
  refine Finset.sum_congr rfl fun c' _ => ?_
  change ‖((Θ.bwdTuple c').auxPert (c.bwdCoeff c')).ζv‖ ^ 2 = _
  rw [HGridTuple.auxPert_ζv]

/-- The initial error of an exact vector solution against the scheme-following tuple is the
initial residual `E|rˣ₀|² = ∑ₐ E|rˣ_{a,0}|²`. -/
theorem eX_aux_zero :
    Θπ.eX (Θ.aux c) 0 = ∑ a, ‖(Θ.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 := by
  unfold eX
  refine Finset.sum_congr rfl fun a _ => ?_
  change ‖(Θπ.fwdTuple a).dX ((Θ.fwdTuple a).aux (c.fwdCoeff a)) 0‖ ^ 2 = _
  rw [HGridTuple.dX_zero_aux, norm_neg]

/-! ### The perturbation data through the residuals -/

section Bounds

variable [NeZero N]

/-- The maximal cumulative forward residual energy `max_i E|Cˣᵢ|² = max_i ∑ₐ E|Cˣ_{a,i}|²`. -/
noncomputable def cX : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2

/-- The maximal cumulative backward residual energy `max_i E|Cʸᵢ|² = max_i ∑_c E|Cʸ_{c,i}|²`. -/
noncomputable def cY : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2

theorem cX_nonneg : 0 ≤ Θ.cX := by
  obtain ⟨i, -⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin N)).Nonempty)
  exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
    (Finset.le_sup' (fun i => ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2) (Finset.mem_univ i))

theorem cY_nonneg : 0 ≤ Θ.cY := by
  obtain ⟨i, -⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin N)).Nonempty)
  exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
    (Finset.le_sup' (fun i => ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2) (Finset.mem_univ i))

/-- The forward gap to the scheme-following tuple is bounded by the maximal cumulative forward
residual energy. -/
theorem eX_aux_le (k : Fin (N + 1)) : Θ.eX (Θ.aux c) k ≤ Θ.cX := by
  unfold eX
  induction k using Fin.cases with
  | zero =>
    have h : ∀ a, (Θ.fwdTuple a).dX ((Θ.aux c).fwdTuple a) 0 = 0 := fun a => by
      change (Θ.fwdTuple a).dX ((Θ.fwdTuple a).aux (c.fwdCoeff a)) 0 = 0
      rw [HGridTuple.dX_aux, cum_zero]
    simp only [h, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    exact Θ.cX_nonneg
  | succ j =>
    have h : ∀ a, (Θ.fwdTuple a).dX ((Θ.aux c).fwdTuple a) j.succ = (Θ.fwdTuple a).CX j :=
      fun a => by
        change (Θ.fwdTuple a).dX ((Θ.fwdTuple a).aux (c.fwdCoeff a)) j.succ = _
        rw [HGridTuple.dX_aux]; rfl
    simp only [h]
    exact Finset.le_sup' (fun i => ∑ a, ‖(Θ.fwdTuple a).CX i‖ ^ 2) (Finset.mem_univ j)

/-- The backward gap to the scheme-following tuple is bounded by the maximal cumulative backward
residual energy. -/
theorem eY_aux_le (k : Fin (N + 1)) : Θ.eY (Θ.aux c) k ≤ Θ.cY := by
  unfold eY
  induction k using Fin.cases with
  | zero =>
    have h : ∀ c', (Θ.bwdTuple c').dY ((Θ.aux c).bwdTuple c') 0 = 0 := fun c' => by
      change (Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) 0 = 0
      rw [HGridTuple.dY_aux, cum_zero]
    simp only [h, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    exact Θ.cY_nonneg
  | succ j =>
    have h : ∀ c', (Θ.bwdTuple c').dY ((Θ.aux c).bwdTuple c') j.succ
        = (Θ.bwdTuple c').CY j := fun c' => by
      change (Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) j.succ = _
      rw [HGridTuple.dY_aux]; rfl
    simp only [h]
    exact Finset.le_sup' (fun i => ∑ c, ‖(Θ.bwdTuple c).CY i‖ ^ 2) (Finset.mem_univ j)

theorem errNode_aux_le (i : Fin N) : Θ.errNode (Θ.aux c) i ≤ Θ.cX + Θ.cY := by
  unfold errNode
  rw [Θ.eZU_aux c i]
  linarith [Θ.eX_aux_le c i.castSucc, Θ.eY_aux_le c i.castSucc]

/-- The perturbation norm of the scheme-following tuple is controlled by the residual paths:
`P ≤ 3 L T (max E|Cˣ|² + max E|Cʸ|²)`, `T = N τ`. -/
theorem normSq_auxPert_le {L : ℝ} (hL : 0 ≤ L) (hLipC : Θ.LipschitzDiff (Θ.aux c) L) :
    (Θ.auxPert c).normSq ≤ 3 * L * ((N : ℝ) * D.τ) * (Θ.cX + Θ.cY) := by
  have hnode : ∀ i : Fin N, (Θ.auxPert c).pnode i ≤ 3 * L * (Θ.cX + Θ.cY) := by
    intro i
    unfold HVecPert.pnode
    rw [Θ.pχ_auxPert c i, Θ.pγ_auxPert c i, Θ.pφ_auxPert c i]
    have hb := hLipC.b i
    have hs := hLipC.s i
    have hf := hLipC.f i
    have he := mul_le_mul_of_nonneg_left (Θ.errNode_aux_le c i) hL
    change ∑ a, ‖(Θ.fwdTuple a).db ((Θ.fwdTuple a).aux (c.fwdCoeff a)) i‖ ^ 2
      ≤ L * Θ.errNode (Θ.aux c) i at hb
    change ∑ a, (Θ.fwdTuple a).eδs ((Θ.fwdTuple a).aux (c.fwdCoeff a)) i
      ≤ L * Θ.errNode (Θ.aux c) i at hs
    change ∑ c', ‖(Θ.bwdTuple c').df ((Θ.bwdTuple c').aux (c.bwdCoeff c')) i‖ ^ 2
      ≤ L * Θ.errNode (Θ.aux c) i at hf
    linarith
  calc (Θ.auxPert c).normSq = ∑ i : Fin N, D.τ * (Θ.auxPert c).pnode i := rfl
    _ ≤ (N : ℝ) * D.τ * (3 * L * (Θ.cX + Θ.cY)) :=
        HGridTuple.sum_mul_le_of_le (D := D) _ hnode
    _ = _ := by ring

/-- The terminal-defect energy of the scheme-following tuple is controlled by the residuals:
`E|ζ|² ≤ 4 (max E|Cʸ|² + E|rʸ_T|² + L max E|Cˣ|²)`, `E|rʸ_T|² = ∑_c E|rʸ_{c,T}|²`. -/
theorem pζ_auxPert_le {L : ℝ} (hL : 0 ≤ L) (hLipC : Θ.LipschitzDiff (Θ.aux c) L) :
    (Θ.auxPert c).pζ ≤ 4 * (Θ.cY + ∑ c', ‖(Θ.bwdTuple c').rYT‖ ^ 2 + L * Θ.cX) := by
  rw [Θ.pζ_auxPert c]
  have h1 : ∀ c', ‖-(Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) (Fin.last N)
        + (Θ.bwdTuple c').rYT + (Θ.bwdTuple c').dg ((Θ.bwdTuple c').aux (c.bwdCoeff c'))‖ ^ 2
      ≤ 4 * ‖(Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) (Fin.last N)‖ ^ 2
        + 4 * ‖(Θ.bwdTuple c').rYT‖ ^ 2
        + 2 * ‖(Θ.bwdTuple c').dg ((Θ.bwdTuple c').aux (c.bwdCoeff c'))‖ ^ 2 := fun c' => by
    have h1 := norm_add_sq_le_two (-(Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c'))
      (Fin.last N) + (Θ.bwdTuple c').rYT)
      ((Θ.bwdTuple c').dg ((Θ.bwdTuple c').aux (c.bwdCoeff c')))
    have h2 := norm_add_sq_le_two (-(Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c'))
      (Fin.last N)) (Θ.bwdTuple c').rYT
    rw [norm_neg] at h2
    linarith
  refine (Finset.sum_le_sum fun c' _ => h1 c').trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hY : ∑ c', ‖(Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) (Fin.last N)‖ ^ 2
      ≤ Θ.cY := Θ.eY_aux_le c (Fin.last N)
  have hg := hLipC.g
  change ∑ c', ‖(Θ.bwdTuple c').dg ((Θ.bwdTuple c').aux (c.bwdCoeff c'))‖ ^ 2
    ≤ L * Θ.eX (Θ.aux c) (Fin.last N) at hg
  have hX := mul_le_mul_of_nonneg_left (Θ.eX_aux_le c (Fin.last N)) hL
  have hLcX := mul_nonneg hL Θ.cX_nonneg
  linarith

/-! ### The error of a candidate through the scheme-following tuple -/

/-- The error of a vector candidate `Θ` against an exact vector solution `Θπ` from a stability
estimate of `Θπ` against the scheme-following tuple: if
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C (E|δX₀|² + E|ζ|² + P)` along
that pair, then the same error of `Θ` against `Θπ` is at most `4 + 2 C (9 + 4L + 6LT)` times
`E|rˣ₀|² + E|rʸ_T|² + max E|Cˣ|² + max E|Cʸ|²`, `T = N τ`. -/
theorem error_le_of_stability {L : ℝ} (hL : 0 ≤ L) (hLipC : Θ.LipschitzDiff (Θ.aux c) L)
    {C : ℝ} (hC : 0 ≤ C)
    (hstab : Θπ.Xmax (Θ.aux c) + Θπ.Ymax (Θ.aux c) + Θπ.SZU (Θ.aux c) + Θπ.eMN (Θ.aux c)
      ≤ C * Θπ.dataSq (Θ.aux c) (Θ.auxPert c)) :
    Θ.Xmax Θπ + Θ.Ymax Θπ + Θ.SZU Θπ + Θ.eMN Θπ
      ≤ (4 + 2 * C * (9 + 4 * L + 6 * L * ((N : ℝ) * D.τ)))
        * (∑ a, ‖(Θ.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 + ∑ c', ‖(Θ.bwdTuple c').rYT‖ ^ 2
          + Θ.cX + Θ.cY) := by
  have hτ := D.τ_nonneg
  have hT : 0 ≤ (N : ℝ) * D.τ := by positivity
  have hd : Θπ.dataSq (Θ.aux c) (Θ.auxPert c)
      = ∑ a, ‖(Θ.fwdTuple a).rX0 (Θπ.fwdTuple a)‖ ^ 2 + (Θ.auxPert c).pζ
        + (Θ.auxPert c).normSq := by
    unfold dataSq; rw [Θ.eX_aux_zero Θπ c]
  rw [hd] at hstab
  have hP := Θ.normSq_auxPert_le c hL hLipC
  have hζ := Θ.pζ_auxPert_le c hL hLipC
  -- the components of the error through the scheme-following tuple
  have hXk : ∀ k, Θ.eX Θπ k ≤ 2 * Θ.cX + 2 * Θπ.Xmax (Θ.aux c) := fun k => by
    have h1 : Θ.eX Θπ k ≤ 2 * Θ.eX (Θ.aux c) k + 2 * Θπ.eX (Θ.aux c) k := by
      unfold eX
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      change ‖(Θ.fwdTuple a).dX (Θπ.fwdTuple a) k‖ ^ 2
        ≤ 2 * ‖(Θ.fwdTuple a).dX ((Θ.fwdTuple a).aux (c.fwdCoeff a)) k‖ ^ 2
          + 2 * ‖(Θπ.fwdTuple a).dX ((Θ.fwdTuple a).aux (c.fwdCoeff a)) k‖ ^ 2
      rw [HGridTuple.dX_eq_sub_aux (Θ.fwdTuple a) (Θπ.fwdTuple a) (c.fwdCoeff a) k]
      have := norm_sub_sq_le_two ((Θ.fwdTuple a).dX ((Θ.fwdTuple a).aux (c.fwdCoeff a)) k)
        ((Θπ.fwdTuple a).dX ((Θ.fwdTuple a).aux (c.fwdCoeff a)) k)
      linarith
    have h2 := Θ.eX_aux_le c k
    have h3 := Θπ.le_Xmax (Θ.aux c) k
    linarith
  have hYk : ∀ k, Θ.eY Θπ k ≤ 2 * Θ.cY + 2 * Θπ.Ymax (Θ.aux c) := fun k => by
    have h1 : Θ.eY Θπ k ≤ 2 * Θ.eY (Θ.aux c) k + 2 * Θπ.eY (Θ.aux c) k := by
      unfold eY
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c' _ => ?_
      change ‖(Θ.bwdTuple c').dY (Θπ.bwdTuple c') k‖ ^ 2
        ≤ 2 * ‖(Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) k‖ ^ 2
          + 2 * ‖(Θπ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) k‖ ^ 2
      rw [HGridTuple.dY_eq_sub_aux (Θ.bwdTuple c') (Θπ.bwdTuple c') (c.bwdCoeff c') k]
      have := norm_sub_sq_le_two ((Θ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) k)
        ((Θπ.bwdTuple c').dY ((Θ.bwdTuple c').aux (c.bwdCoeff c')) k)
      linarith
    have h2 := Θ.eY_aux_le c k
    have h3 := Θπ.le_Ymax (Θ.aux c) k
    linarith
  have hX : Θ.Xmax Θπ ≤ 2 * Θ.cX + 2 * Θπ.Xmax (Θ.aux c) :=
    Finset.sup'_le _ _ fun k _ => hXk k
  have hY : Θ.Ymax Θπ ≤ 2 * Θ.cY + 2 * Θπ.Ymax (Θ.aux c) :=
    Finset.sup'_le _ _ fun k _ => hYk k
  have hZU : Θ.SZU Θπ = Θπ.SZU (Θ.aux c) := by
    unfold SZU eZU
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun c' _ => ?_
    change (Θ.bwdTuple c').eδZ (Θπ.bwdTuple c') i
      = (Θπ.bwdTuple c').eδZ ((Θ.bwdTuple c').aux (c.bwdCoeff c')) i
    exact HGridTuple.eδZ_eq_aux _ _ _ i
  have hM : Θ.eMN Θπ = Θπ.eMN (Θ.aux c) := by
    unfold eMN
    refine Finset.sum_congr rfl fun c' _ => ?_
    change ‖(Θ.bwdTuple c').dM (Θπ.bwdTuple c') (Fin.last N)‖ ^ 2
      = ‖(Θπ.bwdTuple c').dM ((Θ.bwdTuple c').aux (c.bwdCoeff c')) (Fin.last N)‖ ^ 2
    rw [HGridTuple.dM_eq_neg_aux (Θ.bwdTuple c') (Θπ.bwdTuple c') (c.bwdCoeff c'), norm_neg]
  rw [hZU, hM]
  exact reliability_arith hL hT hC hX hY hstab hP hζ
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    Θ.cX_nonneg Θ.cY_nonneg (Θπ.SZU_nonneg (Θ.aux c)) (Θπ.eMN_nonneg (Θ.aux c))

end Bounds

end HVecTuple

end APosteriori.CoupledFBSDEJ
