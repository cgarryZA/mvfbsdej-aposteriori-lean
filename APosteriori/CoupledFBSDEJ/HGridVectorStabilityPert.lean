/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVector

/-!
# The perturbation data of the vector model with Hilbert-valued integrands

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node. The
perturbation data of a vector tuple with `n` forward and `m` backward coordinates are forward
defects on every forward coordinate — the drift defects `χ_{a,i}` and the `H`-valued
forward-integrand defects `γ_{a,i}` — and backward defects on every backward coordinate — the
driver defects `φ_{c,i}` and the terminal defects `ζ_c`. At a Lévy driver with
`H = ℝᵈ × L²(ν)`, the integrand defect of the forward coordinate `a` is the pair `(γ_{a·}, η_a)`
of the `a`-th row of the Brownian defect `γᵢ ∈ ℝ^{n×d}` and the `a`-th coordinate of the jump
defect `ηᵢ ∈ L²(ν; ℝⁿ)`.

The perturbed scheme of the vector tuple is the perturbed scheme of its coordinate tuples, and
of its mixed tuples with the mixed defects: the backward coordinate `c` with the forward defects
`(G χ)_c, (G γ)_c`.

The perturbation norm is `P = ∑ᵢ τ (E|χᵢ|² + ∑ₐ E‖γ_{a,i}‖² + E|φᵢ|²)`; at a Lévy driver
`∑ₐ E‖γ_{a,i}‖² = E[|γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)}]`.

## Main definitions

* `HVecPert`, `HVecPert.fwdPert`, `HVecPert.bwdPert`, `HVecPert.mixPert` — the perturbation
  data and their coordinate and mixed forms.
* `HVecPert.pχ`, `HVecPert.pγ`, `HVecPert.pφ`, `HVecPert.pζ`, `HVecPert.pnode`,
  `HVecPert.normSq`, `HVecPert.Pχγ`, `HVecPert.Pφ` — the energies of the defects.
* `HVecTuple.IsPerturbedScheme` — the perturbed scheme of a vector tuple.

## Main statements

* `HVecTuple.IsPerturbedScheme.fwdTuple`, `HVecTuple.IsPerturbedScheme.bwdTuple`,
  `HVecTuple.IsPerturbedScheme.mixTuple` — the perturbed scheme on the coordinate and mixed
  tuples.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

variable (D : HGridDrivers μ N H) in
/-- The perturbation data of a vector tuple with `H`-valued integrands: forward defects on every
forward coordinate and backward defects on every backward coordinate. -/
structure HVecPert (n m : ℕ) where
  /-- The forward defects. -/
  fwd : Fin n → HFwdPert D
  /-- The backward defects. -/
  bwd : Fin m → HBwdPert D

namespace HVecPert
open APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} (pert : HVecPert D n m)

/-- The perturbation data of the forward coordinate `a`, with zero backward defects. -/
def fwdPert (a : Fin n) : HPerturbation D := HPerturbation.ofHalves (pert.fwd a) HBwdPert.zero

/-- The perturbation data of the backward coordinate `c`, with zero forward defects. -/
def bwdPert (c : Fin m) : HPerturbation D := HPerturbation.ofHalves HFwdPert.zero (pert.bwd c)

/-- The perturbation data of the mixed tuple of the backward coordinate `c`: the forward defects
`(G χ)_c, (G γ)_c` and the backward defects of the coordinate `c`. -/
noncomputable def mixPert (G : Matrix (Fin m) (Fin n) ℝ) (c : Fin m) : HPerturbation D :=
  HPerturbation.ofHalves (HFwdPert.lin (fun a => G c a) pert.fwd) (pert.bwd c)

/-! ### Energies of the perturbation data -/

/-- The drift-defect energy `E|χᵢ|² = ∑ₐ E|χ_{a,i}|²`. -/
noncomputable def pχ (i : Fin N) : ℝ := ∑ a, ‖(pert.fwdPert a).χv i‖ ^ 2

/-- The integrand-defect energy `∑ₐ E‖γ_{a,i}‖²`; at a Lévy driver,
`E[|γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)}]`. -/
noncomputable def pγ (i : Fin N) : ℝ := ∑ a, (pert.fwdPert a).eγ i

/-- The driver-defect energy `E|φᵢ|² = ∑_c E|φ_{c,i}|²`. -/
noncomputable def pφ (i : Fin N) : ℝ := ∑ c, ‖(pert.bwdPert c).φv i‖ ^ 2

/-- The terminal-defect energy `E|ζ|² = ∑_c E|ζ_c|²`. -/
noncomputable def pζ : ℝ := ∑ c, ‖(pert.bwdPert c).ζv‖ ^ 2

/-- The per-node perturbation energy `E|χᵢ|² + ∑ₐ E‖γ_{a,i}‖² + E|φᵢ|²`. -/
noncomputable def pnode (i : Fin N) : ℝ := pert.pχ i + pert.pγ i + pert.pφ i

/-- The perturbation norm `P = ∑ᵢ τ (E|χᵢ|² + ∑ₐ E‖γ_{a,i}‖² + E|φᵢ|²)`. -/
noncomputable def normSq : ℝ := ∑ i, D.τ * pert.pnode i

/-- The mesh-weighted forward defects `∑ᵢ τ (E|χᵢ|² + ∑ₐ E‖γ_{a,i}‖²)`. -/
noncomputable def Pχγ : ℝ := ∑ i : Fin N, D.τ * (pert.pχ i + pert.pγ i)

/-- The mesh-weighted driver defects `∑ᵢ τ E|φᵢ|²`. -/
noncomputable def Pφ : ℝ := ∑ i : Fin N, D.τ * pert.pφ i

theorem pχ_nonneg (i : Fin N) : 0 ≤ pert.pχ i := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pγ_nonneg (i : Fin N) : 0 ≤ pert.pγ i :=
  Finset.sum_nonneg fun a _ => (pert.fwdPert a).eγ_nonneg i

theorem pφ_nonneg (i : Fin N) : 0 ≤ pert.pφ i := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pζ_nonneg : 0 ≤ pert.pζ := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pnode_nonneg (i : Fin N) : 0 ≤ pert.pnode i :=
  add_nonneg (add_nonneg (pert.pχ_nonneg i) (pert.pγ_nonneg i)) (pert.pφ_nonneg i)

theorem normSq_nonneg : 0 ≤ pert.normSq :=
  Finset.sum_nonneg fun i _ => mul_nonneg D.τ_nonneg (pert.pnode_nonneg i)

theorem Pχγ_nonneg : 0 ≤ pert.Pχγ :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg D.τ_nonneg (add_nonneg (pert.pχ_nonneg i) (pert.pγ_nonneg i))

theorem Pφ_nonneg : 0 ≤ pert.Pφ :=
  Finset.sum_nonneg fun i _ => mul_nonneg D.τ_nonneg (pert.pφ_nonneg i)

theorem Pχγ_le : pert.Pχγ ≤ pert.normSq :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (show pert.pχ i + pert.pγ i ≤ pert.pnode i by
      unfold pnode; linarith [pert.pφ_nonneg i]) D.τ_nonneg

theorem Pφ_le : pert.Pφ ≤ pert.normSq :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (show pert.pφ i ≤ pert.pnode i by
      unfold pnode; linarith [pert.pχ_nonneg i, pert.pγ_nonneg i]) D.τ_nonneg

end HVecPert

/-! ### The perturbed scheme of a vector tuple -/

namespace HVecTuple
open APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ}

/-- The vector tuple solves the Euler scheme perturbed by the data `pert`: every forward
coordinate satisfies the perturbed forward relation and every backward coordinate the perturbed
backward relation and terminal condition. -/
structure IsPerturbedScheme (Θ' : HVecTuple D n m) (pert : HVecPert D n m) : Prop where
  fwd : ∀ a, (Θ'.fwd a).IsPerturbed (pert.fwd a)
  bwd : ∀ c, (Θ'.bwd c).IsPerturbed (pert.bwd c)

variable {Θ' : HVecTuple D n m} {pert : HVecPert D n m}

/-- Each forward coordinate of a solution of the perturbed scheme solves the scalar perturbed
scheme. -/
theorem IsPerturbedScheme.fwdTuple (h : Θ'.IsPerturbedScheme pert) (a : Fin n) :
    (Θ'.fwdTuple a).IsPerturbedScheme (pert.fwdPert a) :=
  (HGridTuple.isPerturbedScheme_ofHalves_iff _ _ _ _).mpr
    ⟨h.fwd a, HBackwardData.isPerturbed_zero⟩

/-- Each backward coordinate of a solution of the perturbed scheme solves the scalar perturbed
scheme. -/
theorem IsPerturbedScheme.bwdTuple (h : Θ'.IsPerturbedScheme pert) (c : Fin m) :
    (Θ'.bwdTuple c).IsPerturbedScheme (pert.bwdPert c) :=
  (HGridTuple.isPerturbedScheme_ofHalves_iff _ _ _ _).mpr
    ⟨HForwardData.isPerturbed_zero, h.bwd c⟩

/-- Each coupled coordinate of a solution of the perturbed scheme solves the scalar perturbed
scheme. -/
theorem IsPerturbedScheme.mixTuple (h : Θ'.IsPerturbedScheme pert)
    (G : Matrix (Fin m) (Fin n) ℝ) (c : Fin m) :
    (Θ'.mixTuple G c).IsPerturbedScheme (pert.mixPert G c) :=
  (HGridTuple.isPerturbedScheme_ofHalves_iff _ _ _ _).mpr
    ⟨HForwardData.IsPerturbed.lin h.fwd, h.bwd c⟩

end HVecTuple

end APosteriori.CoupledFBSDEJ
