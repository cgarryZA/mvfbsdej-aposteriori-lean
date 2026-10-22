/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorStabilityMesh
import APosteriori.CoupledFBSDEJ.HGridUniqueness

/-!
# The zero perturbation and agreement from stability in the vector model

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node, and let
`G ∈ ℝ^{m×n}` be the coupling matrix. An exact vector solution solves the scheme perturbed by the
zero perturbation data, whose stability data `E|δX₀|² + E|ζ|² + P` reduce to the initial error
`E|δX₀|²`, so that Proposition 3.5 with the zero perturbation data is the initial-datum stability
of the uniqueness step of the proof of Theorem 3.6:

`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C_stab E|δX₀|²`.

Given such an estimate, two vector tuples with the same initial datum have no error energy
between them: on every coordinate the states and the martingale parts agree at every node,
almost everywhere, and, the mesh being positive, the `H`-valued integrands agree at every step,
almost everywhere. This is the agreement behind the uniqueness in Theorem 3.6.

## Main definitions

* `HVecPert.zero` — the zero perturbation data.

## Main statements

* `HVecPert.zero_pζ`, `HVecPert.zero_normSq` — the terminal-defect energy and the perturbation
  norm of the zero perturbation data vanish.
* `HVecTuple.IsScheme.isPerturbedScheme_zero`, `HVecTuple.dataSq_zero` — an exact vector
  solution solves the scheme with the zero perturbation data, whose stability data are the
  initial error.
* `HVecTuple.eq_of_stability` — agreement from a stability estimate against the initial error.
-/

universe u v

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The zero perturbation data -/

namespace HVecPert
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ}

/-- The zero perturbation data: zero forward defects on every forward coordinate and zero
backward defects on every backward coordinate. -/
def zero : HVecPert D n m := ⟨fun _ => HFwdPert.zero, fun _ => HBwdPert.zero⟩

theorem zero_fwdPert (a : Fin n) : (zero : HVecPert D n m).fwdPert a = HPerturbation.zero D :=
  rfl

theorem zero_bwdPert (c : Fin m) : (zero : HVecPert D n m).bwdPert c = HPerturbation.zero D :=
  rfl

/-- The terminal-defect energy of the zero perturbation data vanishes. -/
theorem zero_pζ : (zero : HVecPert D n m).pζ = 0 := by
  unfold pζ
  simp [zero_bwdPert, HPerturbation.zero_ζv]

/-- The perturbation norm of the zero perturbation data vanishes. -/
theorem zero_normSq : (zero : HVecPert D n m).normSq = 0 := by
  unfold normSq pnode pχ pγ pφ
  simp [zero_fwdPert, zero_bwdPert, HPerturbation.zero_χv, HPerturbation.zero_φv,
    HPerturbation.zero_eγ]

end HVecPert

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {D : HGridDrivers μ N H} {n m : ℕ} {Θ Θ' : HVecTuple D n m}

/-- An exact vector solution solves the scheme perturbed by the zero perturbation data. -/
theorem IsScheme.isPerturbedScheme_zero (h : Θ'.IsScheme) :
    Θ'.IsPerturbedScheme HVecPert.zero where
  fwd a := (Θ'.fwd a).isPerturbed_zero_iff.mpr (h.fwd a)
  bwd c := (Θ'.bwd c).isPerturbed_zero_iff.mpr (h.bwd c)

/-- The stability data `E|δX₀|² + E|ζ|² + P` of the zero perturbation data are the initial error
`E|δX₀|²`. -/
theorem dataSq_zero (Θ Θ' : HVecTuple D n m) : Θ.dataSq Θ' HVecPert.zero = Θ.eX Θ' 0 := by
  unfold dataSq
  rw [HVecPert.zero_pζ, HVecPert.zero_normSq, add_zero, add_zero]

/-! ### Agreement from a stability estimate -/

section Agreement

variable [IsProbabilityMeasure μ]

/-- From a stability estimate of two vector tuples against the initial error alone and equal
initial data, the two tuples agree coordinate by coordinate: the states and the martingale parts
at every node, and the `H`-valued integrands at every step, almost everywhere. -/
theorem eq_of_stability (Θ Θ' : HVecTuple D n m) {C : ℝ}
    (hstab : Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ' ≤ C * Θ.eX Θ' 0)
    (h0 : ∀ a, (Θ.fwd a).X 0 =ᵐ[μ] (Θ'.fwd a).X 0) :
    (∀ a i, (Θ.fwd a).X i =ᵐ[μ] (Θ'.fwd a).X i) ∧ (∀ c i, (Θ.bwd c).Y i =ᵐ[μ] (Θ'.bwd c).Y i)
      ∧ (∀ c i, (Θ.bwd c).M i =ᵐ[μ] (Θ'.bwd c).M i)
      ∧ ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θ'.bwd c).Z i := by
  have key : ∀ {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      ‖hf.toLp f - hg.toLp g‖ ^ 2 ≤ 0 → f =ᵐ[μ] g := by
    intro f g hf hg h
    have h1 : hf.toLp f - hg.toLp g = 0 :=
      norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        (le_antisymm h (sq_nonneg _)))
    have h3 : (hf.toLp f : Ω → ℝ) =ᵐ[μ] g := by rw [sub_eq_zero.mp h1]; exact hg.coeFn_toLp
    exact hf.coeFn_toLp.symm.trans h3
  have hX0 : Θ.eX Θ' 0 = 0 := by
    unfold eX
    refine Finset.sum_eq_zero fun a _ => ?_
    have : (Θ.fwdTuple a).dX (Θ'.fwdTuple a) 0 = 0 := by
      unfold HGridTuple.dX HGridTuple.Xv
      rw [MemLp.toLp_congr ((Θ.fwdTuple a).memLp_X 0) ((Θ'.fwdTuple a).memLp_X 0) (h0 a),
        sub_self]
    rw [this, norm_zero, zero_pow two_ne_zero]
  rw [hX0, mul_zero] at hstab
  have hXm := Θ.Xmax_nonneg Θ'
  have hYm := Θ.Ymax_nonneg Θ'
  have hS := Θ.SZU_nonneg Θ'
  have hM := Θ.eMN_nonneg Θ'
  have hXm0 : Θ.Xmax Θ' = 0 := by linarith
  have hYm0 : Θ.Ymax Θ' = 0 := by linarith
  have hS0 : Θ.SZU Θ' = 0 := by linarith
  have hM0 : Θ.eMN Θ' = 0 := by linarith
  refine ⟨fun a i => ?_, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · refine key ((Θ.fwd a).memLp_X i) ((Θ'.fwd a).memLp_X i) ?_
    have h1 : ‖(Θ.fwdTuple a).dX (Θ'.fwdTuple a) i‖ ^ 2 ≤ Θ.eX Θ' i :=
      Finset.single_le_sum (f := fun a => ‖(Θ.fwdTuple a).dX (Θ'.fwdTuple a) i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact h1.trans ((Θ.le_Xmax Θ' i).trans hXm0.le)
  · refine key ((Θ.bwd c).memLp_Y i) ((Θ'.bwd c).memLp_Y i) ?_
    have h1 : ‖(Θ.bwdTuple c).dY (Θ'.bwdTuple c) i‖ ^ 2 ≤ Θ.eY Θ' i :=
      Finset.single_le_sum (f := fun c => ‖(Θ.bwdTuple c).dY (Θ'.bwdTuple c) i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    exact h1.trans ((Θ.le_Ymax Θ' i).trans hYm0.le)
  · refine key ((Θ.bwd c).memLp_M i) ((Θ'.bwd c).memLp_M i) ?_
    have h1 := (Θ.bwdTuple c).norm_dM_sq_le (Θ'.bwdTuple c) i
    have h2 : ‖(Θ.bwdTuple c).dM (Θ'.bwdTuple c) (Fin.last N)‖ ^ 2 ≤ Θ.eMN Θ' :=
      Finset.single_le_sum
        (f := fun c => ‖(Θ.bwdTuple c).dM (Θ'.bwdTuple c) (Fin.last N)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    exact h1.trans (h2.trans hM0.le)
  · have hle : (Θ.bwdTuple c).SZU (Θ'.bwdTuple c) ≤ Θ.SZU Θ' := by
      unfold HGridTuple.SZU SZU eZU
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ D.τ_nonneg
      exact Finset.single_le_sum (f := fun c => (Θ.bwdTuple c).eδZ (Θ'.bwdTuple c) i)
        (fun c _ => (Θ.bwdTuple c).eδZ_nonneg (Θ'.bwdTuple c) i) (Finset.mem_univ c)
    have hSc : (Θ.bwdTuple c).SZU (Θ'.bwdTuple c) = 0 :=
      le_antisymm (hle.trans hS0.le) ((Θ.bwdTuple c).SZU_nonneg (Θ'.bwdTuple c))
    exact HGridTuple.Z_ae_eq_of_SZU_eq_zero hSc i

end Agreement

end HVecTuple

end APosteriori.CoupledFBSDEJ
