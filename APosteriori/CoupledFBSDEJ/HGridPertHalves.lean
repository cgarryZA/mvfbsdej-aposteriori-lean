/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridHalves

/-!
# The halves of the perturbation data, with Hilbert-valued integrands

Let `H` be a real inner product space, with an `L²` increment step `Iᵢ` at each node. The
perturbation data of the perturbed Euler scheme split like the grid tuples: forward defects — the
drift defects `χᵢ` and the `H`-valued forward-integrand defects `γᵢ` — and backward defects — the
driver defects `φᵢ` and the terminal defect `ζ`. A tuple assembled from halves solves the scheme
perturbed by the data assembled from halves exactly when its forward half satisfies the perturbed
forward relation and its backward half the perturbed backward relation and terminal condition. A
half satisfies the perturbed relations with zero defects exactly when it satisfies the Euler
relations, and linear combinations of perturbed forward halves are perturbed by the linear
combinations of the defects.

## Main definitions

* `HFwdPert`, `HBwdPert`, `HPerturbation.ofHalves` — the halves of the perturbation data and
  their assembly.
* `HForwardData.IsPerturbed`, `HBackwardData.IsPerturbed` — the perturbed relations of the
  halves.
* `HFwdPert.zero`, `HBwdPert.zero`, `HFwdPert.lin`, `HBwdPert.lin` — zero defects and linear
  combinations of defects.

## Main statements

* `HGridTuple.isPerturbedScheme_ofHalves_iff` — the split of the perturbed Euler relations.
* `HForwardData.isPerturbed_zero_iff`, `HBackwardData.isPerturbed_zero_iff` — zero defects.
* `HForwardData.IsPerturbed.lin` — linear combinations of perturbed forward halves.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-! ### The halves of the perturbation data -/

variable (D : HGridDrivers μ N H) in
/-- The forward defects: square-integrable adapted drift defects and `H`-valued
forward-integrand defects. -/
structure HFwdPert where
  /-- The drift defects. -/
  χ : Fin N → Ω → ℝ
  /-- The forward-integrand defects. -/
  γ : Fin N → Ω → H
  memLp_χ : ∀ i, MemLp (χ i) 2 μ
  adapted_χ : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (χ i)
  memLp_γ : ∀ i, MemLp (γ i) 2 μ
  adapted_γ : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (γ i)

variable (D : HGridDrivers μ N H) in
/-- The backward defects: square-integrable adapted driver defects and a terminal defect. -/
structure HBwdPert where
  /-- The driver defects. -/
  φ : Fin N → Ω → ℝ
  /-- The terminal defect. -/
  ζ : Ω → ℝ
  memLp_φ : ∀ i, MemLp (φ i) 2 μ
  adapted_φ : ∀ i, StronglyMeasurable[D.ℱ i.castSucc] (φ i)
  memLp_ζ : MemLp ζ 2 μ
  adapted_ζ : StronglyMeasurable[D.ℱ (Fin.last N)] ζ

variable {D : HGridDrivers μ N H}

/-- The perturbation data assembled from forward and backward defects. -/
def HPerturbation.ofHalves (P : HFwdPert D) (Q : HBwdPert D) : HPerturbation D where
  χ := P.χ
  γ := P.γ
  φ := Q.φ
  ζ := Q.ζ
  memLp_χ := P.memLp_χ
  adapted_χ := P.adapted_χ
  memLp_γ := P.memLp_γ
  adapted_γ := P.adapted_γ
  memLp_φ := Q.memLp_φ
  adapted_φ := Q.adapted_φ
  memLp_ζ := Q.memLp_ζ
  adapted_ζ := Q.adapted_ζ

/-- The forward-integrand defects as square-integrable `ℱᵢ`-measurable integrands. -/
noncomputable def HFwdPert.γv (P : HFwdPert D) (i : Fin N) : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ :=
  toLpMeas _ (P.memLp_γ i) (P.adapted_γ i)

/-! ### The perturbed relations of the halves -/

/-- The perturbed forward relation of a forward half, the increment entering through an
`ℱᵢ₊₁`-measurable representative of `Iᵢ (sᵢ + γᵢ)`. -/
def HForwardData.IsPerturbed (F : HForwardData D) (P : HFwdPert D) : Prop :=
  ∀ i, F.X i.succ =ᵐ[μ] fun ω => F.X i.castSucc ω + D.τ * (F.b i ω + P.χ i ω)
    + (D.step i).incrFun (F.sv i + P.γv i) ω

/-- The perturbed backward relation and terminal condition of a backward half. -/
structure HBackwardData.IsPerturbed (B : HBackwardData D) (Q : HBwdPert D) : Prop where
  backward : ∀ i, B.Y i.succ =ᵐ[μ] fun ω => B.Y i.castSucc ω - D.τ * (B.f i ω - Q.φ i ω)
    + (D.step i).incrFun (B.Zv i) ω + (B.M i.succ ω - B.M i.castSucc ω)
  terminal : B.Y (Fin.last N) =ᵐ[μ] fun ω => B.g ω + Q.ζ ω

/-- A tuple assembled from halves solves the scheme perturbed by data assembled from halves
exactly when its halves satisfy the perturbed relations. -/
theorem HGridTuple.isPerturbedScheme_ofHalves_iff (F : HForwardData D) (B : HBackwardData D)
    (P : HFwdPert D) (Q : HBwdPert D) :
    (HGridTuple.ofHalves F B).IsPerturbedScheme (HPerturbation.ofHalves P Q)
      ↔ F.IsPerturbed P ∧ B.IsPerturbed Q :=
  ⟨fun h => ⟨h.forward, ⟨h.backward, h.terminal⟩⟩,
    fun ⟨hF, hB⟩ => ⟨hF, hB.backward, hB.terminal⟩⟩

/-! ### Zero defects -/

/-- The zero forward defects. -/
def HFwdPert.zero : HFwdPert D where
  χ _ := 0
  γ _ := 0
  memLp_χ _ := MemLp.zero
  adapted_χ _ := stronglyMeasurable_const
  memLp_γ _ := MemLp.zero
  adapted_γ _ := stronglyMeasurable_const

/-- The zero backward defects. -/
def HBwdPert.zero : HBwdPert D where
  φ _ := 0
  ζ := 0
  memLp_φ _ := MemLp.zero
  adapted_φ _ := stronglyMeasurable_const
  memLp_ζ := MemLp.zero
  adapted_ζ := stronglyMeasurable_const

theorem HFwdPert.zero_γv (i : Fin N) : (HFwdPert.zero : HFwdPert D).γv i = 0 :=
  toLpMeas_eq_zero _ _ _ Filter.EventuallyEq.rfl

/-- A forward half satisfies the perturbed forward relation with zero defects exactly when it
satisfies the forward Euler relation. -/
theorem HForwardData.isPerturbed_zero_iff (F : HForwardData D) :
    F.IsPerturbed HFwdPert.zero ↔ F.IsScheme := by
  refine forall_congr' fun i => ?_
  rw [HFwdPert.zero_γv, add_zero]
  simp [HFwdPert.zero]

/-- A backward half satisfies the perturbed backward relations with zero defects exactly when it
satisfies the backward Euler relations. -/
theorem HBackwardData.isPerturbed_zero_iff (B : HBackwardData D) :
    B.IsPerturbed HBwdPert.zero ↔ B.IsScheme :=
  ⟨fun h => ⟨fun i => by simpa [HBwdPert.zero] using h.backward i,
      by simpa [HBwdPert.zero] using h.terminal⟩,
    fun h => ⟨fun i => by simpa [HBwdPert.zero] using h.backward i,
      by simpa [HBwdPert.zero] using h.terminal⟩⟩

theorem HForwardData.isPerturbed_zero :
    (HForwardData.zero : HForwardData D).IsPerturbed HFwdPert.zero :=
  (HForwardData.isPerturbed_zero_iff _).mpr HForwardData.isScheme_zero

theorem HBackwardData.isPerturbed_zero :
    (HBackwardData.zero : HBackwardData D).IsPerturbed HBwdPert.zero :=
  (HBackwardData.isPerturbed_zero_iff _).mpr HBackwardData.isScheme_zero

/-! ### Linear combinations of defects -/

section Lin

variable {ι : Type*} [Fintype ι]

/-- The linear combination `∑ₐ rₐ Pₐ` of forward defects. -/
noncomputable def HFwdPert.lin (r : ι → ℝ) (P : ι → HFwdPert D) : HFwdPert D where
  χ i ω := ∑ a, r a * (P a).χ i ω
  γ i ω := ∑ a, r a • (P a).γ i ω
  memLp_χ i := memLp_finsetSum Finset.univ fun a _ => ((P a).memLp_χ i).const_mul (r a)
  adapted_χ i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ => ((P a).adapted_χ i).const_mul (r a)
  memLp_γ i := memLp_finsetSum Finset.univ fun a _ => ((P a).memLp_γ i).const_smul (r a)
  adapted_γ i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ =>
      ((P a).adapted_γ i).const_smul (r a)

/-- The linear combination `∑_c r_c Q_c` of backward defects. -/
noncomputable def HBwdPert.lin (r : ι → ℝ) (Q : ι → HBwdPert D) : HBwdPert D where
  φ i ω := ∑ c, r c * (Q c).φ i ω
  ζ ω := ∑ c, r c * (Q c).ζ ω
  memLp_φ i := memLp_finsetSum Finset.univ fun c _ => ((Q c).memLp_φ i).const_mul (r c)
  adapted_φ i :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ => ((Q c).adapted_φ i).const_mul (r c)
  memLp_ζ := memLp_finsetSum Finset.univ fun c _ => (Q c).memLp_ζ.const_mul (r c)
  adapted_ζ :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ => (Q c).adapted_ζ.const_mul (r c)

/-- The integrand defects of a linear combination of forward defects are the linear combination
of the integrand defects. -/
theorem HFwdPert.lin_γv (r : ι → ℝ) (P : ι → HFwdPert D) (i : Fin N) :
    (HFwdPert.lin r P).γv i = ∑ a, r a • (P a).γv i :=
  toLpMeas_sum_smul _ r (fun a => (P a).γ i) (fun a => (P a).memLp_γ i)
    (fun a => (P a).adapted_γ i) _ _

/-- A linear combination of perturbed forward halves is perturbed by the combination of the
defects. -/
theorem HForwardData.IsPerturbed.lin {r : ι → ℝ} {F : ι → HForwardData D} {P : ι → HFwdPert D}
    (h : ∀ a, (F a).IsPerturbed (P a)) :
    (HForwardData.lin r F).IsPerturbed (HFwdPert.lin r P) := by
  intro i
  have hall : ∀ᵐ ω ∂μ, ∀ a, (F a).X i.succ ω = (F a).X i.castSucc ω
      + D.τ * ((F a).b i ω + (P a).χ i ω) + (D.step i).incrFun ((F a).sv i + (P a).γv i) ω :=
    Filter.eventually_all.mpr fun a => h a i
  have hsum : (HForwardData.lin r F).sv i + (HFwdPert.lin r P).γv i
      = ∑ a, r a • ((F a).sv i + (P a).γv i) := by
    rw [HForwardData.lin_sv, HFwdPert.lin_γv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (smul_add _ _ _).symm
  rw [hsum]
  filter_upwards [hall, (D.step i).incrFun_sum_smul r fun a => (F a).sv i + (P a).γv i]
    with ω hω hI
  simp only [HForwardData.lin, HFwdPert.lin, hω, hI]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Lin

end APosteriori.CoupledFBSDEJ
