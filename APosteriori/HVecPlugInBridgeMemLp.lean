/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecPlugInBridge

/-!
# The population/plug-in bridge for square-integrable coefficients

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)` on a grid of horizon
`N τ ≤ T`, and let `C = (b, σ, h, f, g)` be jointly Borel coefficients (§2.2) satisfying
Assumption C.1 with constant `L_μ`. Let `Θ` be a bare candidate along which the coefficients read
at its own laws are square integrable: `b`, `(σ, h)` and `f` at `(tᵢ, Θᵢ, Law Θᵢ)` for every node
`i < N`, and `g(X_N, Law X_N)`. Then the residuals of Definition 3.7 are square integrable and
`Eπ` is finite. Under Assumption C.1 the coefficients read at a law flow `ϱ` differ from those
read at the own laws by at most the deterministic constant `L_μ W₂` at every point, so they are
square integrable as well, and for every initial datum `ξ₀`, law flow `ϱ ⊂ P₂(H)` and terminal
law `ϱ_N ∈ P₂(ℝⁿ)` (Proposition C.2)

`|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`,

with `𝒲(ϱ) = max(maxᵢ W₂(μ̂ᵢ, ϱᵢ), W₂(Law X̂_N, ϱ_N))`.

## Main definitions

* `HVecTuple.evalAlongOfMemLp` — the square-integrable coefficients along the node states and
  their laws, as coefficient values of a vector tuple.
* `HVecTuple.plugAlongOfMemLp` — the coefficients along the node states read at a law flow, as
  coefficient values of a vector tuple.
* `HVecCand.followerOfMemLp`, `HVecCand.plugFollowerOfMemLp` — the vector tuples with the state
  of the candidate and these coefficient values.

## Main statements

* `HVecTuple.memLp_evalAtB_of_memLp`, `HVecTuple.memLp_evalAtS_of_memLp`,
  `HVecTuple.memLp_evalAtF_of_memLp`, `HVecTuple.memLp_evalAtG_of_memLp` — under Assumption C.1,
  a coefficient read at a law flow is square integrable when it is at the own laws.
* `HVecCand.abs_sqrt_EpiPlug_sub_le_of_memLp` — Proposition C.2 in the square-root scale.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori APosteriori.Spec APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {Θ : HVecTuple D n m} {C : Coeffs ν n m d} {T Lμ : ℝ}
  (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n)))

/-! ### Square integrability at a law flow -/

/-- Under Assumption C.1, the drift read at a law flow is square integrable when the drift read at
the own law is. -/
theorem memLp_evalAtB_of_memLp (hT : 0 ≤ T) (hJ : JointBorel T C) (hC : AssumptionC1 T Lμ C)
    {i : Fin N} {a : Fin n} (hb : MemLp (Θ.evalB C T i a) 2 μ) :
    MemLp (Θ.evalAtB C T ϱ i a) 2 μ := by
  refine memLp_of_sub_bounded hb
    ((adapted_evalAtB ϱ hT hJ i a).mono (D.le_ambient _)).aestronglyMeasurable
    (|Lμ * w2H (Θ.lawFlow i) (ϱ i)|) fun ω => ?_
  have h := Θ.sum_evalB_sub_evalAtB_sq_le ϱ hT hC i ω
  have h1 : (Θ.evalB C T i a ω - Θ.evalAtB C T ϱ i a ω) ^ 2
      ≤ ∑ a, (Θ.evalB C T i a ω - Θ.evalAtB C T ϱ i a ω) ^ 2 :=
    Finset.single_le_sum (f := fun a => (Θ.evalB C T i a ω - Θ.evalAtB C T ϱ i a ω) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp (h1.trans h)

/-- Under Assumption C.1, the forward integrand read at a law flow is square integrable when the
forward integrand read at the own law is. -/
theorem memLp_evalAtS_of_memLp (hT : 0 ≤ T) (hJ : JointBorel T C) (hC : AssumptionC1 T Lμ C)
    {i : Fin N} {a : Fin n} (hs : MemLp (Θ.evalS C T i a) 2 μ) :
    MemLp (Θ.evalAtS C T ϱ i a) 2 μ := by
  refine memLp_of_sub_bounded hs
    ((adapted_evalAtS ϱ hT hJ i a).mono (D.le_ambient _)).aestronglyMeasurable
    (Real.sqrt (2 * (Lμ * w2H (Θ.lawFlow i) (ϱ i)) ^ 2)) fun ω => ?_
  have h := Θ.sum_norm_evalS_sub_evalAtS_sq_le ϱ hT hC i ω
  have h1 : ‖Θ.evalS C T i a ω - Θ.evalAtS C T ϱ i a ω‖ ^ 2
      ≤ ∑ a, ‖Θ.evalS C T i a ω - Θ.evalAtS C T ϱ i a ω‖ ^ 2 :=
    Finset.single_le_sum (f := fun a => ‖Θ.evalS C T i a ω - Θ.evalAtS C T ϱ i a ω‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact Real.le_sqrt_of_sq_le (h1.trans h)

/-- Under Assumption C.1, the driver read at a law flow is square integrable when the driver read
at the own law is. -/
theorem memLp_evalAtF_of_memLp (hT : 0 ≤ T) (hJ : JointBorel T C) (hC : AssumptionC1 T Lμ C)
    {i : Fin N} {c : Fin m} (hf : MemLp (Θ.evalF C T i c) 2 μ) :
    MemLp (Θ.evalAtF C T ϱ i c) 2 μ := by
  refine memLp_of_sub_bounded hf
    ((adapted_evalAtF ϱ hT hJ i c).mono (D.le_ambient _)).aestronglyMeasurable
    (|Lμ * w2H (Θ.lawFlow i) (ϱ i)|) fun ω => ?_
  have h := Θ.sum_evalF_sub_evalAtF_sq_le ϱ hT hC i ω
  have h1 : (Θ.evalF C T i c ω - Θ.evalAtF C T ϱ i c ω) ^ 2
      ≤ ∑ c, (Θ.evalF C T i c ω - Θ.evalAtF C T ϱ i c ω) ^ 2 :=
    Finset.single_le_sum (f := fun c => (Θ.evalF C T i c ω - Θ.evalAtF C T ϱ i c ω) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp (h1.trans h)

/-- Under Assumption C.1, the terminal value read at a terminal law is square integrable when the
terminal value read at the law of the terminal state is. -/
theorem memLp_evalAtG_of_memLp (hJ : JointBorel T C) (hC : AssumptionC1 T Lμ C) {c : Fin m}
    (hg : MemLp (Θ.evalG C c) 2 μ) : MemLp (Θ.evalAtG C ρ c) 2 μ := by
  refine memLp_of_sub_bounded hg
    ((adapted_evalAtG ρ hJ c).mono (D.le_ambient _)).aestronglyMeasurable
    (|Lμ * w2P Θ.lawTerm ρ|) fun ω => ?_
  have h := Θ.sum_evalG_sub_evalAtG_sq_le ρ hC ω
  have h1 : (Θ.evalG C c ω - Θ.evalAtG C ρ c ω) ^ 2
      ≤ ∑ c, (Θ.evalG C c ω - Θ.evalAtG C ρ c ω) ^ 2 :=
    Finset.single_le_sum (f := fun c => (Θ.evalG C c ω - Θ.evalAtG C ρ c ω) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp (h1.trans h)

/-! ### Coefficient values -/

variable (Θ) in
/-- The coefficient values of `C` along the node states of `Θ` and their laws, when the interior
evaluations and the terminal value are square integrable. -/
noncomputable def evalAlongOfMemLp (hT : 0 ≤ T) (hJ : JointBorel T C) (hE : Θ.EvalMemLp C T)
    (hg : ∀ c, MemLp (Θ.evalG C c) 2 μ) : HVecCoeffData D n m where
  fwd a := ⟨fun i => Θ.evalB C T i a, fun i => Θ.evalS C T i a, fun i => hE.b i a,
    fun i => adapted_evalB hT hJ i a, fun i => hE.s i a, fun i => adapted_evalS hT hJ i a⟩
  bwd c := ⟨fun i => Θ.evalF C T i c, Θ.evalG C c, fun i => hE.f i c,
    fun i => adapted_evalF hT hJ i c, hg c, adapted_evalG hJ c⟩

variable (Θ) in
/-- The coefficients of `C` along the node states of `Θ`, read at the law flow `ϱ` and the
terminal law `ρ`, as coefficient values of a vector tuple, when the coefficients read at the own
laws are square integrable. -/
noncomputable def plugAlongOfMemLp (hT : 0 ≤ T) (hJ : JointBorel T C) (hC : AssumptionC1 T Lμ C)
    (hE : Θ.EvalMemLp C T) (hg : ∀ c, MemLp (Θ.evalG C c) 2 μ) : HVecCoeffData D n m where
  fwd a := ⟨fun i => Θ.evalAtB C T ϱ i a, fun i => Θ.evalAtS C T ϱ i a,
    fun i => memLp_evalAtB_of_memLp ϱ hT hJ hC (hE.b i a), fun i => adapted_evalAtB ϱ hT hJ i a,
    fun i => memLp_evalAtS_of_memLp ϱ hT hJ hC (hE.s i a), fun i => adapted_evalAtS ϱ hT hJ i a⟩
  bwd c := ⟨fun i => Θ.evalAtF C T ϱ i c, Θ.evalAtG C ρ c,
    fun i => memLp_evalAtF_of_memLp ϱ hT hJ hC (hE.f i c), fun i => adapted_evalAtF ϱ hT hJ i c,
    memLp_evalAtG_of_memLp ρ hJ hC (hg c), adapted_evalAtG ρ hJ c⟩

end HVecTuple

namespace HVecCand
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecCand D n m) {C : Coeffs ν n m d} {T Lμ : ℝ} (hT : 0 ≤ T) (hJ : JointBorel T C)
  (hC : AssumptionC1 T Lμ C) (hE : Θ.toTuple.EvalMemLp C T)
  (hg : ∀ c, MemLp (Θ.toTuple.evalG C c) 2 μ)
  (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n)))

/-! ### The two estimators as estimators of vector tuples -/

/-- The vector tuple with the state of the candidate and the coefficients of `C` read along it,
when they are square integrable. -/
noncomputable def followerOfMemLp : HVecTuple D n m :=
  Θ.toTuple.withCoeff (Θ.toTuple.evalAlongOfMemLp hT hJ hE hg)

/-- The vector tuple with the state of the candidate and the coefficients of `C` read along it at
the law flow `ϱ` and the terminal law `ρ`. -/
noncomputable def plugFollowerOfMemLp : HVecTuple D n m :=
  (Θ.followerOfMemLp hT hJ hE hg).withCoeff (Θ.toTuple.plugAlongOfMemLp ϱ ρ hT hJ hC hE hg)

/-- The estimator of the candidate is the estimator of the tuple with its state and the
coefficients read along it, with the initial residual energy `E|X₀ − ξ₀|²`. -/
theorem Epi_eq_EpiWith_of_memLp [NeZero N] (ξ₀ : Fin n → Ω → ℝ) :
    Θ.Epi C T ξ₀
      = (Θ.followerOfMemLp hT hJ hE hg).EpiWith (∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ) := by
  rw [HVecTuple.EpiWith_eq]
  rfl

/-- The plug-in estimator of the candidate is the estimator of the tuple with its state and the
coefficients read at the law flow, with the initial residual energy `E|X₀ − ξ₀|²`. -/
theorem EpiPlug_eq_EpiWith_of_memLp [NeZero N] (ξ₀ : Fin n → Ω → ℝ) :
    Θ.EpiPlug C T ξ₀ ϱ ρ
      = (Θ.plugFollowerOfMemLp hT hJ hC hE hg ϱ ρ).EpiWith
        (∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ) := by
  rw [HVecTuple.EpiWith_eq]
  rfl

/-! ### The node bounds -/

/-- The drift differences at a node: `∑ₐ E|δb_{a,j}|² ≤ (L_μ W₂(Law Θⱼ, ϱⱼ))²`. -/
theorem sum_norm_db_plug_sq_le_of_memLp (j : Fin N) :
    ∑ a, ‖((Θ.followerOfMemLp hT hJ hE hg).fwdTuple a).db
        ((Θ.plugFollowerOfMemLp hT hJ hC hE hg ϱ ρ).fwdTuple a) j‖ ^ 2
      ≤ (Lμ * w2H (Θ.toTuple.lawFlow j) (ϱ j)) ^ 2 := by
  simp only [HGridTuple.norm_db_sq]
  exact sum_integral_sq_le
    (F := fun a ω => Θ.toTuple.evalB C T j a ω - Θ.toTuple.evalAtB C T ϱ j a ω)
    (fun a => (hE.b j a).sub (HVecTuple.memLp_evalAtB_of_memLp ϱ hT hJ hC (hE.b j a)))
    fun ω => Θ.toTuple.sum_evalB_sub_evalAtB_sq_le ϱ hT hC j ω

/-- The forward-integrand differences at a node:
`∑ₐ E‖δs_{a,j}‖² = E|δσⱼ|²_F + E‖δhⱼ‖²_{L²(ν)} ≤ 2 (L_μ W₂(Law Θⱼ, ϱⱼ))²`. -/
theorem sum_eδs_plug_le_of_memLp (j : Fin N) :
    ∑ a, ((Θ.followerOfMemLp hT hJ hE hg).fwdTuple a).eδs
        ((Θ.plugFollowerOfMemLp hT hJ hC hE hg ϱ ρ).fwdTuple a) j
      ≤ (Real.sqrt 2 * (Lμ * w2H (Θ.toTuple.lawFlow j) (ϱ j))) ^ 2 := by
  refine sum_integral_norm_sq_le
    (F := fun a ω => Θ.toTuple.evalS C T j a ω - Θ.toTuple.evalAtS C T ϱ j a ω)
    (fun a => (hE.s j a).sub (HVecTuple.memLp_evalAtS_of_memLp ϱ hT hJ hC (hE.s j a)))
    fun ω => ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  exact Θ.toTuple.sum_norm_evalS_sub_evalAtS_sq_le ϱ hT hC j ω

/-- The driver differences at a node: `∑_c E|δf_{c,j}|² ≤ (L_μ W₂(Law Θⱼ, ϱⱼ))²`. -/
theorem sum_norm_df_plug_sq_le_of_memLp (j : Fin N) :
    ∑ c, ‖((Θ.plugFollowerOfMemLp hT hJ hC hE hg ϱ ρ).bwdTuple c).df
        ((Θ.followerOfMemLp hT hJ hE hg).bwdTuple c) j‖ ^ 2
      ≤ (Lμ * w2H (Θ.toTuple.lawFlow j) (ϱ j)) ^ 2 := by
  simp only [HGridTuple.norm_df_sq]
  refine sum_integral_sq_le
    (F := fun c ω => Θ.toTuple.evalAtF C T ϱ j c ω - Θ.toTuple.evalF C T j c ω)
    (fun c => (HVecTuple.memLp_evalAtF_of_memLp ϱ hT hJ hC (hE.f j c)).sub (hE.f j c))
    fun ω => ?_
  refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ => ?_)
    (Θ.toTuple.sum_evalF_sub_evalAtF_sq_le ϱ hT hC j ω)
  ring

/-- The terminal differences: `∑_c E|δg_c|² ≤ (L_μ W₂(Law X_N, ρ))²`. -/
theorem sum_norm_dg_plug_sq_le_of_memLp :
    ∑ c, ‖((Θ.followerOfMemLp hT hJ hE hg).bwdTuple c).dg
        ((Θ.plugFollowerOfMemLp hT hJ hC hE hg ϱ ρ).bwdTuple c)‖ ^ 2
      ≤ (Lμ * w2P Θ.toTuple.lawTerm ρ) ^ 2 := by
  simp only [HGridTuple.norm_dg_sq]
  exact sum_integral_sq_le
    (F := fun c ω => Θ.toTuple.evalG C c ω - Θ.toTuple.evalAtG C ρ c ω)
    (fun c => (hg c).sub (HVecTuple.memLp_evalAtG_of_memLp ρ hJ hC (hg c)))
    fun ω => Θ.toTuple.sum_evalG_sub_evalAtG_sq_le ρ hC ω

/-! ### Proposition C.2 -/

include hT hJ hC hE hg in
/-- **The population/plug-in bridge** (Proposition C.2): on a grid of horizon `N τ ≤ T`, for
jointly Borel coefficients (§2.2) satisfying Assumption C.1 with constant `L_μ` and a bare
candidate `Θ` along which the coefficients read at its own laws are square integrable, for every
initial datum `ξ₀`, every law flow `ϱ ⊂ P₂(H)` and every terminal law `ρ ∈ P₂(ℝⁿ)`,
`|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`. -/
theorem abs_sqrt_EpiPlug_sub_le_of_memLp [NeZero N] (hNT : (N : ℝ) * D.τ ≤ T)
    (ξ₀ : Fin n → Ω → ℝ) :
    |Real.sqrt (Θ.EpiPlug C T ξ₀ ϱ ρ) - Real.sqrt (Θ.Epi C T ξ₀)|
      ≤ 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ := by
  set A := Lμ * Θ.lawGap ϱ ρ with hA
  have hLx : ∀ i, 0 ≤ Lμ * w2H (Θ.toTuple.lawFlow i) (ϱ i) := fun i =>
    (norm_nonneg _).trans (hC.interior.b _ ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩ 0
      (Θ.toTuple.lawFlow i) (ϱ i))
  have hLy : 0 ≤ Lμ * w2P Θ.toTuple.lawTerm ρ :=
    (norm_nonneg _).trans (hC.terminal 0 Θ.toTuple.lawTerm ρ)
  obtain ⟨hA0, hAi, hAN⟩ : 0 ≤ A ∧ (∀ i, Lμ * w2H (Θ.toTuple.lawFlow i) (ϱ i) ≤ A)
      ∧ Lμ * w2P Θ.toTuple.lawTerm ρ ≤ A :=
    mul_max_sup'_bounds (fun i => w2H_nonneg _ _) (w2P_nonneg _ _) hLx hLy
  have hsq : ∀ {x : ℝ}, 0 ≤ x → x ≤ A → x ^ 2 ≤ A ^ 2 := fun hx h => pow_le_pow_left₀ hx h 2
  have hr : 0 ≤ ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _
  have hT' : 0 ≤ (N : ℝ) * D.τ := mul_nonneg (Nat.cast_nonneg _) D.τ_nonneg
  have key := HVecTuple.abs_sqrt_EpiWith_withCoeff_sub_le
    (Θ := Θ.followerOfMemLp hT hJ hE hg)
    (cd := Θ.toTuple.plugAlongOfMemLp ϱ ρ hT hJ hC hE hg) hr hA0
    (mul_nonneg (Real.sqrt_nonneg 2) hA0) hA0 hA0
    (fun j => (Θ.sum_norm_db_plug_sq_le_of_memLp hT hJ hC hE hg ϱ ρ j).trans
      (hsq (hLx j) (hAi j)))
    (fun j => (Θ.sum_eδs_plug_le_of_memLp hT hJ hC hE hg ϱ ρ j).trans
      (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg 2) (hLx j))
        (mul_le_mul_of_nonneg_left (hAi j) (Real.sqrt_nonneg 2)) 2))
    (fun j => (Θ.sum_norm_df_plug_sq_le_of_memLp hT hJ hC hE hg ϱ ρ j).trans
      (hsq (hLx j) (hAi j)))
    ((Θ.sum_norm_dg_plug_sq_le_of_memLp hT hJ hC hE hg ϱ ρ).trans (hsq hLy hAN))
  rw [Θ.EpiPlug_eq_EpiWith_of_memLp hT hJ hC hE hg ϱ ρ, Θ.Epi_eq_EpiWith_of_memLp hT hJ hE hg]
  refine key.trans ?_
  have hs : Real.sqrt ((N : ℝ) * D.τ) * (Real.sqrt 2 * A) ≤ Real.sqrt (2 * T) * A := by
    rw [← mul_assoc, ← Real.sqrt_mul hT', mul_comm ((N : ℝ) * D.τ) 2]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hA0
  have hc := one_add_two_mul_add_sqrt_le hT
  have e1 : (N : ℝ) * D.τ * A ≤ T * A := mul_le_mul_of_nonneg_right hNT hA0
  have e2 : (1 + 2 * T + Real.sqrt (2 * T)) * A ≤ 5 / 2 * (1 + T) * A :=
    mul_le_mul_of_nonneg_right hc hA0
  have e3 : 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ = 5 / 2 * (1 + T) * A := by
    rw [hA]
    ring
  rw [e3]
  nlinarith

end HVecCand

end APosteriori.CoupledFBSDEJ
