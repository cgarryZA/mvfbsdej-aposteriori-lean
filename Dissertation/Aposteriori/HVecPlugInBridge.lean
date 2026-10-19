/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecPlugIn

/-!
# The population/plug-in bridge

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)`, with node σ-algebras
inside a filtration `ℱ` at the nodes of the uniform grid `t_i = i T / N` and horizon `N τ ≤ T`, and
let `C = (b, σ, h, f, g)` be jointly Borel coefficients (2.3) satisfying the interior bound of
Assumption 2.3 at the nodes with constant `L`, (2.6), and Assumption C.1 with constant `L_μ`. For a
bare candidate `Θ`, an initial datum `ξ₀`, a law flow `ϱ = (ϱᵢ)_{i<N} ⊂ P₂(H)` and a terminal law
`ϱ_N ∈ P₂(ℝⁿ)` (Proposition C.2):

`|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`,

`Eπ ≤ 2 Eπ^plug(ϱ) + (25/2) L_μ² (1 + T)² 𝒲(ϱ)²`,
`Eπ^plug(ϱ) ≤ 2 Eπ + (25/2) L_μ² (1 + T)² 𝒲(ϱ)²`,

with `𝒲(ϱ) = max(maxᵢ W₂(μ̂ᵢ, ϱᵢ), W₂(Law X̂_N, ϱ_N))`.

The two estimators are those of two vector tuples with the state of the candidate
(`HVecCand.Epi_eq_EpiWith`, `HVecCand.EpiPlug_eq_EpiWith`), which differ only in their coefficient
values. With `A = L_μ 𝒲(ϱ) ≥ 0`, the node bounds give `E|δbⱼ|² ≤ A²`, `E|δσⱼ|²_F + E‖δhⱼ‖² ≤ 2A²`,
`E|δfⱼ|² ≤ A²` and `E|δg|² ≤ A²`, so the vector estimator moves by at most
`A + (T A + √T √2 A) + T A = (1 + 2T + √(2T)) A`, and `1 + 2T + √(2T) ≤ (5/2)(1 + T)`.

## Main definitions

* `HVecCand.resXAt`, `HVecCand.resYAt`, `HVecCand.EpiPlug` — the cumulative residual paths and
  the estimator read at a law flow.
* `HVecCand.lawGap` — the law discrepancy `𝒲(ϱ)`.
* `HVecCand.plugFollower` — the vector tuple with the state of the candidate and the coefficients
  read at the law flow.

## Main statements

* `one_add_two_mul_add_sqrt_le` — `1 + 2T + √(2T) ≤ (5/2)(1 + T)`.
* `HVecCand.EpiPlug_lawFlow` — at the laws of the candidate, the plug-in estimator is `Eπ`.
* `HVecCand.abs_sqrt_EpiPlug_sub_le` — Proposition C.2 in the square-root scale.
* `HVecCand.Epi_le_two_mul_EpiPlug_add`, `HVecCand.EpiPlug_le_two_mul_Epi_add` — the two
  squared forms.
-/

open MeasureTheory Filter WithLp Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec Dissertation.Aposteriori
  Dissertation.Aposteriori.Spec Dissertation.OneStep

namespace Dissertation.CoupledFBSDEJ

/-- `1 + 2T + √(2T) ≤ (5/2)(1 + T)` for `T ≥ 0`. -/
theorem one_add_two_mul_add_sqrt_le {T : ℝ} (hT : 0 ≤ T) :
    1 + 2 * T + Real.sqrt (2 * T) ≤ 5 / 2 * (1 + T) := by
  have h : Real.sqrt (2 * T) ≤ 3 / 2 + T / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (T - 1)]
  linarith

/-- A quantity whose square root is within `κ` of the square root of another is at most twice the
other plus `2κ²`. -/
theorem le_two_mul_add_two_mul_sq_of_abs_sqrt_sub_le {x y κ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |Real.sqrt y - Real.sqrt x| ≤ κ) : x ≤ 2 * y + 2 * κ ^ 2 := by
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have h2 : Real.sqrt x ≤ Real.sqrt y + κ := by
    have := (abs_sub_le_iff.mp h).2
    linarith
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, sq_nonneg (Real.sqrt y - κ)]

namespace HVecCand

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecCand D n m) (C : Coeffs ν n m d) (T : ℝ)

/-! ### The estimator read at a law flow -/

/-- **The cumulative forward residual path read at a law flow** on the forward coordinate `a`:
`Cˣᵢ(ϱ) = X_{i+1} − X₀ − ∑_{j ≤ i} (b(t_j, Θ_j, ϱ_j) τ + I_j (σ, h)(t_j, Θ_j, ϱ_j))`. -/
noncomputable def resXAt (ϱ : Fin N → P2 (TupleH ν n m d)) (i : Fin N) (a : Fin n) (ω : Ω) : ℝ :=
  Θ.X a i.succ ω - Θ.X a 0 ω
    - cum (fun j => D.τ * Θ.toTuple.evalAtB C T ϱ j a ω
      + D.incr j (Θ.toTuple.evalAtS C T ϱ j a) ω) i.succ

/-- **The cumulative backward residual path read at a law flow** on the backward coordinate `c`:
`Cʸᵢ(ϱ) = Y_{i+1} − Y₀ + ∑_{j ≤ i} (f(t_j, Θ_j, ϱ_j) τ − I_j (Z_j, U_j)) − M_{i+1}`. -/
noncomputable def resYAt (ϱ : Fin N → P2 (TupleH ν n m d)) (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  Θ.Y c i.succ ω - Θ.Y c 0 ω
    + cum (fun j => D.τ * Θ.toTuple.evalAtF C T ϱ j c ω - D.incr j (Θ.Z c j) ω) i.succ
    - Θ.M c i.succ ω

/-- **The plug-in estimator**: the estimator of Definition 3.9 with the node laws of the candidate
replaced by the law flow `ϱ` in every interior coefficient evaluation and the terminal law by `ρ`
in the terminal datum,
`Eπ^plug(ϱ) = E|X₀ − ξ₀|² + E|Y_N − g(X_N, ρ)|² + maxᵢ E|Cˣᵢ(ϱ)|² + maxᵢ E|Cʸᵢ(ϱ)|²`. -/
noncomputable def EpiPlug [NeZero N] (ξ₀ : Fin n → Ω → ℝ) (ϱ : Fin N → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ
    + ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalAtG C ρ c ω) ^ 2 ∂μ
    + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, Θ.resXAt C T ϱ i a ω ^ 2 ∂μ)
    + Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ c, ∫ ω, Θ.resYAt C T ϱ i c ω ^ 2 ∂μ)

/-- **At the laws of the candidate, the plug-in estimator is the estimator**: `Eπ^plug(ϱ) = Eπ`
for `ϱᵢ = Law Θᵢ` and `ρ = Law X_N`. -/
theorem EpiPlug_lawFlow [NeZero N] (ξ₀ : Fin n → Ω → ℝ) :
    Θ.EpiPlug C T ξ₀ Θ.toTuple.lawFlow Θ.toTuple.lawTerm = Θ.Epi C T ξ₀ :=
  rfl

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem EpiPlug_nonneg [NeZero N] (ξ₀ : Fin n → Ω → ℝ) (ϱ : Fin N → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) : 0 ≤ Θ.EpiPlug C T ξ₀ ϱ ρ := by
  have hsq : ∀ f : Ω → ℝ, 0 ≤ ∫ ω, f ω ^ 2 ∂μ := fun f => integral_nonneg fun ω => sq_nonneg _
  have h1 : 0 ≤ ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ := Finset.sum_nonneg fun a _ => hsq _
  have h2 : 0 ≤ ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalAtG C ρ c ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun c _ => hsq _
  have h3 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => ∑ a, ∫ ω, Θ.resXAt C T ϱ i a ω ^ 2 ∂μ) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, NeZero.pos N⟩)
      (Finset.sum_nonneg fun a _ => hsq _)
  have h4 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => ∑ c, ∫ ω, Θ.resYAt C T ϱ i c ω ^ 2 ∂μ) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, NeZero.pos N⟩)
      (Finset.sum_nonneg fun c _ => hsq _)
  unfold EpiPlug
  positivity

/-- **The law discrepancy** of a law flow `ϱ` and a terminal law `ρ` against the laws of the
candidate: `𝒲(ϱ) = max(maxᵢ W₂(Law Θᵢ, ϱᵢ), W₂(Law X_N, ρ))`, with the Hilbert-norm `W₂` on
`P₂(H)` and the Euclidean `W₂` on `P₂(ℝⁿ)`. -/
noncomputable def lawGap [NeZero N] (ϱ : Fin N → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun i => w2H (Θ.toTuple.lawFlow i) (ϱ i))
    (w2P Θ.toTuple.lawTerm ρ)

theorem lawGap_nonneg [NeZero N] (ϱ : Fin N → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) : 0 ≤ Θ.lawGap ϱ ρ :=
  (w2P_nonneg _ _).trans (le_max_right _ _)

/-! ### The two estimators as estimators of vector tuples -/

variable {C T} {Lμ L : ℝ} {ℱ : Filtration ℝ mΩ} (hT : 0 ≤ T) (hJ : JointBorel T C)
  (hD : D.LeFiltration ℱ T) (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
  (hLT : TerminalLipschitz ℱ μ T L C.g) (hC : AssumptionC1 T Lμ C)
  (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n)))

/-- The vector tuple with the state of the candidate and the coefficients of `C` read along it at
the law flow `ϱ` and the terminal law `ρ`. -/
noncomputable def plugFollower : HVecTuple D n m :=
  (Θ.follower hT hJ hD hL hLT).withCoeff (Θ.toTuple.plugAlong ϱ ρ hT hJ hD hL hLT hC)

/-- The estimator of the candidate is the estimator of its follower with the initial residual
energy `E|X₀ − ξ₀|²`. -/
theorem Epi_eq_EpiWith [NeZero N] (ξ₀ : Fin n → Ω → ℝ) :
    Θ.Epi C T ξ₀
      = (Θ.follower hT hJ hD hL hLT).EpiWith (∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ) := by
  rw [HVecTuple.EpiWith_eq]
  rfl

/-- The plug-in estimator of the candidate is the estimator of the tuple with its state and the
coefficients read at the law flow, with the initial residual energy `E|X₀ − ξ₀|²`. -/
theorem EpiPlug_eq_EpiWith [NeZero N] (ξ₀ : Fin n → Ω → ℝ) :
    Θ.EpiPlug C T ξ₀ ϱ ρ
      = (Θ.plugFollower hT hJ hD hL hLT hC ϱ ρ).EpiWith
        (∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ) := by
  rw [HVecTuple.EpiWith_eq]
  rfl

/-! ### The node bounds -/

/-- The drift differences at a node: `∑ₐ E|δb_{a,j}|² ≤ (L_μ W₂(Law Θⱼ, ϱⱼ))²`. -/
theorem sum_norm_db_plug_sq_le (j : Fin N) :
    ∑ a, ‖((Θ.follower hT hJ hD hL hLT).fwdTuple a).db
        ((Θ.plugFollower hT hJ hD hL hLT hC ϱ ρ).fwdTuple a) j‖ ^ 2
      ≤ (Lμ * w2H (Θ.toTuple.lawFlow j) (ϱ j)) ^ 2 := by
  simp only [HGridTuple.norm_db_sq]
  exact sum_integral_sq_le
    (F := fun a ω => Θ.toTuple.evalB C T j a ω - Θ.toTuple.evalAtB C T ϱ j a ω)
    (fun a => (HVecTuple.memLp_evalB hT hJ hD hL j a).sub
      (HVecTuple.memLp_evalAtB ϱ hT hJ hD hL hC j a))
    fun ω => Θ.toTuple.sum_evalB_sub_evalAtB_sq_le ϱ hT hC j ω

/-- The forward-integrand differences at a node:
`∑ₐ E‖δs_{a,j}‖² = E|δσⱼ|²_F + E‖δhⱼ‖²_{L²(ν)} ≤ 2 (L_μ W₂(Law Θⱼ, ϱⱼ))²`. -/
theorem sum_eδs_plug_le (j : Fin N) :
    ∑ a, ((Θ.follower hT hJ hD hL hLT).fwdTuple a).eδs
        ((Θ.plugFollower hT hJ hD hL hLT hC ϱ ρ).fwdTuple a) j
      ≤ (Real.sqrt 2 * (Lμ * w2H (Θ.toTuple.lawFlow j) (ϱ j))) ^ 2 := by
  refine sum_integral_norm_sq_le
    (F := fun a ω => Θ.toTuple.evalS C T j a ω - Θ.toTuple.evalAtS C T ϱ j a ω)
    (fun a => (HVecTuple.memLp_evalS hT hJ hD hL j a).sub
      (HVecTuple.memLp_evalAtS ϱ hT hJ hD hL hC j a)) fun ω => ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  exact Θ.toTuple.sum_norm_evalS_sub_evalAtS_sq_le ϱ hT hC j ω

/-- The driver differences at a node: `∑_c E|δf_{c,j}|² ≤ (L_μ W₂(Law Θⱼ, ϱⱼ))²`. -/
theorem sum_norm_df_plug_sq_le (j : Fin N) :
    ∑ c, ‖((Θ.plugFollower hT hJ hD hL hLT hC ϱ ρ).bwdTuple c).df
        ((Θ.follower hT hJ hD hL hLT).bwdTuple c) j‖ ^ 2
      ≤ (Lμ * w2H (Θ.toTuple.lawFlow j) (ϱ j)) ^ 2 := by
  simp only [HGridTuple.norm_df_sq]
  refine sum_integral_sq_le
    (F := fun c ω => Θ.toTuple.evalAtF C T ϱ j c ω - Θ.toTuple.evalF C T j c ω)
    (fun c => (HVecTuple.memLp_evalAtF ϱ hT hJ hD hL hC j c).sub
      (HVecTuple.memLp_evalF hT hJ hD hL j c)) fun ω => ?_
  refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ => ?_)
    (Θ.toTuple.sum_evalF_sub_evalAtF_sq_le ϱ hT hC j ω)
  ring

/-- The terminal differences: `∑_c E|δg_c|² ≤ (L_μ W₂(Law X_N, ρ))²`. -/
theorem sum_norm_dg_plug_sq_le :
    ∑ c, ‖((Θ.follower hT hJ hD hL hLT).bwdTuple c).dg
        ((Θ.plugFollower hT hJ hD hL hLT hC ϱ ρ).bwdTuple c)‖ ^ 2
      ≤ (Lμ * w2P Θ.toTuple.lawTerm ρ) ^ 2 := by
  simp only [HGridTuple.norm_dg_sq]
  exact sum_integral_sq_le
    (F := fun c ω => Θ.toTuple.evalG C c ω - Θ.toTuple.evalAtG C ρ c ω)
    (fun c => (HVecTuple.memLp_evalG hT hJ hD hLT c).sub
      (HVecTuple.memLp_evalAtG ρ hT hJ hD hLT hC c))
    fun ω => Θ.toTuple.sum_evalG_sub_evalAtG_sq_le ρ hC ω

/-! ### Proposition C.2 -/

include hT hJ hD hL hLT hC in
/-- **The population/plug-in bridge** (Proposition C.2): on a grid of horizon `N τ ≤ T`, under the
interior bound of Assumption 2.3 at the nodes, (2.6), (2.3) and Assumption C.1 with constant
`L_μ`, for every bare candidate `Θ`, every initial datum `ξ₀`, every law flow `ϱ ⊂ P₂(H)` and
every terminal law `ρ ∈ P₂(ℝⁿ)`, `|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`. -/
theorem abs_sqrt_EpiPlug_sub_le [NeZero N] (hNT : (N : ℝ) * D.τ ≤ T)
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
  have key := HVecTuple.abs_sqrt_EpiWith_withCoeff_sub_le (Θ := Θ.follower hT hJ hD hL hLT)
    (cd := Θ.toTuple.plugAlong ϱ ρ hT hJ hD hL hLT hC) hr hA0
    (mul_nonneg (Real.sqrt_nonneg 2) hA0) hA0 hA0
    (fun j => (Θ.sum_norm_db_plug_sq_le hT hJ hD hL hLT hC ϱ ρ j).trans
      (hsq (hLx j) (hAi j)))
    (fun j => (Θ.sum_eδs_plug_le hT hJ hD hL hLT hC ϱ ρ j).trans
      (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg 2) (hLx j))
        (mul_le_mul_of_nonneg_left (hAi j) (Real.sqrt_nonneg 2)) 2))
    (fun j => (Θ.sum_norm_df_plug_sq_le hT hJ hD hL hLT hC ϱ ρ j).trans
      (hsq (hLx j) (hAi j)))
    ((Θ.sum_norm_dg_plug_sq_le hT hJ hD hL hLT hC ϱ ρ).trans (hsq hLy hAN))
  rw [Θ.EpiPlug_eq_EpiWith hT hJ hD hL hLT hC ϱ ρ, Θ.Epi_eq_EpiWith hT hJ hD hL hLT]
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

include hT hJ hD hL hLT hC in
/-- **The first squared form of Proposition C.2**:
`Eπ ≤ 2 Eπ^plug(ϱ) + (25/2) L_μ² (1 + T)² 𝒲(ϱ)²`. -/
theorem Epi_le_two_mul_EpiPlug_add [NeZero N] (hNT : (N : ℝ) * D.τ ≤ T)
    (ξ₀ : Fin n → Ω → ℝ) :
    Θ.Epi C T ξ₀
      ≤ 2 * Θ.EpiPlug C T ξ₀ ϱ ρ + 25 / 2 * Lμ ^ 2 * (1 + T) ^ 2 * Θ.lawGap ϱ ρ ^ 2 := by
  have h := le_two_mul_add_two_mul_sq_of_abs_sqrt_sub_le (Θ.Epi_nonneg C T ξ₀)
    (Θ.EpiPlug_nonneg C T ξ₀ ϱ ρ) (Θ.abs_sqrt_EpiPlug_sub_le hT hJ hD hL hLT hC ϱ ρ hNT ξ₀)
  linarith

include hT hJ hD hL hLT hC in
/-- **The second squared form of Proposition C.2**:
`Eπ^plug(ϱ) ≤ 2 Eπ + (25/2) L_μ² (1 + T)² 𝒲(ϱ)²`. -/
theorem EpiPlug_le_two_mul_Epi_add [NeZero N] (hNT : (N : ℝ) * D.τ ≤ T)
    (ξ₀ : Fin n → Ω → ℝ) :
    Θ.EpiPlug C T ξ₀ ϱ ρ
      ≤ 2 * Θ.Epi C T ξ₀ + 25 / 2 * Lμ ^ 2 * (1 + T) ^ 2 * Θ.lawGap ϱ ρ ^ 2 := by
  have h := le_two_mul_add_two_mul_sq_of_abs_sqrt_sub_le (Θ.EpiPlug_nonneg C T ξ₀ ϱ ρ)
    (Θ.Epi_nonneg C T ξ₀)
    ((abs_sub_comm _ _).trans_le (Θ.abs_sqrt_EpiPlug_sub_le hT hJ hD hL hLT hC ϱ ρ hNT ξ₀))
  linarith

end HVecCand

end Dissertation.CoupledFBSDEJ
