/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MModeAffine
import APosteriori.CoupledFBSDEJ.Dissipation

/-!
# The discrete feedback of the linear benchmark

§6.1.1 of the a-posteriori paper. Let `Θ` be an exact discrete solution of the linear benchmark,
`σ = σ₀ − β₁ Gᵀ Z`, `h = h₀ − β₁ Gᵀ U`, with `β₁, β₂ ≥ 0`, and let `Pᵢ` be the matrix Riccati
recursion `P_N = G`, `Pᵢ = (I + β₁ τ P_{i+1} Gᵀ)⁻¹ (P_{i+1} + β₂ τ G)`. Since
`Y_{i+1} = P_{i+1} X_{i+1} + p_{i+1}` with a deterministic offset, the forward step splits
`Y_{i+1}` into an `ℱᵢ`-measurable part and the increment `Iᵢ(P_{i+1} sᵢ)` of the forward
integrands `sᵢ = (σᵢ, hᵢ)`; the backward step splits it into `Yᵢ − τ fᵢ`, the increment `Iᵢ Zᵢ`
and the martingale increment, and the uniqueness of that decomposition gives
`(Zᵢ, Uᵢ) = P_{i+1} (σᵢ, hᵢ)`. With the benchmark coefficients,

`(I + β₁ P_{i+1} Gᵀ) Zᵢ = P_{i+1} σ₀`, `(I + β₁ P_{i+1} Gᵀ) Uᵢ(e) = P_{i+1} h₀(e)`,

the jump system mark by mark. There is no `τ` in these systems: they match martingale
coefficients. The matrix `I + c P_{i+1} Gᵀ`, `c ≥ 0`, is `U diag(1 + c P⁽ᵏ⁾_{i+1} λₖ) Uᵀ` in the
eigenbasis of `G Gᵀ`, so its eigenvalues are at least `1` and both systems are uniquely solvable,
`Zᵢ = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} σ₀`.

## Main statements

* `HLinearBase.posSemidef_riccatiMat_mul_transpose` — `Pᵢ Gᵀ` is symmetric positive
  semidefinite.
* `HLinearBase.isUnit_one_add_smul_riccatiMat` — `I + c Pᵢ Gᵀ` is invertible for `c ≥ 0`.
* `HLinearBase.one_le_of_mem_spectrum_one_add_smul_riccatiMat` — its eigenvalues are at least
  `1`.
* `HBackwardData.Zv_eq_of_Y_succ` — the integrand of the one-step decomposition.
* `HLinearBase.existsUnique_feedbackZ`, `HLinearBase.existsUnique_feedbackU` — both feedback
  systems are uniquely solvable, the jump system in `L²(ν; ℝᵐ)` mark by mark.
* `HVecTuple.Z_ae_eq_of_benchCoeffs` — `(Zᵢ, Uᵢ) = P_{i+1} (σᵢ, hᵢ)` coordinatewise.
* `HVecTuple.zuAt_ae_eq_of_benchCoeffs` — the same identity for the integrand state.
* `HVecTuple.feedbackZ_of_benchCoeffs`, `HVecTuple.feedbackU_of_benchCoeffs` — the two feedback
  systems.
* `HVecTuple.feedback_explicit_of_benchCoeffs` — `Zᵢ = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} σ₀` and
  `Uᵢ = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} h₀`.
-/

open MeasureTheory Filter Matrix WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The feedback matrix -/

namespace HLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {N m n : ℕ} (D : HGridDrivers μ N H) {G : Matrix (Fin m) (Fin n) ℝ}
  {β₁ β₂ : ℝ}

/-- `Pᵢ Gᵀ = U diag(P⁽ᵏ⁾ᵢ λₖ) Uᵀ` in the eigenbasis of `G Gᵀ`. -/
theorem riccatiMat_mul_transpose (E : EigenData G) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (i : Fin (N + 1)) :
    riccatiMat G β₁ β₂ D.τ N i * Gᵀ
      = E.U * diagonal (fun k => P D (β₁ * E.lam k) β₂ i * E.lam k) * E.Uᵀ := by
  rw [riccatiMat_eq D E hβ₁ hβ₂, E.conj_mul_transpose]

/-- **`Pᵢ Gᵀ` is symmetric positive semidefinite** for `β₁, β₂ ≥ 0`. -/
theorem posSemidef_riccatiMat_mul_transpose (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    (riccatiMat G β₁ β₂ D.τ N i * Gᵀ).PosSemidef := by
  obtain ⟨E⟩ := exists_eigenData G
  rw [riccatiMat_mul_transpose D E hβ₁ hβ₂]
  have hd : (diagonal fun k => P D (β₁ * E.lam k) β₂ i * E.lam k).PosSemidef :=
    Matrix.PosSemidef.diagonal fun k =>
      mul_nonneg (P_nonneg D (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ i) (E.lam_nonneg k)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.mul_mul_conjTranspose_same E.U

/-- **`I + c Pᵢ Gᵀ` is invertible** for every `c ≥ 0`, `β₁, β₂ ≥ 0`. -/
theorem isUnit_one_add_smul_riccatiMat (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {c : ℝ} (hc : 0 ≤ c)
    (i : Fin (N + 1)) : IsUnit (1 + c • (riccatiMat G β₁ β₂ D.τ N i * Gᵀ)) := by
  obtain ⟨E⟩ := exists_eigenData G
  set a : Fin m → ℝ := fun k => 1 + c * (P D (β₁ * E.lam k) β₂ i * E.lam k)
  have ha : ∀ k, a k ≠ 0 := fun k => by
    have := mul_nonneg hc
      (mul_nonneg (P_nonneg D (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ i) (E.lam_nonneg k))
    exact (lt_of_lt_of_le one_pos (le_add_of_nonneg_right this)).ne'
  rw [riccatiMat_mul_transpose D E hβ₁ hβ₂, E.one_add_smul_conj]
  haveI := invertibleOfLeftInverse _ _ (E.conj_inv_mul a ha)
  exact isUnit_of_invertible _

/-- The quadratic form of `I + c Pᵢ Gᵀ` dominates the squared norm, for `c ≥ 0`. -/
theorem dotProduct_le_one_add_smul_riccatiMat (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {c : ℝ}
    (hc : 0 ≤ c) (i : Fin (N + 1)) (v : Fin m → ℝ) :
    1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((1 + c • (riccatiMat G β₁ β₂ D.τ N i * Gᵀ)) *ᵥ v) := by
  obtain ⟨E⟩ := exists_eigenData G
  set e : Fin m → ℝ := fun k => P D (β₁ * E.lam k) β₂ i * E.lam k
  have he : ∀ k, 0 ≤ e k := fun k =>
    mul_nonneg (P_nonneg D (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ i) (E.lam_nonneg k)
  rw [riccatiMat_mul_transpose D E hβ₁ hβ₂, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, one_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  have h : 0 ≤ (Matrix.transpose E.U *ᵥ v) ⬝ᵥ (diagonal e *ᵥ (E.Uᵀ *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun k _ => by
      have := he k
      nlinarith [mul_self_nonneg ((E.Uᵀ *ᵥ v) k)]
  nlinarith

/-- **The eigenvalues of `I + c Pᵢ Gᵀ` are at least `1`**, for `c ≥ 0`, `β₁, β₂ ≥ 0`. -/
theorem one_le_of_mem_spectrum_one_add_smul_riccatiMat (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {c : ℝ}
    (hc : 0 ≤ c) (i : Fin (N + 1)) {μ' : ℝ}
    (hμ : μ' ∈ spectrum ℝ (1 + c • (riccatiMat G β₁ β₂ D.τ N i * Gᵀ))) : 1 ≤ μ' :=
  Dissipation.le_of_mem_spectrum (dotProduct_le_one_add_smul_riccatiMat D hβ₁ hβ₂ hc i) hμ

end HLinearBase

/-! ### The feedback systems -/

section Algebra

variable {m n k : ℕ} {G P' : Matrix (Fin m) (Fin n) ℝ} {β₁ : ℝ}

/-- `Z = P (S − β₁ Gᵀ Z)` gives `(I + β₁ P Gᵀ) Z = P S`. -/
theorem one_add_smul_mul_eq_of_eq {Z : Matrix (Fin m) (Fin k) ℝ} {S : Matrix (Fin n) (Fin k) ℝ}
    (h : Z = P' * (S - β₁ • (Gᵀ * Z))) : (1 + β₁ • (P' * Gᵀ)) * Z = P' * S := by
  rw [Matrix.mul_sub, Matrix.mul_smul] at h
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  nth_rewrite 1 [h]
  exact sub_add_cancel _ _

/-- `z = P (s − β₁ Gᵀ z)` gives `(I + β₁ P Gᵀ) z = P s`. -/
theorem one_add_smul_mulVec_eq_of_eq {z : Fin m → ℝ} {s : Fin n → ℝ}
    (h : z = P' *ᵥ (s - β₁ • (Gᵀ *ᵥ z))) : (1 + β₁ • (P' * Gᵀ)) *ᵥ z = P' *ᵥ s := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at h
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  nth_rewrite 1 [h]
  exact sub_add_cancel _ _

/-- **A matrix system with an invertible matrix is uniquely solvable**: `M Z = B` has exactly
one solution. -/
theorem existsUnique_mul_eq {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M)
    (B : Matrix (Fin m) (Fin k) ℝ) : ∃! Z : Matrix (Fin m) (Fin k) ℝ, M * Z = B := by
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨M⁻¹ * B, ?_, fun Z hZ => ?_⟩
  · change M * (M⁻¹ * B) = B
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hd, Matrix.one_mul]
  · rw [← hZ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hd, Matrix.one_mul]

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- `(A x)` read through `ofLp` is `A *ᵥ x`. -/
theorem ofLp_GX (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (GX A x).ofLp = A *ᵥ x.ofLp := by
  rw [← toLp_ofLp 2 x, GX_toLp, ofLp_toLp, ofLp_toLp]

/-- The adjoint of `GZ` in coordinates: `(Gᵀ z)_{aj} = ∑_c G_{ca} z_{cj}`. -/
theorem adjoint_GZ_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin m × Fin d)) (a : Fin n) (j : Fin d) :
    ContinuousLinearMap.adjoint (GZ G) z (a, j) = ∑ c, G c a * z (c, j) := by
  have h := adjoint_GZ_toLp_apply G z.ofLp a j
  simpa [Matrix.mulVec, dotProduct] using h

/-- **The jump system with an invertible matrix is uniquely solvable**: there is exactly one
`U ∈ L²(ν; ℝᵐ)` with `M U(e) = A h(e)` for `ν`-almost every mark `e`. -/
theorem existsUnique_mulVec_ae_eq {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M)
    (A : Matrix (Fin m) (Fin n) ℝ) (h : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) :
    ∃! U : Lp (EuclideanSpace ℝ (Fin m)) 2 ν, ∀ᵐ e ∂ν, M *ᵥ (U e).ofLp = A *ᵥ (h e).ofLp := by
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨GU (M⁻¹ * A) ν h, ?_, fun U hU => ?_⟩
  · filter_upwards [coeFn_GU (M⁻¹ * A) ν h] with e he
    rw [he, ofLp_GX, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hd,
      Matrix.one_mul]
  · refine Lp.ext ?_
    filter_upwards [hU, coeFn_GU (M⁻¹ * A) ν h] with e h1 h2
    rw [h2]
    refine WithLp.ofLp_injective 2 ?_
    rw [ofLp_GX, ← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hd,
      Matrix.one_mulVec]

end Algebra

namespace HLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {N m n : ℕ} (D : HGridDrivers μ N H) {G : Matrix (Fin m) (Fin n) ℝ}
  {β₁ β₂ : ℝ}

/-- **The Brownian feedback system is uniquely solvable**, for `β₁, β₂ ≥ 0`: with
`M = I + β₁ Pᵢ Gᵀ`, `M Z = Pᵢ S` has exactly one solution `Z ∈ ℝ^{m×k}`. -/
theorem existsUnique_feedbackZ (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) {k : ℕ}
    (S : Matrix (Fin n) (Fin k) ℝ) :
    ∃! Z : Matrix (Fin m) (Fin k) ℝ,
      (1 + β₁ • (riccatiMat G β₁ β₂ D.τ N i * Gᵀ)) * Z = riccatiMat G β₁ β₂ D.τ N i * S :=
  existsUnique_mul_eq (isUnit_one_add_smul_riccatiMat D hβ₁ hβ₂ hβ₁ i) _

/-- **The jump feedback system is uniquely solvable**, for `β₁, β₂ ≥ 0`: there is exactly one
`U ∈ L²(ν; ℝᵐ)` with `(I + β₁ Pᵢ Gᵀ) U(e) = Pᵢ h₀(e)` for `ν`-almost every mark. -/
theorem existsUnique_feedbackU {E : Type*} [MeasurableSpace E] {ν : Measure E} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) :
    ∃! U : Lp (EuclideanSpace ℝ (Fin m)) 2 ν, ∀ᵐ e ∂ν,
      (1 + β₁ • (riccatiMat G β₁ β₂ D.τ N i * Gᵀ)) *ᵥ (U e).ofLp
        = riccatiMat G β₁ β₂ D.τ N i *ᵥ (h₀ e).ofLp :=
  existsUnique_mulVec_ae_eq (isUnit_one_add_smul_riccatiMat D hβ₁ hβ₂ hβ₁ i) _ h₀

/-- A matrix sequence satisfying the Riccati recursion `P_N = G`,
`Pᵢ = (I + β₁ τ P_{i+1} Gᵀ)⁻¹ (P_{i+1} + β₂ τ G)` is `riccatiMat`. -/
theorem eq_riccatiMat_of_rec {τ : ℝ} {Pr : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ}
    (hl : Pr (Fin.last N) = G)
    (hc : ∀ i : Fin N,
      Pr i.castSucc = (1 + (β₁ * τ) • (Pr i.succ * Gᵀ))⁻¹ * (Pr i.succ + (β₂ * τ) • G)) :
    Pr = riccatiMat G β₁ β₂ τ N := by
  funext i
  induction i using Fin.reverseInduction with
  | last => rw [hl, riccatiMat_last]
  | cast i ih => rw [hc i, ih, riccatiMat_castSucc]

end HLinearBase

/-! ### The integrand of the one-step decomposition -/

section OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} {D : HGridDrivers μ N H}

/-- **The integrand of the one-step decomposition**: if the backward Euler relation holds at the
node `i` and `Y_{i+1} = A + Iᵢ V` with `A` an `ℱᵢ`-measurable square-integrable variable, then
`Zᵢ = V`. -/
theorem HBackwardData.Zv_eq_of_Y_succ (B : HBackwardData D) (i : Fin N)
    (hB : B.Y i.succ =ᵐ[μ] fun ω => B.Y i.castSucc ω - D.τ * B.f i ω
      + (D.step i).incrFun (B.Zv i) ω + (B.M i.succ ω - B.M i.castSucc ω))
    {A : Ω → ℝ} (hA : MemLp A 2 μ) (hAm : StronglyMeasurable[D.ℱ i.castSucc] A)
    (V : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ)
    (hY : B.Y i.succ =ᵐ[μ] fun ω => A ω + (D.step i).incrFun V ω) : B.Zv i = V := by
  obtain ⟨hM, hYA⟩ := B.dM_ae_eq_zero_of_Y_succ i hB hA hAm V hY
  have hI : (D.step i).I (V - B.Zv i) = 0 := by
    refine Lp.ext ?_
    filter_upwards [(D.step i).coeFn_I_ae_eq_incrFun (V - B.Zv i),
      (D.step i).incrFun_sub V (B.Zv i), hB, hY, hM, hYA,
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with ω h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h7, Pi.sub_apply, Pi.zero_apply]
    simp only [Pi.zero_apply] at h5
    rw [h3] at h4
    linarith
  have h0 : ‖V - B.Zv i‖ = 0 := by
    have h := (D.step i).norm_I (V - B.Zv i)
    rw [hI, norm_zero] at h
    have hτ : 0 < Real.sqrt D.τ := Real.sqrt_pos.mpr D.τ_pos
    exact (mul_eq_zero.mp h.symm).resolve_left hτ.ne'
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

end OneStep

/-! ### The benchmark -/

section Benchmark

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {T : ℝ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Θ : HVecTuple D n m}

/-- **The integrands of an exact solution of the linear benchmark** are the next-node Riccati
matrix applied to the forward integrands: `Z_{c,i} = ∑ₐ (P_{i+1})_{ca} s_{a,i}`, almost surely,
for `β₁, β₂ ≥ 0`. -/
theorem Z_ae_eq_of_benchCoeffs (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (i : Fin N) (c : Fin m) :
    (Θ.bwd c).Z i =ᵐ[μ]
      fun ω => ∑ a, riccatiMat G β₁ β₂ D.τ N i.succ c a • (Θ.fwd a).s i ω := by
  obtain ⟨p, hp⟩ := exists_Y_ae_eq_riccatiMat_of_benchCoeffs hβ₁ hβ₂ hs hf i.succ
  set P' := riccatiMat G β₁ β₂ D.τ N i.succ with hP'
  have hsum : MemLp (fun ω => ∑ a, P' c a • (Θ.fwd a).s i ω) 2 μ :=
    memLp_finsetSum _ fun a _ => ((Θ.fwd a).memLp_s i).const_smul (P' c a)
  have hsumm : StronglyMeasurable[D.ℱ i.castSucc] (fun ω => ∑ a, P' c a • (Θ.fwd a).s i ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun a _ => ((Θ.fwd a).adapted_s i).const_smul (P' c a)
  have hZ := (Θ.bwd c).Zv_eq_of_Y_succ i ((hs.bwd c).backward i)
    (A := fun ω => ∑ a, P' c a * ((Θ.fwd a).X i.castSucc ω + D.τ * (Θ.fwd a).b i ω) + p c)
    ((memLp_finsetSum _ fun a _ => (((Θ.fwd a).memLp_X i.castSucc).add
      (((Θ.fwd a).memLp_b i).const_mul D.τ)).const_mul (P' c a)).add (memLp_const (p c)))
    ((Finset.stronglyMeasurable_fun_sum _ fun a _ => (((Θ.fwd a).adapted_X i.castSucc).add
      (((Θ.fwd a).adapted_b i).const_mul D.τ)).const_mul (P' c a)).add stronglyMeasurable_const)
    (∑ a, P' c a • (Θ.fwd a).sv i) (by
      filter_upwards [hp c, ae_all_iff.mpr fun a => hs.fwd a i,
        (D.step i).incrFun_sum_smul (fun a => P' c a) fun a => (Θ.fwd a).sv i]
        with ω h1 h2 h3
      rw [h1, h3]
      simp only [h2, mul_add, Finset.sum_add_distrib]
      ring)
  simp only [HForwardData.sv, HBackwardData.Zv] at hZ
  rw [← toLpMeas_sum_smul _ (fun a => P' c a) (fun a => (Θ.fwd a).s i)
    (fun a => (Θ.fwd a).memLp_s i) (fun a => (Θ.fwd a).adapted_s i) hsum hsumm] at hZ
  have h2 := congrArg Subtype.val hZ
  simp only [coe_toLpMeas] at h2
  exact (MemLp.toLp_eq_toLp_iff _ _).mp h2

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The Brownian component of the integrand of the backward coordinate `c` is the row `c` of the
Brownian integrand state. -/
theorem fst_Z_apply (i : Fin N) (ω : Ω) (c : Fin m) (j : Fin d) :
    ((Θ.bwd c).Z i ω).fst j = (Θ.zuAt i ω).fst (c, j) := by
  rw [← integrandCoordEquiv_zuAt, integrandCoordEquiv_apply]
  rfl

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The jump component of the integrand of the backward coordinate `c` is the coordinate `c` of
the jump integrand state. -/
theorem snd_Z_eq (i : Fin N) (ω : Ω) (c : Fin m) :
    ((Θ.bwd c).Z i ω).snd = lpCoord ν c (Θ.zuAt i ω).snd := by
  rw [← integrandCoordEquiv_zuAt, integrandCoordEquiv_apply]
  rfl

/-- **The integrand state of an exact solution of the linear benchmark** is the next-node Riccati
matrix applied to the forward integrands, `(Zᵢ, Uᵢ) = P_{i+1} (σ₀ − β₁ Gᵀ Zᵢ, h₀ − β₁ Gᵀ Uᵢ)`,
almost surely, for `β₁, β₂ ≥ 0`. -/
theorem zuAt_ae_eq_of_benchCoeffs (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (i : Fin N) :
    ∀ᵐ ω ∂μ, Θ.zuAt i ω = toLp 2
      (GZ (riccatiMat G β₁ β₂ D.τ N i.succ)
          (σ₀ - β₁ • ContinuousLinearMap.adjoint (GZ G) (Θ.zuAt i ω).fst),
        GU (riccatiMat G β₁ β₂ D.τ N i.succ) ν
          (h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) (Θ.zuAt i ω).snd)) := by
  filter_upwards [ae_all_iff.mpr (Z_ae_eq_of_benchCoeffs hβ₁ hβ₂ hs hf i)] with ω hω
  apply (integrandCoordEquiv ν (Fin m) (Fin d)).injective
  refine PiLp.ext fun c => ?_
  rw [integrandCoordEquiv_zuAt, integrandCoordEquiv_G, hω c]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hf.s i a]
  rfl

/-- **The Brownian feedback system of the linear benchmark**: for `β₁, β₂ ≥ 0`, an exact solution
has `(I + β₁ P_{i+1} Gᵀ) Zᵢ = P_{i+1} σ₀` almost surely, `Zᵢ` the `m × d` matrix of Brownian
integrands and `σ₀` read as an `n × d` matrix. -/
theorem feedbackZ_of_benchCoeffs (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (i : Fin N) :
    ∀ᵐ ω ∂μ, (1 + β₁ • (riccatiMat G β₁ β₂ D.τ N i.succ * Gᵀ))
        * Matrix.of (fun c j => ((Θ.bwd c).Z i ω).fst j)
      = riccatiMat G β₁ β₂ D.τ N i.succ * Matrix.of (fun a j => σ₀ (a, j)) := by
  filter_upwards [zuAt_ae_eq_of_benchCoeffs hβ₁ hβ₂ hs hf i] with ω hω
  apply one_add_smul_mul_eq_of_eq
  ext c j
  have hz := congrArg (fun w => w.fst (c, j)) hω
  simp only [toLp_fst] at hz
  rw [← toLp_ofLp 2 (σ₀ - β₁ • ContinuousLinearMap.adjoint (GZ G) (Θ.zuAt i ω).fst),
    GZ_toLp_apply] at hz
  rw [Matrix.of_apply, fst_Z_apply, hz]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Matrix.transpose_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [adjoint_GZ_apply]
  simp only [fst_Z_apply]

/-- **The jump feedback system of the linear benchmark**: for `β₁, β₂ ≥ 0`, an exact solution
has `(I + β₁ P_{i+1} Gᵀ) Uᵢ(e) = P_{i+1} h₀(e)` for `ν`-almost every mark `e`, almost surely. -/
theorem feedbackU_of_benchCoeffs (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (i : Fin N) :
    ∀ᵐ ω ∂μ, ∀ᵐ e ∂ν, (1 + β₁ • (riccatiMat G β₁ β₂ D.τ N i.succ * Gᵀ))
        *ᵥ (fun c => ((Θ.bwd c).Z i ω).snd e)
      = riccatiMat G β₁ β₂ D.τ N i.succ *ᵥ (h₀ e).ofLp := by
  filter_upwards [zuAt_ae_eq_of_benchCoeffs hβ₁ hβ₂ hs hf i] with ω hω
  set u := (Θ.zuAt i ω).snd with hu_def
  set P' := riccatiMat G β₁ β₂ D.τ N i.succ
  have hu : u = GU P' ν (h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) u) := by
    have h := congrArg WithLp.snd hω
    simpa only [toLp_snd] using h
  filter_upwards [coeFn_GU P' ν (h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) u),
    Lp.coeFn_sub h₀ (β₁ • ContinuousLinearMap.adjoint (GU G ν) u),
    Lp.coeFn_smul β₁ (ContinuousLinearMap.adjoint (GU G ν) u), coeFn_adjoint_GU G ν u,
    ae_all_iff.mpr fun c => coeFn_lpCoord c u] with e e1 e2 e3 e4 e5
  have hU : (fun c => ((Θ.bwd c).Z i ω).snd e) = (u e).ofLp := by
    funext c
    rw [snd_Z_eq, e5 c]
  rw [hU]
  apply one_add_smul_mulVec_eq_of_eq
  have h0 : u e = GU P' ν (h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) u) e :=
    congrFun (congrArg (⇑) hu) e
  calc (u e).ofLp
      = (GU P' ν (h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) u) e).ofLp := by rw [← h0]
    _ = _ := by
      rw [e1, ofLp_GX, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, WithLp.ofLp_sub,
        WithLp.ofLp_smul, ofLp_GX]

/-- **The explicit feedback of the linear benchmark**: for `β₁, β₂ ≥ 0`, an exact solution has
`Zᵢ = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} σ₀` and `Uᵢ(e) = (I + β₁ P_{i+1} Gᵀ)⁻¹ P_{i+1} h₀(e)` for
`ν`-almost every mark, almost surely. -/
theorem feedback_explicit_of_benchCoeffs (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T) (i : Fin N) :
    ∀ᵐ ω ∂μ, Matrix.of (fun c j => ((Θ.bwd c).Z i ω).fst j)
          = (1 + β₁ • (riccatiMat G β₁ β₂ D.τ N i.succ * Gᵀ))⁻¹
            * riccatiMat G β₁ β₂ D.τ N i.succ * Matrix.of (fun a j => σ₀ (a, j))
        ∧ ∀ᵐ e ∂ν, (fun c => ((Θ.bwd c).Z i ω).snd e)
          = ((1 + β₁ • (riccatiMat G β₁ β₂ D.τ N i.succ * Gᵀ))⁻¹
            * riccatiMat G β₁ β₂ D.τ N i.succ) *ᵥ (h₀ e).ofLp := by
  set M := 1 + β₁ • (riccatiMat G β₁ β₂ D.τ N i.succ * Gᵀ)
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (HLinearBase.isUnit_one_add_smul_riccatiMat D hβ₁ hβ₂ hβ₁ i.succ)
  filter_upwards [feedbackZ_of_benchCoeffs hβ₁ hβ₂ hs hf i,
    feedbackU_of_benchCoeffs hβ₁ hβ₂ hs hf i] with ω hZ hU
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, ← hZ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hd, Matrix.one_mul]
  · filter_upwards [hU] with e he
    rw [← Matrix.mulVec_mulVec, ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hd,
      Matrix.one_mulVec]

end HVecTuple

end Benchmark

end APosteriori.CoupledFBSDEJ
