/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecLinearBase
import APosteriori.CoordGBounds

/-!
# The Riccati recursion of the linear base case and its bound

Let `G ∈ ℝ^{m×n}` with `G Gᵀ = U diag(λ) Uᵀ`, `U` orthogonal and `λ ≥ 0`, and let `β₁, β₂ ≥ 0`.
The linear base case (step (ii) of Appendix A.3) is solved through the backward matrix Riccati
recursion

`P_N = G`,   `Pᵢ = (I + β₁ τ P_{i+1} Gᵀ)⁻¹ (P_{i+1} + β₂ τ G)`.

It diagonalises along the eigenvectors of `G Gᵀ`: `Pᵢ = U diag(P⁽ᵏ⁾ᵢ) Uᵀ G`, with the scalar
recursions `P⁽ᵏ⁾_N = 1`, `P⁽ᵏ⁾ᵢ = (1 + τ β₁ λₖ P⁽ᵏ⁾_{i+1})⁻¹ (P⁽ᵏ⁾_{i+1} + τ β₂)` of the decoupled
scalar problems, whose iterates are nonnegative, so the inverted block `I + β₁ τ P_{i+1} Gᵀ` is
invertible for every mesh. Since the denominators are at least one,
`P⁽ᵏ⁾ᵢ ≤ 1 + β₂ τ (N − i) ≤ 1 + β₂ T` on a grid of horizon `N τ ≤ T`, and with `σₖ = λₖ^{1/2} ≤ ‖G‖`
the numbers `d⁽ᵏ⁾ᵢ = σₖ P⁽ᵏ⁾ᵢ` are at most `(1 + β₂ T) ‖G‖`. The operator norm of `Pᵢ` is at
most `maxₖ dᵢ⁽ᵏ⁾`: for `x ∈ ℝⁿ`, `(Uᵀ G x)ₖ = ⟨Gᵀ uₖ, x⟩` with `|Gᵀ uₖ|² = λₖ`, the vectors
`λₖ^{-1/2} Gᵀ uₖ`, `λₖ > 0`, are orthonormal, and Bessel's inequality bounds
`|Pᵢ x|² = ∑ₖ (P⁽ᵏ⁾ᵢ)² (Uᵀ G x)ₖ²` by `(maxₖ dᵢ⁽ᵏ⁾)² |x|²`. Hence `supᵢ ‖Pᵢ‖ ≤ (1 + β₂ T) ‖G‖`
for every mesh.

## Main definitions

* `riccatiMat` — the matrix Riccati recursion.

## Main statements

* `HLinearBase.P_le` — the scalar iterates are at most `1 + β₂ τ (N − i)`.
* `EigenData.lam_le_sq` — the eigenvalues of `G Gᵀ` are at most `‖G‖²`.
* `HLinearBase.sqrt_lam_mul_P_le` — `d⁽ᵏ⁾ᵢ ≤ (1 + β₂ T) ‖G‖`.
* `riccatiMat_eq` — the diagonalisation `Pᵢ = U diag(P⁽ᵏ⁾ᵢ) Uᵀ G`.
* `isUnit_one_add_riccatiMat` — the inverted block is invertible.
* `norm_GX_riccatiMat_le` — `‖Pᵢ‖ ≤ (1 + β₂ T) ‖G‖`.
-/

open MeasureTheory Matrix MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The scalar iterates -/

namespace HLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {N : ℕ} (D : HGridDrivers μ N H)

/-- **The scalar iterates grow at most linearly**: for `c, β₂ ≥ 0`,
`Pᵢ ≤ 1 + β₂ τ (N − i)` at every node, since every denominator is at least one. -/
theorem P_le {c β₂ : ℝ} (hc : 0 ≤ c) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    P D c β₂ i ≤ 1 + β₂ * (D.τ * ((N : ℝ) - (i : ℕ))) := by
  induction i using Fin.reverseInduction with
  | last => simp [P_last]
  | cast i ih =>
    rw [P_castSucc]
    have hP := P_nonneg D hc hβ₂ i.succ
    have hτ := D.τ_nonneg
    have hden : 0 < 1 + D.τ * c * P D c β₂ i.succ := by positivity
    rw [inv_mul_le_iff₀ hden]
    rw [Fin.val_succ] at ih
    rw [Fin.val_castSucc]
    push_cast at ih ⊢
    have h1 : P D c β₂ i.succ + D.τ * β₂ ≤ 1 + β₂ * (D.τ * ((N : ℝ) - (i : ℕ))) := by
      nlinarith
    have h2 : 0 ≤ (1 + β₂ * (D.τ * ((N : ℝ) - (i : ℕ)))) * (D.τ * c * P D c β₂ i.succ) := by
      have : 0 ≤ P D c β₂ i.succ + D.τ * β₂ := by positivity
      have := mul_nonneg hτ (mul_nonneg hc hP)
      nlinarith
    nlinarith

end HLinearBase

/-! ### The eigenvalues of `G Gᵀ` -/

namespace EigenData
open MVFBSDEJ APosteriori

variable {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G)

/-- The Gram identity of the vectors `Gᵀ uₖ`: `⟨Gᵀ uₖ, Gᵀ uⱼ⟩ = λⱼ δₖⱼ`. -/
theorem sum_Gt_U_mul (k j : Fin m) :
    ∑ a, (∑ c, G c a * E.U c k) * (∑ c, G c a * E.U c j)
      = if k = j then E.lam j else 0 := by
  calc ∑ a, (∑ c, G c a * E.U c k) * (∑ c, G c a * E.U c j)
      = ∑ a, ∑ c, ∑ c', (G c a * E.U c k) * (G c' a * E.U c' j) := by
        simp_rw [Finset.sum_mul_sum]
    _ = ∑ c, ∑ c', ∑ a, (G c a * E.U c k) * (G c' a * E.U c' j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, E.U c k * ∑ c', (∑ a, G c a * G c' a) * E.U c' j := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ c, E.U c k * (E.U c j * E.lam j) :=
        Finset.sum_congr rfl fun c _ => by rw [E.sum_GGt_mul_U]
    _ = (∑ c, E.U c k * E.U c j) * E.lam j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = if k = j then E.lam j else 0 := by
        rw [E.sum_col]
        split_ifs <;> simp

/-- `|Gᵀ uₖ|² = λₖ`. -/
theorem sum_sq_Gt_U (k : Fin m) : ∑ a, (∑ c, G c a * E.U c k) ^ 2 = E.lam k := by
  simpa [sq] using E.sum_Gt_U_mul k k

/-- **The eigenvalues of `G Gᵀ` are at most `‖G‖²`**, with `‖G‖` the operator norm of `GX G`. -/
theorem lam_le_sq (k : Fin m) : E.lam k ≤ ‖GX G‖ ^ 2 := by
  have h := sum_sq_vecMul_le_opNorm G fun c => E.U c k
  have h1 : ∑ c, E.U c k ^ 2 = 1 := by
    have := E.sum_col k k
    simpa [sq] using this
  rw [h1, mul_one, E.sum_sq_Gt_U] at h
  exact h

/-- The singular values `λₖ^{1/2}` of `G` are at most `‖G‖`. -/
theorem sqrt_lam_le (k : Fin m) : Real.sqrt (E.lam k) ≤ ‖GX G‖ := by
  rw [Real.sqrt_le_left (norm_nonneg _)]
  exact E.lam_le_sq k

/-- For `λₖ = 0` the coordinate `(Uᵀ G x)ₖ` vanishes. -/
theorem sum_U_G_eq_zero_of_lam_eq_zero {k : Fin m} (hk : E.lam k = 0) (x : Fin n → ℝ) :
    ∑ c, E.U c k * ∑ a, G c a * x a = 0 := by
  have hv : ∀ a, ∑ c, G c a * E.U c k = 0 := by
    have h := E.sum_sq_Gt_U k
    rw [hk] at h
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp h a
      (Finset.mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  calc ∑ c, E.U c k * ∑ a, G c a * x a = ∑ a, (∑ c, G c a * E.U c k) * x a := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    _ = 0 := by simp [hv]

end EigenData

/-! ### The bound along every eigen-direction -/

namespace HLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {N n m : ℕ} (D : HGridDrivers μ N H) {G : Matrix (Fin m) (Fin n) ℝ}

/-- **The Riccati bound along every eigen-direction**: for `β₁, β₂ ≥ 0`, on a grid of horizon
`N τ ≤ T`, the scaled iterates `d⁽ᵏ⁾ᵢ = λₖ^{1/2} P⁽ᵏ⁾ᵢ` of the scalar recursions with `β₁ λₖ`
satisfy `0 ≤ d⁽ᵏ⁾ᵢ ≤ (1 + β₂ T) ‖G‖` at every node and along every eigen-direction. -/
theorem sqrt_lam_mul_P_le (E : EigenData G) {β₁ β₂ T : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hNT : (N : ℝ) * D.τ ≤ T) (k : Fin m) (i : Fin (N + 1)) :
    0 ≤ Real.sqrt (E.lam k) * P D (β₁ * E.lam k) β₂ i
      ∧ Real.sqrt (E.lam k) * P D (β₁ * E.lam k) β₂ i ≤ (1 + β₂ * T) * ‖GX G‖ := by
  have hc : 0 ≤ β₁ * E.lam k := mul_nonneg hβ₁ (E.lam_nonneg k)
  have hσ := E.sqrt_lam_le k
  have hτ := D.τ_nonneg
  have hP := P_nonneg D hc hβ₂ i
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hP, ?_⟩
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : P D (β₁ * E.lam k) β₂ i ≤ 1 + β₂ * T := by
    have : D.τ * ((N : ℝ) - (i : ℕ)) ≤ T := by nlinarith
    have := P_le D hc hβ₂ i
    nlinarith
  calc Real.sqrt (E.lam k) * P D (β₁ * E.lam k) β₂ i
      ≤ ‖GX G‖ * (1 + β₂ * T) := mul_le_mul hσ h1 hP (norm_nonneg _)
    _ = (1 + β₂ * T) * ‖GX G‖ := by ring

end HLinearBase

/-! ### The matrix Riccati recursion -/

section RiccatiMatrix

variable {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}

namespace EigenData
open MVFBSDEJ APosteriori

variable (E : EigenData G)

/-- `|U z|² = |z|²` in coordinates. -/
theorem sum_sq_U_mul (z : Fin m → ℝ) : ∑ c, (∑ k, E.U c k * z k) ^ 2 = ∑ k, z k ^ 2 := by
  calc ∑ c, (∑ k, E.U c k * z k) ^ 2
      = ∑ c, ∑ k, ∑ k', (E.U c k * z k) * (E.U c k' * z k') := by
        simp_rw [sq, Finset.sum_mul_sum]
    _ = ∑ k, ∑ k', (∑ c, E.U c k * E.U c k') * (z k * z k') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ k, z k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [E.sum_col, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, sq]

/-- **The weighted Bessel inequality along the eigenvectors of `G Gᵀ`**: if `λₖ pₖ² ≤ K²` for
every `k`, then `∑ₖ (pₖ (Uᵀ G x)ₖ)² ≤ K² |x|²` for every `x ∈ ℝⁿ`. -/
theorem sum_sq_mul_le (p : Fin m → ℝ) {K : ℝ} (hp : ∀ k, E.lam k * p k ^ 2 ≤ K ^ 2)
    (x : Fin n → ℝ) :
    ∑ k, (p k * ∑ c, E.U c k * ∑ a, G c a * x a) ^ 2 ≤ K ^ 2 * ∑ a, x a ^ 2 := by
  set w : Fin m → ℝ := fun k => ∑ c, E.U c k * ∑ a, G c a * x a with hw
  have hwv : ∀ k, w k = ∑ a, (∑ c, G c a * E.U c k) * x a := fun k => by
    simp only [hw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  -- the orthonormal family `λₖ^{-1/2} Gᵀ uₖ`, `λₖ > 0`
  let S := {k : Fin m // 0 < E.lam k}
  let e : S → EuclideanSpace ℝ (Fin n) := fun k =>
    (Real.sqrt (E.lam k))⁻¹ • WithLp.toLp 2 fun a => ∑ c, G c a * E.U c k
  have hinner : ∀ (k : S) (y : Fin n → ℝ), inner ℝ (e k) (WithLp.toLp 2 y)
      = (Real.sqrt (E.lam k))⁻¹ * ∑ a, (∑ c, G c a * E.U c k) * y a := fun k y => by
    simp only [e]
    rw [real_inner_smul_left, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have hon : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro k j
    have h := E.sum_Gt_U_mul k.1 j.1
    have e1 : inner ℝ (e k) (e j) = (Real.sqrt (E.lam k))⁻¹ * (Real.sqrt (E.lam j))⁻¹
        * ∑ a, (∑ c, G c a * E.U c k.1) * (∑ c, G c a * E.U c j.1) := by
      change inner ℝ (e k) ((Real.sqrt (E.lam j))⁻¹ • WithLp.toLp 2 _) = _
      rw [real_inner_smul_right, hinner]
      ring
    rw [e1, h]
    by_cases hkj : k = j
    · subst hkj
      rw [if_pos rfl, if_pos rfl, ← mul_inv, Real.mul_self_sqrt (E.lam_nonneg k.1),
        inv_mul_cancel₀ k.2.ne']
    · have hkj' : k.1 ≠ j.1 := fun h => hkj (Subtype.ext h)
      rw [if_neg hkj', if_neg hkj, mul_zero]
  have hbessel := hon.sum_inner_products_le (s := Finset.univ) (WithLp.toLp 2 x)
  have hxn : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ a, x a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hxn] at hbessel
  have hterm : ∀ k : S, ‖inner ℝ (e k) (WithLp.toLp 2 x)‖ ^ 2 = w k ^ 2 / E.lam k := fun k => by
    rw [hinner, ← hwv, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt (E.lam_nonneg k.1)]
    ring
  simp only [hterm] at hbessel
  -- split the sum along `λₖ > 0`
  have hsplit : ∑ k, (p k * w k) ^ 2 = ∑ k : S, (p k.1 * w k.1) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 < E.lam k)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < E.lam k), (p k * w k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : E.lam k = 0 :=
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hk).2) (E.lam_nonneg k)
      rw [show w k = 0 from E.sum_U_G_eq_zero_of_lam_eq_zero hk' x]
      ring
    rw [h0, add_zero]
    exact Finset.sum_subtype _ (fun k => by simp) _
  rw [hsplit]
  calc ∑ k : S, (p k.1 * w k.1) ^ 2 = ∑ k : S, (E.lam k.1 * p k.1 ^ 2) * (w k.1 ^ 2 / E.lam k.1) :=
        Finset.sum_congr rfl fun k _ => by
          have := k.2
          field_simp
    _ ≤ ∑ k : S, K ^ 2 * (w k.1 ^ 2 / E.lam k.1) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hp k.1) (div_nonneg (sq_nonneg _) k.2.le)
    _ = K ^ 2 * ∑ k : S, w k.1 ^ 2 / E.lam k.1 := by rw [Finset.mul_sum]
    _ ≤ K ^ 2 * ∑ a, x a ^ 2 := mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)

end EigenData

variable (G)

/-- **The matrix Riccati recursion** of the linear base case: `P_N = G`,
`Pᵢ = (I + β₁ τ P_{i+1} Gᵀ)⁻¹ (P_{i+1} + β₂ τ G)`. -/
noncomputable def riccatiMat (β₁ β₂ τ : ℝ) (N : ℕ) : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ :=
  Fin.reverseInduction G fun _ Pn => (1 + (β₁ * τ) • (Pn * Gᵀ))⁻¹ * (Pn + (β₂ * τ) • G)

variable {G}

theorem riccatiMat_last (β₁ β₂ τ : ℝ) (N : ℕ) : riccatiMat G β₁ β₂ τ N (Fin.last N) = G :=
  Fin.reverseInduction_last

theorem riccatiMat_castSucc (β₁ β₂ τ : ℝ) {N : ℕ} (i : Fin N) :
    riccatiMat G β₁ β₂ τ N i.castSucc
      = (1 + (β₁ * τ) • (riccatiMat G β₁ β₂ τ N i.succ * Gᵀ))⁻¹
        * (riccatiMat G β₁ β₂ τ N i.succ + (β₂ * τ) • G) :=
  Fin.reverseInduction_castSucc i

namespace EigenData
open MVFBSDEJ APosteriori

variable (E : EigenData G)

/-- `(U diag(d) Uᵀ G) Gᵀ = U diag(d λ) Uᵀ`. -/
theorem conj_mul_transpose (d : Fin m → ℝ) :
    E.U * diagonal d * E.Uᵀ * G * Gᵀ = E.U * diagonal (fun k => d k * E.lam k) * E.Uᵀ := by
  rw [Matrix.mul_assoc _ G, E.decomp]
  calc E.U * diagonal d * E.Uᵀ * (E.U * diagonal E.lam * E.Uᵀ)
      = E.U * diagonal d * (E.Uᵀ * E.U) * diagonal E.lam * E.Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = E.U * diagonal (fun k => d k * E.lam k) * E.Uᵀ := by
        rw [E.transpose_mul_self, Matrix.mul_one, Matrix.mul_assoc (E.U), diagonal_mul_diagonal]

/-- `I + c U diag(e) Uᵀ = U diag(1 + c e) Uᵀ`. -/
theorem one_add_smul_conj (c : ℝ) (e : Fin m → ℝ) :
    1 + c • (E.U * diagonal e * E.Uᵀ) = E.U * diagonal (fun k => 1 + c * e k) * E.Uᵀ := by
  have h : diagonal (fun k => 1 + c * e k) = 1 + c • diagonal e := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, E.mul_transpose_self, Matrix.mul_smul,
    Matrix.smul_mul]

/-- `U diag(a⁻¹) Uᵀ` is a left inverse of `U diag(a) Uᵀ` when every `aₖ ≠ 0`. -/
theorem conj_inv_mul (a : Fin m → ℝ) (ha : ∀ k, a k ≠ 0) :
    E.U * diagonal (fun k => (a k)⁻¹) * E.Uᵀ * (E.U * diagonal a * E.Uᵀ) = 1 := by
  calc E.U * diagonal (fun k => (a k)⁻¹) * E.Uᵀ * (E.U * diagonal a * E.Uᵀ)
      = E.U * diagonal (fun k => (a k)⁻¹) * (E.Uᵀ * E.U) * diagonal a * E.Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = E.U * (diagonal (fun k => (a k)⁻¹) * diagonal a) * E.Uᵀ := by
        rw [E.transpose_mul_self, Matrix.mul_one, Matrix.mul_assoc E.U]
    _ = 1 := by
        rw [diagonal_mul_diagonal]
        have : (fun k => (a k)⁻¹ * a k) = fun _ => (1 : ℝ) := funext fun k => inv_mul_cancel₀ (ha k)
        rw [this, diagonal_one, Matrix.mul_one, E.mul_transpose_self]

/-- `U diag(d) Uᵀ G + c G = U diag(d + c) Uᵀ G`. -/
theorem conj_add_smul (d : Fin m → ℝ) (c : ℝ) :
    E.U * diagonal d * E.Uᵀ * G + c • G = E.U * diagonal (fun k => d k + c) * E.Uᵀ * G := by
  have h : diagonal (fun k => d k + c) = diagonal d + c • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.smul_mul, E.mul_transpose_self, Matrix.one_mul]

end EigenData

namespace HLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {N : ℕ} (D : HGridDrivers μ N H) {β₁ β₂ : ℝ}

/-- The diagonal factors `1 + β₁ τ P⁽ᵏ⁾_{i+1} λₖ` of the inverted block are at least `1`. -/
theorem one_le_block (E : EigenData G) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) (k : Fin m) :
    1 ≤ 1 + β₁ * D.τ * (P D (β₁ * E.lam k) β₂ i * E.lam k) := by
  have h := mul_nonneg (mul_nonneg hβ₁ D.τ_nonneg)
    (mul_nonneg (P_nonneg D (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ i) (E.lam_nonneg k))
  linarith

/-- **The diagonalisation of the matrix Riccati recursion**: for `β₁, β₂ ≥ 0`,
`Pᵢ = U diag(P⁽ᵏ⁾ᵢ) Uᵀ G`, with `P⁽ᵏ⁾` the scalar recursion with `β₁ λₖ`. -/
theorem riccatiMat_eq (E : EigenData G) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    riccatiMat G β₁ β₂ D.τ N i
      = E.U * diagonal (fun k => P D (β₁ * E.lam k) β₂ i) * E.Uᵀ * G := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [riccatiMat_last]
    simp only [P_last, diagonal_one, Matrix.mul_one, E.mul_transpose_self, Matrix.one_mul]
  | cast i ih =>
    set d : Fin m → ℝ := fun k => P D (β₁ * E.lam k) β₂ i.succ
    set a : Fin m → ℝ := fun k => 1 + β₁ * D.τ * (d k * E.lam k)
    have ha : ∀ k, a k ≠ 0 := fun k => (lt_of_lt_of_le one_pos (one_le_block D E hβ₁ hβ₂ _ k)).ne'
    rw [riccatiMat_castSucc, ih, E.conj_mul_transpose, E.one_add_smul_conj, E.conj_add_smul]
    have hinv : (E.U * diagonal a * E.Uᵀ)⁻¹ = E.U * diagonal (fun k => (a k)⁻¹) * E.Uᵀ :=
      Matrix.inv_eq_left_inv (E.conj_inv_mul a ha)
    rw [hinv]
    calc E.U * diagonal (fun k => (a k)⁻¹) * E.Uᵀ
          * (E.U * diagonal (fun k => d k + β₂ * D.τ) * E.Uᵀ * G)
        = E.U * diagonal (fun k => (a k)⁻¹) * (E.Uᵀ * E.U)
          * diagonal (fun k => d k + β₂ * D.τ) * E.Uᵀ * G := by simp only [Matrix.mul_assoc]
      _ = E.U * diagonal (fun k => (a k)⁻¹ * (d k + β₂ * D.τ)) * E.Uᵀ * G := by
          rw [E.transpose_mul_self, Matrix.mul_one, Matrix.mul_assoc E.U, diagonal_mul_diagonal]
      _ = E.U * diagonal (fun k => P D (β₁ * E.lam k) β₂ i.castSucc) * E.Uᵀ * G := by
          have hfun : (fun k => (a k)⁻¹ * (d k + β₂ * D.τ))
              = fun k => P D (β₁ * E.lam k) β₂ i.castSucc := funext fun k => by
            rw [P_castSucc]
            simp only [a, d]
            rw [show 1 + β₁ * D.τ * (P D (β₁ * E.lam k) β₂ i.succ * E.lam k)
                = 1 + D.τ * (β₁ * E.lam k) * P D (β₁ * E.lam k) β₂ i.succ by ring,
              show P D (β₁ * E.lam k) β₂ i.succ + β₂ * D.τ
                = P D (β₁ * E.lam k) β₂ i.succ + D.τ * β₂ by ring]
          rw [hfun]

/-- **The inverted block of the Riccati recursion is invertible**, for every mesh:
`I + β₁ τ P_{i+1} Gᵀ` is a unit for `β₁, β₂ ≥ 0`. -/
theorem isUnit_one_add_riccatiMat (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) :
    IsUnit (1 + (β₁ * D.τ) • (riccatiMat G β₁ β₂ D.τ N i * Gᵀ)) := by
  obtain ⟨E⟩ := exists_eigenData G
  set d : Fin m → ℝ := fun k => P D (β₁ * E.lam k) β₂ i
  set a : Fin m → ℝ := fun k => 1 + β₁ * D.τ * (d k * E.lam k)
  have ha : ∀ k, a k ≠ 0 := fun k => (lt_of_lt_of_le one_pos (one_le_block D E hβ₁ hβ₂ _ k)).ne'
  rw [riccatiMat_eq D E hβ₁ hβ₂, E.conj_mul_transpose, E.one_add_smul_conj]
  haveI := invertibleOfLeftInverse _ _ (E.conj_inv_mul a ha)
  exact isUnit_of_invertible _

variable {T : ℝ}

/-- **The Riccati bound**: for `β₁, β₂ ≥ 0`, on a grid of horizon `N τ ≤ T`, the matrix Riccati
iterates satisfy `‖Pᵢ‖ ≤ (1 + β₂ T) ‖G‖` at every node, in the operator norm, for every mesh. -/
theorem norm_GX_riccatiMat_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hNT : (N : ℝ) * D.τ ≤ T)
    (i : Fin (N + 1)) : ‖GX (riccatiMat G β₁ β₂ D.τ N i)‖ ≤ (1 + β₂ * T) * ‖GX G‖ := by
  obtain ⟨E⟩ := exists_eigenData G
  have hT : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg _) D.τ_nonneg).trans hNT
  have hK0 : 0 ≤ (1 + β₂ * T) * ‖GX G‖ := by
    have := norm_nonneg (GX G)
    positivity
  have hp : ∀ k, E.lam k * P D (β₁ * E.lam k) β₂ i ^ 2 ≤ ((1 + β₂ * T) * ‖GX G‖) ^ 2 :=
    fun k => by
      obtain ⟨h0, h1⟩ := sqrt_lam_mul_P_le D E hβ₁ hβ₂ hNT k i
      have h2 := pow_le_pow_left₀ h0 h1 2
      rwa [mul_pow, Real.sq_sqrt (E.lam_nonneg k)] at h2
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun x => ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _)) two_ne_zero,
    norm_GX_sq, riccatiMat_eq D E hβ₁ hβ₂, mul_pow, EuclideanSpace.norm_sq_eq]
  have hM : ∀ c, ∑ a, (E.U * diagonal (fun k => P D (β₁ * E.lam k) β₂ i) * E.Uᵀ * G) c a * x a
      = ∑ k, E.U c k * (P D (β₁ * E.lam k) β₂ i * ∑ c', E.U c' k * ∑ a, G c' a * x a) := by
    intro c
    change ((E.U * diagonal (fun k => P D (β₁ * E.lam k) β₂ i) * E.Uᵀ * G) *ᵥ (x : Fin n → ℝ)) c
      = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [mulVec, dotProduct, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, transpose_apply]
  simp only [hM, E.sum_sq_U_mul]
  have := E.sum_sq_mul_le (fun k => P D (β₁ * E.lam k) β₂ i) hp (x : Fin n → ℝ)
  simpa only [Real.norm_eq_abs, sq_abs] using this

end HLinearBase

end RiccatiMatrix

end APosteriori.CoupledFBSDEJ
