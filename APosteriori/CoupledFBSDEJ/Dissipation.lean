/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Dissipation matrices of the benchmarks (Remarks D.1 and D.2)

Assumption 2.5 is checked on the paper's benchmarks by a dissipation matrix rather than term
by term: the mean-field backward term `−c̄|G 𝔼 δX|²` and terminal term `+Ḡ|G 𝔼 δX|²` are
sign-definite, so the only indefinite contribution is the forward cross-term
`ā ⟨G⁺ G 𝔼 δX, Gᵀ 𝔼 δY⟩`, and admissibility reduces to positive definiteness of a small
symmetric matrix — a `2 × 2` one for the scalar benchmarks (Remark D.1) and, over the channel
means `(δX, δY, δZ, δU)`, a `4 × 4` one for the full-tuple benchmark (Remark D.2).

Both matrices appear here through their quadratic forms, with `g` standing for `√c_G` (so
`c_G = g²`) to keep every coefficient rational.

## Main statements

* `quad2_pos_iff` — the `2 × 2` matrix is positive definite exactly when the determinant
  condition `ā² c_G / 4 < (β₂ + c̄) β₁` holds.
* `quad4_eq_schur`, `quad4_pos_of_schur` — the Schur complement on the `(Z, U)` block reduces
  positivity of the `4 × 4` form to the `2 × 2` condition with `β₁` replaced by `schur2`.
* `quad4_table6_floor` — at the parameters of §6.1.2 the form dominates `21/25` times the squared
  norm.
* `dotProduct_mulVec_mat4`, `mat4_posDef_iff` — `quad4` is the quadratic form of the matrix
  `mat4`, which is positive definite exactly when the Schur condition holds.
* `isLeast_spectrum_table6` — at the parameters of §6.1.2 the smallest eigenvalue is
  `table6Min = (38 − √17)/40 ≈ 0.8469`; `table6Min_bounds` places it in `(0.845, 0.85)`, above the
  floor `21/25`.
-/

namespace APosteriori.CoupledFBSDEJ.Dissipation
open APosteriori

/-! ## The `2 × 2` dissipation matrix -/

/-- The quadratic form of the `2 × 2` dissipation matrix
`[[β₂ + c̄, −ā g / 2], [−ā g / 2, β₁]]` at the channel means `(x, y) = (δX, δY)`, where
`g = √c_G`. -/
def quad2 (β₁ β₂ cbar abar g x y : ℝ) : ℝ :=
  (β₂ + cbar) * x ^ 2 - abar * g * x * y + β₁ * y ^ 2

/-- Completing the square in the first channel: `(β₂ + c̄)` times the form is a square plus the
determinant times `y²`. -/
theorem mul_quad2_eq (β₁ β₂ cbar abar g x y : ℝ) :
    (β₂ + cbar) * quad2 β₁ β₂ cbar abar g x y
      = ((β₂ + cbar) * x - abar * g * y / 2) ^ 2
        + ((β₂ + cbar) * β₁ - abar ^ 2 * g ^ 2 / 4) * y ^ 2 := by
  unfold quad2; ring

/-- **Remark D.1.** With a positive first diagonal entry, the `2 × 2` dissipation matrix is
positive definite exactly when the determinant condition `ā² c_G / 4 < (β₂ + c̄) β₁` holds. The
second diagonal entry needs no separate hypothesis: the determinant condition forces `0 < β₁`. -/
theorem quad2_pos_iff {β₁ β₂ cbar abar g : ℝ} (hd : 0 < β₂ + cbar) :
    (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < quad2 β₁ β₂ cbar abar g x y)
      ↔ abar ^ 2 * g ^ 2 / 4 < (β₂ + cbar) * β₁ := by
  constructor
  · intro h
    have hy : (2 : ℝ) * (β₂ + cbar) ≠ 0 := by positivity
    have hv := h (abar * g) (2 * (β₂ + cbar)) (Or.inr hy)
    unfold quad2 at hv
    nlinarith [hv, hd, sq_nonneg (abar * g)]
  · intro hdet x y hxy
    have key := mul_quad2_eq β₁ β₂ cbar abar g x y
    rcases eq_or_ne y 0 with hy | hy
    · have hx : x ≠ 0 := hxy.resolve_right (not_not.2 hy)
      have : quad2 β₁ β₂ cbar abar g x y = (β₂ + cbar) * x ^ 2 := by
        unfold quad2; rw [hy]; ring
      rw [this]
      have : 0 < x ^ 2 := by positivity
      positivity
    · have hpos : 0 < ((β₂ + cbar) * β₁ - abar ^ 2 * g ^ 2 / 4) * y ^ 2 := by
        have h1 : 0 < (β₂ + cbar) * β₁ - abar ^ 2 * g ^ 2 / 4 := by linarith
        have h2 : 0 < y ^ 2 := by positivity
        positivity
      nlinarith [sq_nonneg ((β₂ + cbar) * x - abar * g * y / 2), key, hpos]

/-! ## The full-tuple `4 × 4` dissipation matrix -/

/-- The quadratic form of the `4 × 4` full-tuple dissipation matrix at the channel means
`(x, y, z, u) = (δX, δY, δZ, δU)`: `λ_Y` lowers the `Y`-diagonal, `λ_Z` and `λ_U` couple into the
`Y`-row, and the `ν(E)` weights on the control slot come from the `L²(ν)` pairing. -/
def quad4 (β₁ β₂ νE g lX lY lZ lU x y z u : ℝ) : ℝ :=
  β₂ * x ^ 2 + (β₁ - lY) * y ^ 2 + β₁ * z ^ 2 + β₁ * νE * u ^ 2
    - lX * g * x * y - lZ * y * z - lU * νE * y * u

/-- The Schur complement of the `(Z, U)` block on the `Y`-diagonal. -/
noncomputable def schur2 (β₁ νE lY lZ lU : ℝ) : ℝ :=
  (β₁ - lY) - (lZ ^ 2 + lU ^ 2 * νE) / (4 * β₁)

/-- **Remark D.2, the Schur step.** Eliminating the `(Z, U)` block leaves the `2 × 2` form of
Remark D.1 with `β₁` replaced by the Schur complement and `c̄ = 0`. -/
theorem quad4_eq_schur {β₁ : ℝ} (hβ₁ : β₁ ≠ 0) (β₂ νE g lX lY lZ lU x y z u : ℝ) :
    quad4 β₁ β₂ νE g lX lY lZ lU x y z u
      = β₁ * νE * (u - lU * y / (2 * β₁)) ^ 2 + β₁ * (z - lZ * y / (2 * β₁)) ^ 2
        + quad2 (schur2 β₁ νE lY lZ lU) β₂ 0 lX g x y := by
  unfold quad4 quad2 schur2
  field_simp
  ring

/-- **Remark D.2.** Positivity of the `4 × 4` form follows from the `2 × 2` determinant condition
applied to the Schur complement. -/
theorem quad4_pos_of_schur {β₁ β₂ νE g lX lY lZ lU : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hνE : 0 < νE) (hschur : lX ^ 2 * g ^ 2 / 4 < β₂ * schur2 β₁ νE lY lZ lU)
    (x y z u : ℝ) (hv : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ u ≠ 0) :
    0 < quad4 β₁ β₂ νE g lX lY lZ lU x y z u := by
  have hsplit := quad4_eq_schur hβ₁.ne' β₂ νE g lX lY lZ lU x y z u
  rcases eq_or_ne x 0 with hx | hx
  · rcases eq_or_ne y 0 with hy | hy
    · -- both mean-field channels vanish: the diagonal `(Z, U)` block carries the form
      have hzu : z ≠ 0 ∨ u ≠ 0 := by
        rcases hv with h | h | h | h
        · exact absurd hx h
        · exact absurd hy h
        · exact Or.inl h
        · exact Or.inr h
      have : quad4 β₁ β₂ νE g lX lY lZ lU x y z u = β₁ * z ^ 2 + β₁ * νE * u ^ 2 := by
        unfold quad4; rw [hx, hy]; ring
      rw [this]
      rcases hzu with h | h
      · have h1 : 0 < β₁ * z ^ 2 := mul_pos hβ₁ (by positivity)
        have h2 : 0 ≤ β₁ * νE * u ^ 2 :=
          mul_nonneg (mul_nonneg hβ₁.le hνE.le) (sq_nonneg u)
        linarith
      · have h1 : 0 < β₁ * νE * u ^ 2 := mul_pos (mul_pos hβ₁ hνE) (by positivity)
        have h2 : 0 ≤ β₁ * z ^ 2 := mul_nonneg hβ₁.le (sq_nonneg z)
        linarith
    · have h2 := (quad2_pos_iff (β₁ := schur2 β₁ νE lY lZ lU) (β₂ := β₂) (cbar := 0)
        (abar := lX) (g := g) (by simpa using hβ₂)).2 (by simpa using hschur) x y (Or.inr hy)
      have h3 : 0 ≤ β₁ * νE * (u - lU * y / (2 * β₁)) ^ 2 := by positivity
      have h4 : 0 ≤ β₁ * (z - lZ * y / (2 * β₁)) ^ 2 := by positivity
      rw [hsplit]; linarith
  · have h2 := (quad2_pos_iff (β₁ := schur2 β₁ νE lY lZ lU) (β₂ := β₂) (cbar := 0)
      (abar := lX) (g := g) (by simpa using hβ₂)).2 (by simpa using hschur) x y (Or.inl hx)
    have h3 : 0 ≤ β₁ * νE * (u - lU * y / (2 * β₁)) ^ 2 := by positivity
    have h4 : 0 ≤ β₁ * (z - lZ * y / (2 * β₁)) ^ 2 := by positivity
    rw [hsplit]; linarith

/-- **The floor of Remark D.2 at the parameters of §6.1.2.** At `β₁ = β₂ = ν(E) = c_G = 1` and
`(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)` the `4 × 4` form dominates `21/25` times the
squared norm; the difference is a sum of four weighted squares (an `LDLᵀ` decomposition). -/
theorem quad4_table6_floor (x y z u : ℝ) :
    (21 / 25 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2)
      ≤ quad4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50) x y z u := by
  have h : quad4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50) x y z u
      - (21 / 25) * (x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2)
      = (4 / 25) * (x - (15 / 32) * y) ^ 2
        + (159 / 6400) * (y - (256 / 159) * z - (64 / 53) * u) ^ 2
        + (76 / 795) * (z - (48 / 95) * u) ^ 2
        + (236 / 2375) * u ^ 2 := by
    unfold quad4; ring
  nlinarith [sq_nonneg (x - (15 / 32) * y), sq_nonneg (y - (256 / 159) * z - (64 / 53) * u),
    sq_nonneg (z - (48 / 95) * u), sq_nonneg u]

/-! ## The `4 × 4` matrix and its least eigenvalue -/

open scoped Matrix

/-- A real `μ` is in the spectrum of a square real matrix `M` exactly when `M v = μ v` for some
nonzero `v`. -/
theorem mem_spectrum_iff_exists_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {μ : ℝ} : μ ∈ spectrum ℝ M ↔ ∃ w ≠ 0, M *ᵥ w = μ • w := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- If `λ ⟨w, w⟩ ≤ ⟨w, M w⟩` for every `w`, every real eigenvalue of `M` is at least `λ`. -/
theorem le_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {lam : ℝ} (hle : ∀ w : ι → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w)) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ M) : lam ≤ μ := by
  obtain ⟨w, hw, hMw⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
  have h1 := hle w
  rw [hMw, dotProduct_smul, smul_eq_mul] at h1
  have hpos : 0 < w ⬝ᵥ w := by
    rcases Function.ne_iff.mp hw with ⟨i, hi⟩
    refine lt_of_lt_of_le (mul_self_pos.mpr hi) ?_
    rw [dotProduct]
    exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
      (Finset.mem_univ i)
  exact le_of_mul_le_mul_right h1 hpos

/-- A real `λ` is the least element of the spectrum of a square real matrix `M` when some nonzero
`v` has `M v = λ v` and `λ ⟨w, w⟩ ≤ ⟨w, M w⟩` for every `w`. -/
theorem isLeast_spectrum_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {lam : ℝ} {v : ι → ℝ} (hv : v ≠ 0) (hMv : M *ᵥ v = lam • v)
    (hle : ∀ w : ι → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w)) :
    IsLeast (spectrum ℝ M) lam :=
  ⟨mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨v, hv, hMv⟩, fun _ hμ => le_of_mem_spectrum hle hμ⟩

/-- The full-tuple dissipation matrix of Remark D.2, rows and columns ordered `(X, Y, Z, U)`, with
`g = √c_G`. -/
noncomputable def mat4 (β₁ β₂ νE g lX lY lZ lU : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![β₂, -(lX * g / 2), 0, 0;
    -(lX * g / 2), β₁ - lY, -(lZ / 2), -(lU * νE / 2);
    0, -(lZ / 2), β₁, 0;
    0, -(lU * νE / 2), 0, β₁ * νE]

theorem mat4_isSymm (β₁ β₂ νE g lX lY lZ lU : ℝ) : (mat4 β₁ β₂ νE g lX lY lZ lU).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `quad4` is the quadratic form of `mat4`. -/
theorem dotProduct_mulVec_mat4 (β₁ β₂ νE g lX lY lZ lU : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (mat4 β₁ β₂ νE g lX lY lZ lU *ᵥ v)
      = quad4 β₁ β₂ νE g lX lY lZ lU (v 0) (v 1) (v 2) (v 3) := by
  simp [mat4, quad4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- **Remark D.2, the Schur reduction.** For `β₁, β₂, ν(E) > 0` the `4 × 4` dissipation matrix is
positive definite exactly when `λ_X² g² / 4 < β₂ [(β₁ − λ_Y) − (λ_Z² + λ_U² ν(E)) / (4 β₁)]`. -/
theorem mat4_posDef_iff {β₁ β₂ νE g lX lY lZ lU : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hνE : 0 < νE) :
    (mat4 β₁ β₂ νE g lX lY lZ lU).PosDef ↔ lX ^ 2 * g ^ 2 / 4 < β₂ * schur2 β₁ νE lY lZ lU := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [star_trivial, dotProduct_mulVec_mat4, Matrix.isHermitian_iff_isSymm,
    mat4_isSymm, true_and]
  constructor
  · intro h
    have h2 : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < quad2 (schur2 β₁ νE lY lZ lU) β₂ 0 lX g x y := by
      intro x y hxy
      have hv : (![x, y, lZ * y / (2 * β₁), lU * y / (2 * β₁)] : Fin 4 → ℝ) ≠ 0 := by
        intro hv
        rcases hxy with hx | hy
        · exact hx (by simpa using congrFun hv 0)
        · exact hy (by simpa using congrFun hv 1)
      have := h hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] at this
      rw [quad4_eq_schur hβ₁.ne'] at this
      simpa using this
    simpa using (quad2_pos_iff (by simpa using hβ₂)).1 h2
  · intro hs v hv
    refine quad4_pos_of_schur hβ₁ hβ₂ hνE hs _ _ _ _ ?_
    by_contra hcon
    simp only [not_or, not_not] at hcon
    refine hv (funext fun i => ?_)
    fin_cases i
    exacts [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2]

/-- The smallest eigenvalue `(38 − √17)/40` of the dissipation matrix at the parameters of
§6.1.2. -/
noncomputable def table6Min : ℝ := (38 - Real.sqrt 17) / 40

/-- `1 − λ_min` and `9/10 − λ_min` multiply to `|w|² = 13/1600`, `w = (3/40, 1/25, 3/100)` the
coupling of `Y` to `(X, Z, U)`. -/
theorem table6Min_quadratic : (1 - table6Min) * (9 / 10 - table6Min) = 13 / 1600 := by
  unfold table6Min
  linear_combination (1 / 1600) * Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)

/-- **The matrix of §6.1.2 dominates its least eigenvalue.** The form minus `(38 − √17)/40` times
the squared norm is, after multiplying by `13 (1 − λ_min) / 1600 > 0`, a sum of squares. -/
theorem table6Min_le_quad4 (x y z u : ℝ) :
    table6Min * (x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2)
      ≤ quad4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50) x y z u := by
  have hc : 0 < 1 - table6Min := by unfold table6Min; linarith [Real.sqrt_nonneg 17]
  have key : 13 / 1600 * (1 - table6Min) * (quad4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50)
        x y z u - table6Min * (x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2))
      = (1 - table6Min) ^ 2 * ((3 / 40 * z - 1 / 25 * x) ^ 2 + (3 / 40 * u - 3 / 100 * x) ^ 2
          + (1 / 25 * u - 3 / 100 * z) ^ 2)
        + ((1 - table6Min) * (3 / 40 * x + 1 / 25 * z + 3 / 100 * u) - 13 / 1600 * y) ^ 2 := by
    unfold quad4
    linear_combination (13 / 1600 * y ^ 2) * table6Min_quadratic
  have hk : 0 < 13 / 1600 * (1 - table6Min) := by positivity
  have : 0 ≤ 13 / 1600 * (1 - table6Min) * (quad4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50)
        x y z u - table6Min * (x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2)) := by
    rw [key]; positivity
  linarith [(mul_nonneg_iff_of_pos_left hk).mp this]

/-- An eigenvector of the matrix of §6.1.2 for `(38 − √17)/40`. -/
theorem mat4_table6_mulVec_eigvec :
    mat4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50) *ᵥ ![3 / 40, 1 - table6Min, 1 / 25, 3 / 100]
      = table6Min • ![3 / 40, 1 - table6Min, 1 / 25, 3 / 100] := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, mat4, mul_one, one_div, Fin.zero_eta, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Fin.sum_univ_four, one_mul, Matrix.cons_val_one, neg_mul, Matrix.cons_val, zero_mul, add_zero,
      Nat.succ_eq_add_one, Nat.reduceAdd, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.reduceFinMk,
      zero_add] <;>
    first | ring1 | linear_combination table6Min_quadratic

/-- **Remark D.2 at the parameters of §6.1.2.** At `β₁ = β₂ = ν(E) = c_G = 1` and
`(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)` the smallest eigenvalue of the `4 × 4`
dissipation matrix is `(38 − √17)/40`. -/
theorem isLeast_spectrum_table6 :
    IsLeast (spectrum ℝ (mat4 1 1 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50))) table6Min := by
  refine isLeast_spectrum_of_eigenvector (v := ![3 / 40, 1 - table6Min, 1 / 25, 3 / 100]) ?_
    mat4_table6_mulVec_eigvec fun w => ?_
  · intro h
    have := congrFun h 0
    norm_num at this
  · rw [dotProduct_mulVec_mat4]
    have := table6Min_le_quad4 (w 0) (w 1) (w 2) (w 3)
    simp only [dotProduct, Fin.sum_univ_four]
    nlinarith [this]

/-- The least eigenvalue `(38 − √17)/40 ≈ 0.8469` lies in `(169/200, 17/20)`, above the floor
`21/25` of `quad4_table6_floor`. -/
theorem table6Min_bounds : 21 / 25 < table6Min ∧ 169 / 200 < table6Min ∧ table6Min < 17 / 20 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have hs0 := Real.sqrt_nonneg 17
  unfold table6Min
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- A lower bound `c` on the quadratic form of a Hermitian matrix bounds its least eigenvalue
from below. -/
theorem le_iInf_eigenvalues_of_forall {k : ℕ} [NeZero k] {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (h : ∀ w : Fin k → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w)) :
    c ≤ ⨅ i, hA.eigenvalues i :=
  le_ciInf fun i => le_of_mem_spectrum h (hA.eigenvalues_mem_spectrum_real i)

/-- The `2 × 2` matrix `[[a, −b/2], [−b/2, c]]` is positive definite exactly when its quadratic
form `a x² − b x y + c y²` is positive at every nonzero `(x, y)`. -/
theorem posDef_two_iff (a b c : ℝ) :
    (!![a, -b / 2; -b / 2, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ↔
      ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 - b * x * y + c * y ^ 2 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hq : ∀ v : Fin 2 → ℝ,
      star v ⬝ᵥ (Matrix.mulVec (!![a, -b / 2; -b / 2, c] : Matrix (Fin 2) (Fin 2) ℝ) v)
      = a * v 0 ^ 2 - b * v 0 * v 1 + c * v 1 ^ 2 := fun v => by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring
  have hherm : (!![a, -b / 2; -b / 2, c] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  constructor
  · rintro ⟨-, h⟩ x y hxy
    have hv : (![x, y] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have h0' := congrFun h0 0
      have h1' := congrFun h0 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0' h1'
      rcases hxy with h | h
      · exact h (by simpa using h0')
      · exact h (by simpa using h1')
    have := h hv
    rw [hq] at this
    simpa using this
  · intro h
    refine ⟨hherm, fun v hv => ?_⟩
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    rw [hq]
    exact h _ _ hv'

end APosteriori.CoupledFBSDEJ.Dissipation
