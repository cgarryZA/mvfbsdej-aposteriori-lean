/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkRiccatiScalar
import Dissertation.CoupledFBSDEJ.GridVectorLinearBase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# The matrix Riccati equation of the linear benchmark

The affine decoupling `Y_t = P(t) X_t + p(t)` of the linear benchmark of §8.1.1 of the
a-posteriori paper, with coupling matrix `G ∈ ℝ^{m×n}` and `β₁, β₂ ≥ 0`, rests on a solution of
the matrix Riccati equation, in forward time,

`P'(t) = β₁ P(t) Gᵀ P(t) − β₂ G`, `P(T) = G`, `t ≤ T`.

With `G Gᵀ = U diag(λ) Uᵀ`, `U` orthogonal and `λ ≥ 0` (the decomposition `EigenData` of the
vector linear base case), the ansatz `P(t) = U diag(a(t)) Uᵀ G` reduces the equation to the scalar
Riccati equations `aₖ' = β₁ λₖ aₖ² − β₂`, `aₖ(T) = 1`, which `Riccati.sol (β₁ λₖ) β₂` solves in
backward time `u = T − t`. Every shape of `G` is covered, including `G = 0`. The decomposition
is not unique, and `benchEigen` fixes one choice of it.

Then `S(t) = P(t) Gᵀ = U diag(aₖ(t) λₖ) Uᵀ`, and for `t ≤ T` the matrix
`I + β₁ S(t) = U diag(1 + β₁ aₖ(t) λₖ) Uᵀ` has all eigenvalues at least `1`, so it is invertible
with inverse `U diag((1 + β₁ aₖ(t) λₖ)⁻¹) Uᵀ`. The coefficients `aₖ` are smooth near every
`t ≤ T`, hence so are `P` and the resolvent `(I + β₁ S)⁻¹`.

Smoothness of matrix-valued maps refers to the entrywise sup norm of `Matrix.Norms.Elementwise`.

## Main definitions

* `eigenConj` — the matrix `U diag(d) Uᵀ` of an eigen-decomposition of `G Gᵀ`.
* `benchPCoef` — the eigen-coefficients `aₖ(t)` of `P(t)`.
* `benchP` — a solution `P(t) = U diag(a(t)) Uᵀ G` of the matrix Riccati equation.
* `benchS` — `S(t) = P(t) Gᵀ`.
* `benchResCoef` — the eigenvalues `1 + β₁ aₖ(t) λₖ` of `I + β₁ S(t)`.

## Main statements

* `benchP_terminal`, `hasDerivAt_benchP` — the terminal value and the Riccati equation.
* `isUnit_one_add_benchS` — `I + β₁ S(t)` is invertible for `t ≤ T`.
* `contDiffAt_benchP`, `contDiffAt_inv_one_add_benchS` — smoothness near every `t ≤ T`.
* `exists_lipschitzOnWith_of_contDiffAt` — a map that is `C¹` near every point of a convex compact
  set is Lipschitz on it.
-/

open Matrix Dissertation.CoupledFBSDEJ

namespace Dissertation.Aposteriori

variable {m n : ℕ}

/-! ### Matrices diagonal in the eigenbasis of `G Gᵀ` -/

section EigenConj

variable {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G)

/-- The matrix `U diag(d) Uᵀ`, diagonal in the eigenbasis of `G Gᵀ` with eigenvalues `d`. -/
noncomputable def eigenConj (d : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  E.U * diagonal d * E.Uᵀ

theorem eigenConj_apply (d : Fin m → ℝ) (i j : Fin m) :
    eigenConj E d i j = ∑ k, E.U i k * d k * E.U j k := by
  simp [eigenConj, Matrix.mul_apply, Matrix.diagonal, mul_comm, mul_assoc]

theorem Ut_mul_U_mul {p : Type*} (X : Matrix (Fin m) p ℝ) : E.Uᵀ * (E.U * X) = X := by
  rw [← Matrix.mul_assoc, E.transpose_mul_self, Matrix.one_mul]

theorem eigenConj_mul_mul {p : Type*} (d d' : Fin m → ℝ) (X : Matrix (Fin m) p ℝ) :
    eigenConj E d * (eigenConj E d' * X) = eigenConj E (d * d') * X := by
  simp only [eigenConj, Matrix.mul_assoc, Ut_mul_U_mul]
  rw [← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
  rfl

theorem eigenConj_mul (d d' : Fin m → ℝ) :
    eigenConj E d * eigenConj E d' = eigenConj E (d * d') := by
  simpa only [Matrix.mul_one] using eigenConj_mul_mul E d d' (1 : Matrix (Fin m) (Fin m) ℝ)

theorem eigenConj_one : eigenConj E 1 = 1 := by
  rw [eigenConj, show diagonal (1 : Fin m → ℝ) = 1 from diagonal_one, Matrix.mul_one,
    E.mul_transpose_self]

theorem eigenConj_add (d d' : Fin m → ℝ) :
    eigenConj E (d + d') = eigenConj E d + eigenConj E d' := by
  have h : diagonal (d + d') = diagonal d + diagonal d' := (diagonal_add d d').symm
  rw [eigenConj, eigenConj, eigenConj, h, Matrix.mul_add, Matrix.add_mul]

theorem eigenConj_sub (d d' : Fin m → ℝ) :
    eigenConj E (d - d') = eigenConj E d - eigenConj E d' := by
  have h : diagonal (d - d') = diagonal d - diagonal d' := (diagonal_sub d d').symm
  rw [eigenConj, eigenConj, eigenConj, h, Matrix.mul_sub, Matrix.sub_mul]

theorem eigenConj_smul (r : ℝ) (d : Fin m → ℝ) :
    eigenConj E (r • d) = r • eigenConj E d := by
  rw [eigenConj, eigenConj, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem mul_transpose_eq_eigenConj : G * Gᵀ = eigenConj E E.lam := E.decomp

theorem eigenConj_mul_inv {x : Fin m → ℝ} (hx : ∀ k, x k ≠ 0) :
    eigenConj E x * eigenConj E x⁻¹ = 1 := by
  rw [eigenConj_mul, ← eigenConj_one E]
  congr 1
  funext k
  simp [mul_inv_cancel₀ (hx k)]

theorem eigenConj_inv_mul {x : Fin m → ℝ} (hx : ∀ k, x k ≠ 0) :
    eigenConj E x⁻¹ * eigenConj E x = 1 := by
  rw [eigenConj_mul, ← eigenConj_one E]
  congr 1
  funext k
  simp [inv_mul_cancel₀ (hx k)]

theorem inv_eigenConj {x : Fin m → ℝ} (hx : ∀ k, x k ≠ 0) :
    (eigenConj E x)⁻¹ = eigenConj E x⁻¹ :=
  Matrix.inv_eq_right_inv (eigenConj_mul_inv E hx)

theorem isUnit_eigenConj {x : Fin m → ℝ} (hx : ∀ k, x k ≠ 0) : IsUnit (eigenConj E x) :=
  ⟨⟨_, _, eigenConj_mul_inv E hx, eigenConj_inv_mul E hx⟩, rfl⟩

theorem hasDerivAt_eigenConj_mul {p : Type*} [Finite p] (B : Matrix (Fin m) p ℝ)
    {d : ℝ → Fin m → ℝ} {d' : Fin m → ℝ} {t : ℝ} (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s => eigenConj E (d s) * B) (eigenConj E d' * B) t := by
  have := Fintype.ofFinite p
  have hk : ∀ k, HasDerivAt (fun s => d s k) (d' k) t := hasDerivAt_pi.1 hd
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, eigenConj_apply]
  exact HasDerivAt.fun_sum fun l _ => (HasDerivAt.fun_sum fun k _ =>
    ((hk k).const_mul (E.U i k)).mul_const (E.U l k)).mul_const (B l j)

end EigenConj

/-! ### The solution of the matrix Riccati equation -/

section Bench

variable (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ T : ℝ)

/-- A fixed orthogonal diagonalisation `G Gᵀ = U diag(λ) Uᵀ`. -/
noncomputable def benchEigen : EigenData G := Classical.choice (exists_eigenData G)

/-- The eigen-coefficients `aₖ(t) = a(β₁ λₖ, β₂; T − t)` of `P(t) = U diag(a(t)) Uᵀ G`, with
`a(c, α; ·)` the solution of the scalar Riccati equation `a' = α − c a²`, `a(0) = 1`. -/
noncomputable def benchPCoef (t : ℝ) : Fin m → ℝ :=
  fun k => Riccati.sol (β₁ * (benchEigen G).lam k) β₂ (T - t)

/-- A solution `P(t) = U diag(a(t)) Uᵀ G`, on `t ≤ T`, of the matrix Riccati equation
`P' = β₁ P Gᵀ P − β₂ G`, `P(T) = G`. -/
noncomputable def benchP (t : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  eigenConj (benchEigen G) (benchPCoef G β₁ β₂ T t) * G

/-- The matrix `S(t) = P(t) Gᵀ`. -/
noncomputable def benchS (t : ℝ) : Matrix (Fin m) (Fin m) ℝ := benchP G β₁ β₂ T t * Gᵀ

/-- The eigenvalues `1 + β₁ aₖ(t) λₖ` of `I + β₁ S(t)`. -/
noncomputable def benchResCoef (t : ℝ) : Fin m → ℝ :=
  1 + β₁ • (benchPCoef G β₁ β₂ T t * (benchEigen G).lam)

variable {G β₁ β₂ T}

theorem benchPCoef_self : benchPCoef G β₁ β₂ T T = 1 :=
  funext fun k => by simp [benchPCoef, Riccati.sol_zero]

/-- **The terminal value** `P(T) = G`. -/
theorem benchP_terminal : benchP G β₁ β₂ T T = G := by
  rw [benchP, benchPCoef_self, eigenConj_one, Matrix.one_mul]

theorem benchPCoef_pos (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {t : ℝ} (ht : t ≤ T) (k : Fin m) :
    0 < benchPCoef G β₁ β₂ T t k :=
  Riccati.sol_pos (mul_nonneg hβ₁ ((benchEigen G).lam_nonneg k)) hβ₂ (sub_nonneg.2 ht)

theorem hasDerivAt_benchPCoef (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {t : ℝ} (ht : t ≤ T) :
    HasDerivAt (benchPCoef G β₁ β₂ T)
      (β₁ • (benchPCoef G β₁ β₂ T t * (benchEigen G).lam * benchPCoef G β₁ β₂ T t) - β₂ • 1)
      t := by
  refine hasDerivAt_pi.2 fun k => ?_
  have h := (Riccati.hasDerivAt_sol (mul_nonneg hβ₁ ((benchEigen G).lam_nonneg k)) hβ₂
    (sub_nonneg.2 ht)).comp_const_sub T t
  refine h.congr_deriv ?_
  simp only [benchPCoef, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul]
  ring

theorem benchS_eq (t : ℝ) :
    benchS G β₁ β₂ T t
      = eigenConj (benchEigen G) (benchPCoef G β₁ β₂ T t * (benchEigen G).lam) := by
  rw [benchS, benchP, Matrix.mul_assoc, mul_transpose_eq_eigenConj (benchEigen G), eigenConj_mul]

theorem benchP_mul_transpose_mul (t : ℝ) :
    benchP G β₁ β₂ T t * Gᵀ * benchP G β₁ β₂ T t = eigenConj (benchEigen G)
      (benchPCoef G β₁ β₂ T t * (benchEigen G).lam * benchPCoef G β₁ β₂ T t) * G := by
  rw [← benchS, benchS_eq, benchP, eigenConj_mul_mul]

theorem benchP_riccati_eq (t : ℝ) :
    β₁ • (benchP G β₁ β₂ T t * Gᵀ * benchP G β₁ β₂ T t) - β₂ • G = eigenConj (benchEigen G)
      (β₁ • (benchPCoef G β₁ β₂ T t * (benchEigen G).lam * benchPCoef G β₁ β₂ T t) - β₂ • 1)
      * G := by
  rw [benchP_mul_transpose_mul, eigenConj_sub, eigenConj_smul, eigenConj_smul, eigenConj_one,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

/-- **The matrix Riccati equation** `P'(t) = β₁ P(t) Gᵀ P(t) − β₂ G` at every `t ≤ T`. -/
theorem hasDerivAt_benchP (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {t : ℝ} (ht : t ≤ T) :
    HasDerivAt (benchP G β₁ β₂ T)
      (β₁ • (benchP G β₁ β₂ T t * Gᵀ * benchP G β₁ β₂ T t) - β₂ • G) t := by
  rw [benchP_riccati_eq]
  exact hasDerivAt_eigenConj_mul (benchEigen G) G (hasDerivAt_benchPCoef hβ₁ hβ₂ ht)

theorem one_add_benchS_eq (t : ℝ) :
    1 + β₁ • benchS G β₁ β₂ T t = eigenConj (benchEigen G) (benchResCoef G β₁ β₂ T t) := by
  rw [benchS_eq, benchResCoef, eigenConj_add, eigenConj_smul, eigenConj_one]

theorem one_le_benchResCoef (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {t : ℝ} (ht : t ≤ T) (k : Fin m) :
    1 ≤ benchResCoef G β₁ β₂ T t k := by
  have := mul_nonneg hβ₁
    (mul_nonneg (benchPCoef_pos (G := G) hβ₁ hβ₂ ht k).le ((benchEigen G).lam_nonneg k))
  simp only [benchResCoef, Pi.add_apply, Pi.one_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  linarith

theorem benchResCoef_ne_zero (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {t : ℝ} (ht : t ≤ T) (k : Fin m) :
    benchResCoef G β₁ β₂ T t k ≠ 0 :=
  (zero_lt_one.trans_le (one_le_benchResCoef hβ₁ hβ₂ ht k)).ne'

/-- `I + β₁ S(t)` is invertible for `t ≤ T`. -/
theorem isUnit_one_add_benchS (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {t : ℝ} (ht : t ≤ T) :
    IsUnit (1 + β₁ • benchS G β₁ β₂ T t) := by
  rw [one_add_benchS_eq]
  exact isUnit_eigenConj _ (benchResCoef_ne_zero hβ₁ hβ₂ ht)

end Bench

/-! ### Regularity in time -/

section Regularity

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ T : ℝ}

theorem contDiffAt_eigenConj_mul {E : EigenData G} {p : Type*} [Fintype p]
    (B : Matrix (Fin m) p ℝ) {N : WithTop ℕ∞} {d : ℝ → Fin m → ℝ} {t : ℝ}
    (hd : ∀ k, ContDiffAt ℝ N (fun s => d s k) t) :
    ContDiffAt ℝ N (fun s => eigenConj E (d s) * B) t := by
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, eigenConj_apply]
  exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun k _ =>
    (contDiffAt_const.mul (hd k)).mul contDiffAt_const).mul contDiffAt_const

theorem contDiffAt_matrix_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {N : WithTop ℕ∞} {f : ℝ → Matrix p q ℝ} {g : ℝ → Matrix q r ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ N f t) (hg : ContDiffAt ℝ N g t) :
    ContDiffAt ℝ N (fun s => f s * g s) t := by
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ =>
    (contDiffAt_pi.1 (contDiffAt_pi.1 hf i) l).mul (contDiffAt_pi.1 (contDiffAt_pi.1 hg l) j)

/-- A map that is `C¹` near every point of a convex compact set is Lipschitz on it. -/
theorem exists_lipschitzOnWith_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {s : Set ℝ} (hs : Convex ℝ s) (hs' : IsCompact s)
    (hf : ∀ t ∈ s, ContDiffAt ℝ 1 f t) : ∃ K, LipschitzOnWith K f s :=
  ContDiffOn.exists_lipschitzOnWith (fun t ht => (hf t ht).contDiffWithinAt) one_ne_zero hs hs'

theorem contDiffAt_benchPCoef (hβ₁ : 0 ≤ β₁) {N : WithTop ℕ∞} {t : ℝ} (ht : t ≤ T)
    (k : Fin m) : ContDiffAt ℝ N (fun s => benchPCoef G β₁ β₂ T s k) t := by
  have hsub : ContDiff ℝ N fun s : ℝ => T - s := contDiff_const.sub contDiff_id
  exact ((Riccati.contDiff_num.comp hsub).contDiffAt).div
    ((Riccati.contDiff_den.comp hsub).contDiffAt)
    (zero_lt_one.trans_le (Riccati.one_le_den (mul_nonneg hβ₁ ((benchEigen G).lam_nonneg k))
      (sub_nonneg.2 ht))).ne'

/-- `P` is smooth near every `t ≤ T`. -/
theorem contDiffAt_benchP (hβ₁ : 0 ≤ β₁) {N : WithTop ℕ∞} {t : ℝ} (ht : t ≤ T) :
    ContDiffAt ℝ N (benchP G β₁ β₂ T) t :=
  contDiffAt_eigenConj_mul G fun k => contDiffAt_benchPCoef hβ₁ ht k

theorem contDiffAt_benchResCoef (hβ₁ : 0 ≤ β₁) {N : WithTop ℕ∞} {t : ℝ} (ht : t ≤ T)
    (k : Fin m) : ContDiffAt ℝ N (fun s => benchResCoef G β₁ β₂ T s k) t :=
  contDiffAt_const.add
    (contDiffAt_const.mul ((contDiffAt_benchPCoef hβ₁ ht k).mul contDiffAt_const))

theorem eventually_benchResCoef_ne (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {t : ℝ} (ht : t ≤ T) :
    ∀ᶠ s in 𝓝 t, ∀ k, benchResCoef G β₁ β₂ T s k ≠ 0 :=
  eventually_all.2 fun k => (contDiffAt_benchResCoef (N := 0) hβ₁ ht k).continuousAt.eventually_ne
    (benchResCoef_ne_zero hβ₁ hβ₂ ht k)

theorem inv_one_add_benchS_eventuallyEq (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {t : ℝ} (ht : t ≤ T) :
    (fun s => (1 + β₁ • benchS G β₁ β₂ T s)⁻¹)
      =ᶠ[𝓝 t] fun s => eigenConj (benchEigen G) (benchResCoef G β₁ β₂ T s)⁻¹ * 1 :=
  (eventually_benchResCoef_ne (G := G) hβ₁ hβ₂ ht).mono fun s hs => by
    dsimp only
    rw [Matrix.mul_one, one_add_benchS_eq, inv_eigenConj _ hs]

/-- The resolvent `t ↦ (I + β₁ S(t))⁻¹` is smooth near every `t ≤ T`. -/
theorem contDiffAt_inv_one_add_benchS (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {N : WithTop ℕ∞} {t : ℝ}
    (ht : t ≤ T) : ContDiffAt ℝ N (fun s => (1 + β₁ • benchS G β₁ β₂ T s)⁻¹) t :=
  ContDiffAt.congr_of_eventuallyEq (contDiffAt_eigenConj_mul 1 fun k =>
      (contDiffAt_benchResCoef hβ₁ ht k).inv (benchResCoef_ne_zero hβ₁ hβ₂ ht k))
    (inv_one_add_benchS_eventuallyEq hβ₁ hβ₂ ht)

end Regularity

end Dissertation.Aposteriori
