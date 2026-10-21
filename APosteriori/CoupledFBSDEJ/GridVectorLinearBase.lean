/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridVectorStability
import APosteriori.CoupledFBSDEJ.GridStabilityB
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# The eigen-decomposition of `G Gᵀ`

The linear base case of the vector continuation decouples along the eigenvectors of `G Gᵀ`. By
Mathlib's spectral theorem the symmetric positive semidefinite matrix `G Gᵀ` has an orthogonal
diagonalisation `G Gᵀ = U diag(λ) Uᵀ` with nonnegative eigenvalues; the rotation identities
`U (Uᵀ v) = v`, `Uᵀ (U v) = v` and `G Gᵀ (U v) = U (diag(λ) v)` are recorded entrywise, together
with some finite-sum algebra.

## Main definitions

* `EigenData` — an orthogonal diagonalisation of `G Gᵀ` with nonnegative eigenvalues.

## Main statements

* `exists_eigenData` — every `G Gᵀ` has one.
* `EigenData.sum_col`, `EigenData.sum_row` — the columns and rows of `U` are orthonormal.
* `EigenData.sum_U_Ut`, `EigenData.sum_Ut_U`, `EigenData.sum_GGt_mul`, `EigenData.sum_GGt_U` —
  the rotation identities.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep Matrix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
variable {N d n m : ℕ}

/-! ### Sum algebra -/

section SumAlgebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem sum_mul_const_mul (g A : ι → ℝ) (r : ℝ) : ∑ a, g a * (r * A a) = r * ∑ a, g a * A a := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem sum_mul_sum_mul (g : ι → ℝ) (F : ι → κ → ℝ) (V : κ → ℝ) :
    ∑ a, g a * ∑ k', F a k' * V k' = ∑ k', (∑ a, g a * F a k') * V k' := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a _ => by ring

theorem sum_mul_add (g A B : ι → ℝ) : ∑ a, g a * (A a + B a) = ∑ a, g a * A a + ∑ a, g a * B a := by
  simp only [mul_add, Finset.sum_add_distrib]

end SumAlgebra

/-! ### The eigen-decomposition of `G Gᵀ` -/

/-- An orthogonal diagonalisation `G Gᵀ = U diag(λ) Uᵀ` with nonnegative eigenvalues. -/
structure EigenData (G : Matrix (Fin m) (Fin n) ℝ) where
  /-- The orthogonal matrix of eigenvectors. -/
  U : Matrix (Fin m) (Fin m) ℝ
  /-- The eigenvalues. -/
  lam : Fin m → ℝ
  /-- `Uᵀ U = 1`. -/
  transpose_mul_self : Uᵀ * U = 1
  /-- `U Uᵀ = 1`. -/
  mul_transpose_self : U * Uᵀ = 1
  /-- The eigenvalues are nonnegative. -/
  lam_nonneg : ∀ k, 0 ≤ lam k
  /-- `G Gᵀ = U diag(λ) Uᵀ`. -/
  decomp : G * Gᵀ = U * diagonal lam * Uᵀ

/-- The spectral theorem for the symmetric positive semidefinite matrix `G Gᵀ`. -/
theorem exists_eigenData (G : Matrix (Fin m) (Fin n) ℝ) : Nonempty (EigenData G) := by
  have hpsd : (G * Gᴴ).PosSemidef := posSemidef_self_mul_conjTranspose G
  have hH : (G * Gᴴ).IsHermitian := hpsd.1
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hmem := hH.eigenvectorUnitary.2
  set U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hU
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hmem
  have h2 : star U * U = 1 := mem_unitaryGroup_iff'.mp hmem
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h3 : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin m) (Fin m) ℝ)
      = diagonal hH.eigenvalues := by
    congr 1
  refine ⟨⟨U, hH.eigenvalues, ?_, ?_, hpsd.eigenvalues_nonneg, ?_⟩⟩
  · rw [← hstar]; exact h2
  · rw [← hstar]; exact h1
  · calc G * Gᵀ = G * Gᴴ := by rw [conjTranspose_eq_transpose_of_trivial]
      _ = U * diagonal hH.eigenvalues * Uᵀ := hspec.trans (by rw [h3, hstar])

namespace EigenData
open APosteriori

variable {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G)

/-- The columns of `U` are orthonormal: `∑_c U_{ck} U_{ck'} = δ_{kk'}`. -/
theorem sum_col (k k' : Fin m) : ∑ c, E.U c k * E.U c k' = if k = k' then 1 else 0 := by
  have h := congrFun (congrFun E.transpose_mul_self k) k'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.transpose_apply] using h

/-- The rows of `U` are orthonormal: `∑_k U_{ck} U_{c'k} = δ_{cc'}`. -/
theorem sum_row (c c' : Fin m) : ∑ k, E.U c k * E.U c' k = if c = c' then 1 else 0 := by
  have h := congrFun (congrFun E.mul_transpose_self c) c'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.transpose_apply] using h

/-- The entries of `G Gᵀ` through the eigen-decomposition. -/
theorem sum_GGt (c c' : Fin m) : ∑ a, G c a * G c' a = ∑ k, E.U c k * E.lam k * E.U c' k := by
  have h := congrFun (congrFun E.decomp c) c'
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  simpa [Matrix.transpose_apply, Matrix.mul_diagonal] using h

/-- `U (Uᵀ v) = v`. -/
theorem sum_U_Ut (v : Fin m → ℝ) (c : Fin m) : ∑ k, E.U c k * ∑ c', E.U c' k * v c' = v c := by
  calc ∑ k, E.U c k * ∑ c', E.U c' k * v c'
      = ∑ k, ∑ c', E.U c k * E.U c' k * v c' := Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c' _ => by ring
    _ = ∑ c', ∑ k, E.U c k * E.U c' k * v c' := Finset.sum_comm
    _ = ∑ c', (∑ k, E.U c k * E.U c' k) * v c' :=
        Finset.sum_congr rfl fun c' _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ c', (if c = c' then 1 else 0) * v c' :=
        Finset.sum_congr rfl fun c' _ => by rw [E.sum_row]
    _ = v c := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `Uᵀ (U v) = v`. -/
theorem sum_Ut_U (v : Fin m → ℝ) (k : Fin m) : ∑ c, E.U c k * ∑ k', E.U c k' * v k' = v k := by
  calc ∑ c, E.U c k * ∑ k', E.U c k' * v k'
      = ∑ c, ∑ k', E.U c k * E.U c k' * v k' := Finset.sum_congr rfl fun c _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ => by ring
    _ = ∑ k', ∑ c, E.U c k * E.U c k' * v k' := Finset.sum_comm
    _ = ∑ k', (∑ c, E.U c k * E.U c k') * v k' :=
        Finset.sum_congr rfl fun k' _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ k', (if k = k' then 1 else 0) * v k' :=
        Finset.sum_congr rfl fun k' _ => by rw [E.sum_col]
    _ = v k := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `G Gᵀ y = U diag(λ) Uᵀ y`, entrywise. -/
theorem sum_GGt_mul (y : Fin m → ℝ) (c : Fin m) :
    ∑ c', (∑ a, G c a * G c' a) * y c' = ∑ k, E.U c k * (E.lam k * ∑ c', E.U c' k * y c') := by
  calc ∑ c', (∑ a, G c a * G c' a) * y c'
      = ∑ c', (∑ k, E.U c k * E.lam k * E.U c' k) * y c' :=
        Finset.sum_congr rfl fun c' _ => by rw [E.sum_GGt]
    _ = ∑ c', ∑ k, E.U c k * (E.lam k * (E.U c' k * y c')) :=
        Finset.sum_congr rfl fun c' _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ c', E.U c k * (E.lam k * (E.U c' k * y c')) := Finset.sum_comm
    _ = ∑ k, E.U c k * (E.lam k * ∑ c', E.U c' k * y c') :=
        Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, Finset.mul_sum]

/-- `G Gᵀ (U v) = U (diag(λ) v)`, entrywise. -/
theorem sum_GGt_U (v : Fin m → ℝ) (c : Fin m) :
    ∑ c', (∑ a, G c a * G c' a) * ∑ k, E.U c' k * v k = ∑ k, E.U c k * (E.lam k * v k) := by
  rw [E.sum_GGt_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [E.sum_Ut_U]

end EigenData

end APosteriori.CoupledFBSDEJ
