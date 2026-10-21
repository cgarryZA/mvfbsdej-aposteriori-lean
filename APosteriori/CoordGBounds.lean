/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TupleCoords
import APosteriori.CoupledFBSDEJ.GridVectorStability
import MVFBSDEJ.WellPosedness.Robustness.CouplingNorm
import MVFBSDEJ.WellPosedness.System.FullRank

/-!
# The coupling matrix on Hilbert-valued coordinates

Let `G ∈ ℝ^{m×n}` act coordinatewise on families of vectors of a real inner product space `V`,
`(G v)_c = ∑ₐ G_{ca} vₐ` for `v : Fin n → V` and `(Gᵀ w)ₐ = ∑_c G_{ca} w_c` for `w : Fin m → V`.
Every quadratic inequality between such sums that holds for `V = ℝ` holds for every `V`: the
family `v` has real coordinates `xᵢₐ = ⟪eᵢ, vₐ⟫` in an orthonormal basis `(eᵢ)` of its (finite
dimensional) span, and `‖∑ₐ rₐ vₐ‖² = ∑ᵢ (∑ₐ rₐ xᵢₐ)²` for every `r ∈ ℝⁿ`, so the inequality
for `V` is the sum over `i` of the scalar inequality at the vectors `xᵢ`. The space `V` need not
be complete or separable.

Applied to the operator-norm bound `|G x|² ≤ ‖G‖² |x|²` and to the coercivity of Assumption 2.4,
this gives, with `‖G‖` the operator norm of `x ↦ G x` on `ℝⁿ` and `c_G = s_min(G)⁻²`,

`∑_c ‖(G v)_c‖² ≤ ‖G‖² ∑ₐ ‖vₐ‖²`,   `∑ₐ ‖(Gᵀ w)ₐ‖² ≤ ‖G‖² ∑_c ‖w_c‖²`,
`∑ₐ ‖vₐ‖² ≤ c_G ∑_c ‖(G v)_c‖²` (`n ≤ m`),   `∑_c ‖w_c‖² ≤ c_G ∑ₐ ‖(Gᵀ w)ₐ‖²` (`m ≤ n`),

for `G` of full rank in the last two. The first two improve on the Frobenius bound
`∑_c ‖(G v)_c‖² ≤ ‖G‖²_F ∑ₐ ‖vₐ‖²`, whose constant `‖G‖²_F` can be as large as
`min(m, n) ‖G‖²`, and the scalar rank conditions of the vector-valued discrete model extend to
every inner product space.

## Main statements

* `exists_real_coords` — real coordinates of a finite family in an inner product space.
* `sum_norm_sum_smul_sq_le_of_real` — a scalar quadratic inequality between coordinatewise
  sums holds on every inner product space.
* `sum_norm_sum_smul_sq_le_opNorm`, `sum_norm_sum_transpose_smul_sq_le_opNorm` — the
  operator-norm bounds for `G` and `Gᵀ`.
* `rankA_of_rank`, `rankB_of_rank`, `VecTuple.RankA.sum_norm_sq_le`,
  `VecTuple.RankB.sum_norm_sq_le` — the rank conditions of the vector model from full rank, and
  on every inner product space.
-/

open MeasureTheory Matrix WithLp MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped InnerProductSpace

namespace APosteriori
open MVFBSDEJ APosteriori

/-! ### Real coordinates of a finite family -/

section RealCoords

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Real coordinates of a finite family**: for `v : ι → V` there are finitely many vectors
`xᵢ ∈ ℝ^ι` with `‖∑ₐ rₐ vₐ‖² = ∑ᵢ (∑ₐ rₐ xᵢₐ)²` for every `r ∈ ℝ^ι`; the coordinates
`xᵢₐ = ⟪eᵢ, vₐ⟫` of the family in an orthonormal basis `(eᵢ)` of its span. -/
theorem exists_real_coords {ι : Type*} [Fintype ι] (v : ι → V) :
    ∃ (r : ℕ) (x : Fin r → ι → ℝ),
      ∀ c : ι → ℝ, ‖∑ a, c a • v a‖ ^ 2 = ∑ i, (∑ a, c a * x i a) ^ 2 := by
  classical
  set W := Submodule.span ℝ (Set.range v)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  set b := stdOrthonormalBasis ℝ W
  refine ⟨Module.finrank ℝ W, fun i a => ⟪(b i : V), v a⟫_ℝ, fun c => ?_⟩
  have hmem : ∑ a, c a • v a ∈ W :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have h := b.sum_sq_inner_right ⟨_, hmem⟩
  have hn : ‖(⟨_, hmem⟩ : W)‖ = ‖∑ a, c a • v a‖ := rfl
  rw [← hn, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_inner, inner_sum]
  simp only [inner_smul_right]

/-- **Scalar quadratic inequalities between coordinatewise sums hold on every inner product
space**: if `∑_c (∑ₐ A_{ca} xₐ)² ≤ K ∑_b (∑ₐ B_{ba} xₐ)²` for every `x ∈ ℝ^ι`, then
`∑_c ‖∑ₐ A_{ca} vₐ‖² ≤ K ∑_b ‖∑ₐ B_{ba} vₐ‖²` for every `v : ι → V`. -/
theorem sum_norm_sum_smul_sq_le_of_real {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    (A : κ → ι → ℝ) (B : κ' → ι → ℝ) {K : ℝ}
    (h : ∀ x : ι → ℝ, ∑ c, (∑ a, A c a * x a) ^ 2 ≤ K * ∑ b, (∑ a, B b a * x a) ^ 2)
    (v : ι → V) :
    ∑ c, ‖∑ a, A c a • v a‖ ^ 2 ≤ K * ∑ b, ‖∑ a, B b a • v a‖ ^ 2 := by
  obtain ⟨r, x, hx⟩ := exists_real_coords v
  simp only [hx]
  rw [Finset.sum_comm, Finset.sum_comm (γ := κ'), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h (x i)

/-- `∑ₐ (δ_{ba})ₐ vₐ = v_b`: the identity matrix in the coordinatewise sums. -/
theorem sum_one_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V) (b : ι) :
    ∑ a, (1 : Matrix ι ι ℝ) b a • v a = v b := by
  simp [Matrix.one_apply]

end RealCoords

/-! ### The operator-norm bounds -/

section OpNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n m : ℕ}
  (G : Matrix (Fin m) (Fin n) ℝ)

/-- **`|G x|² ≤ ‖G‖² |x|²` in coordinates**, with `‖G‖` the operator norm of `GX G`. -/
theorem sum_sq_mulVec_le_opNorm (x : Fin n → ℝ) :
    ∑ c, (∑ a, G c a * x a) ^ 2 ≤ ‖GX G‖ ^ 2 * ∑ a, x a ^ 2 := by
  have h := mulVec_dotProduct_le G x
  simpa only [dotProduct, mulVec, sq] using h

/-- The operator norm of `Gᵀ` on `ℝᵐ` is that of `G` on `ℝⁿ`. -/
theorem norm_GX_transpose : ‖GX Gᵀ‖ = ‖GX G‖ := by
  rw [← adjoint_GX, norm_adjoint_GX]

/-- **`|Gᵀ y|² ≤ ‖G‖² |y|²` in coordinates**, with `‖G‖` the operator norm of `GX G`. -/
theorem sum_sq_vecMul_le_opNorm (y : Fin m → ℝ) :
    ∑ a, (∑ c, G c a * y c) ^ 2 ≤ ‖GX G‖ ^ 2 * ∑ c, y c ^ 2 := by
  have h := sum_sq_mulVec_le_opNorm Gᵀ y
  simpa only [transpose_apply, norm_GX_transpose] using h

/-- **The operator-norm bound on Hilbert-valued coordinates**:
`∑_c ‖∑ₐ G_{ca} vₐ‖² ≤ ‖G‖² ∑ₐ ‖vₐ‖²`. -/
theorem sum_norm_sum_smul_sq_le_opNorm (v : Fin n → V) :
    ∑ c, ‖∑ a, G c a • v a‖ ^ 2 ≤ ‖GX G‖ ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
  classical
  have h := sum_norm_sum_smul_sq_le_of_real (fun c a => G c a) (1 : Matrix (Fin n) (Fin n) ℝ)
    (K := ‖GX G‖ ^ 2) (fun x => by simpa [Matrix.one_apply] using sum_sq_mulVec_le_opNorm G x) v
  simpa only [sum_one_smul] using h

/-- **The operator-norm bound for `Gᵀ` on Hilbert-valued coordinates**:
`∑ₐ ‖∑_c G_{ca} w_c‖² ≤ ‖G‖² ∑_c ‖w_c‖²`. -/
theorem sum_norm_sum_transpose_smul_sq_le_opNorm (w : Fin m → V) :
    ∑ a, ‖∑ c, G c a • w c‖ ^ 2 ≤ ‖GX G‖ ^ 2 * ∑ c, ‖w c‖ ^ 2 := by
  have h := sum_norm_sum_smul_sq_le_opNorm Gᵀ w
  simpa only [transpose_apply, norm_GX_transpose] using h

end OpNorm

/-! ### The rank conditions of the vector model -/

section VecRank

open APosteriori.CoupledFBSDEJ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n m : ℕ}
  (G : Matrix (Fin m) (Fin n) ℝ)

/-- **Case A of the vector model from full rank**: for `m ≤ n` and `G` of full rank, `Gᵀ` is
coercive with `c_G = s_min(G)⁻²`. -/
theorem rankA_of_rank (hG : G.rank = min m n) (h : m ≤ n) : VecTuple.RankA G (sMin G ^ 2)⁻¹ :=
  fun v => by
    have hv := backwardCoercive_of_rank h (by rw [hG, min_eq_left h]) v
    simpa [dotProduct, mulVec, sq, transpose_apply] using hv

/-- **Case B of the vector model from full rank**: for `n ≤ m` and `G` of full rank, `G` is
coercive with `c_G = s_min(G)⁻²`. -/
theorem rankB_of_rank (hG : G.rank = min m n) (h : n ≤ m) : VecTuple.RankB G (sMin G ^ 2)⁻¹ :=
  fun x => by
    have hx := forwardCoercive_of_rank h (by rw [hG, min_eq_right h]) x
    simpa [dotProduct, mulVec, sq] using hx

variable {G} {cG : ℝ}

/-- **Case A on every inner product space**: `∑_c ‖w_c‖² ≤ c_G ∑ₐ ‖∑_c G_{ca} w_c‖²`. -/
theorem _root_.APosteriori.CoupledFBSDEJ.VecTuple.RankA.sum_norm_sq_le
    (hA : VecTuple.RankA G cG) (w : Fin m → V) :
    ∑ c, ‖w c‖ ^ 2 ≤ cG * ∑ a, ‖∑ c, G c a • w c‖ ^ 2 := by
  classical
  have h := sum_norm_sum_smul_sq_le_of_real (1 : Matrix (Fin m) (Fin m) ℝ) (fun a c => G c a)
    (K := cG) (fun y => by simpa [Matrix.one_apply] using hA y) w
  simpa only [sum_one_smul] using h

/-- **Case B on every inner product space**: `∑ₐ ‖vₐ‖² ≤ c_G ∑_c ‖∑ₐ G_{ca} vₐ‖²`. -/
theorem _root_.APosteriori.CoupledFBSDEJ.VecTuple.RankB.sum_norm_sq_le
    (hB : VecTuple.RankB G cG) (v : Fin n → V) :
    ∑ a, ‖v a‖ ^ 2 ≤ cG * ∑ c, ‖∑ a, G c a • v a‖ ^ 2 := by
  classical
  have h := sum_norm_sum_smul_sq_le_of_real (1 : Matrix (Fin n) (Fin n) ℝ) (fun c a => G c a)
    (K := cG) (fun x => by simpa [Matrix.one_apply] using hB x) v
  simpa only [sum_one_smul] using h

end VecRank

end APosteriori
