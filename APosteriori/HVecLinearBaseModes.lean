/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HLinearBaseBounds

/-!
# The energies of the vector linear base case along the eigen-directions

Let `G ∈ ℝ^{m×n}` with `G Gᵀ = U diag(λ) Uᵀ`, `β₁, β₂ ≥ 0`, and let `Θ` be the vector solution of
the linear base case with a square-integrable adapted source `(χ, γ, φ, ζ)` and datum `ξ₀`. Its
backward components are the rotations `Y = U Ŷ`, `Z = U Ẑ`, `M = U M̂` of the scalar solutions along
the eigen-directions, with `Ŷₖ = P⁽ᵏ⁾ X̂ₖ + p⁽ᵏ⁾`, `X̂ = Uᵀ G X`, and the scalar sources are
`((Uᵀ G χ)ₖ, (Uᵀ G γ)ₖ, (Uᵀ φ)ₖ, (Uᵀ ζ)ₖ)`. If `λₖ (P⁽ᵏ⁾ᵢ)² ≤ K²` at every node and along every
eigen-direction, then, since `U` is orthogonal,

`∑_c E|Y_{c,i}|² ≤ 2 K² E|Xᵢ|² + 2 ∑ₖ E|p⁽ᵏ⁾ᵢ|²`,   `∑_c E‖Z_{c,i}‖² ≤ ∑ₖ E‖Ẑₖ,ᵢ‖²`,
`∑_c E|M_{c,N}|² = ∑ₖ E|M̂ₖ,N|²`,

and the scalar sources satisfy `∑ₖ E|ζ̂ₖ|² = E|ζ|²`, `∑ₖ E|φ̂ₖ,ᵢ|² = E|φᵢ|²`,
`∑ₖ (P⁽ᵏ⁾_{i+1})² E|χ̂ₖ,ᵢ|² ≤ K² E|χᵢ|²` and `∑ₖ (P⁽ᵏ⁾_{i+1})² E‖γ̂ₖ,ᵢ‖² ≤ K² ∑ₐ E‖γ_{a,i}‖²`. With
bounds (a)–(c) along every eigen-direction this gives, for `τ ≤ 1`, on a grid of horizon
`N τ ≤ T`, with `Pχ = ∑ᵢ τ E|χᵢ|²`, `Pγ = ∑ᵢ τ ∑ₐ E‖γ_{a,i}‖²`, `Pφ = ∑ᵢ τ E|φᵢ|²`:

* `∑ₖ E|p⁽ᵏ⁾ᵢ|² ≤ B_p = 2 E|ζ|² + 4 T (K² Pχ + Pφ)`;
* `∑ₖ ∑ᵢ (τ E‖Z̃ₖ,ᵢ‖² + E|Rₖ,ᵢ|²) ≤ B_kw = E|ζ|² + T B_p + 2 (K² Pχ + Pφ)`;
* `∑ᵢ τ ∑_c E‖Z_{c,i}‖² ≤ 2 K² Pγ + 2 B_kw` and `E|M_N|² = ∑ₖ ∑ᵢ E|Rₖ,ᵢ|² ≤ B_kw`.

## Main statements

* `EigenData.sum_sq_Ut_mul`, `EigenData.sum_norm_U_smul_sq_le`, `EigenData.sum_norm_sq_mul_le`
  — the rotations and the weighted Bessel inequality on Hilbert-valued coordinates.
* `HVecLinearBase.sum_integral_p_sq_le` — the offsets.
* `HVecLinearBase.sum_kw_le` — the martingale parts of the offsets.
* `HVecLinearBase.sum_Z_le`, `HVecLinearBase.eM_eq` — the integrands and the orthogonal
  martingale.
* `HVecLinearBase.eY_le` — the backward values through the forward values.
-/

open MeasureTheory ProbabilityTheory APosteriori.OneStep MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System
  APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### Rotations and the weighted Bessel inequality -/

namespace EigenData
open MVFBSDEJ APosteriori

variable {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G)

/-- `|Uᵀ z|² = |z|²` in coordinates. -/
theorem sum_sq_Ut_mul (z : Fin m → ℝ) : ∑ k, (∑ c, E.U c k * z c) ^ 2 = ∑ c, z c ^ 2 := by
  calc ∑ k, (∑ c, E.U c k * z c) ^ 2
      = ∑ k, ∑ c, ∑ c', (E.U c k * z c) * (E.U c' k * z c') := by
        simp_rw [sq, Finset.sum_mul_sum]
    _ = ∑ c, ∑ c', (∑ k, E.U c k * E.U c' k) * (z c * z c') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ c, z c ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [E.sum_row, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, sq]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `∑_c ‖∑ₖ U_{ck} vₖ‖² ≤ ∑ₖ ‖vₖ‖²` on Hilbert-valued coordinates. -/
theorem sum_norm_U_smul_sq_le (v : Fin m → V) :
    ∑ c, ‖∑ k, E.U c k • v k‖ ^ 2 ≤ ∑ k, ‖v k‖ ^ 2 := by
  classical
  have h := sum_norm_sum_smul_sq_le_of_real (fun c k => E.U c k)
    (1 : Matrix (Fin m) (Fin m) ℝ) (K := 1) (fun x => by
      rw [E.sum_sq_U_mul, one_mul]
      simp [Matrix.one_apply]) v
  simpa only [sum_one_smul, one_mul] using h

/-- **The weighted Bessel inequality on Hilbert-valued coordinates**: if `λₖ pₖ² ≤ K²` for every
`k`, then `∑ₖ pₖ² ‖∑_c U_{ck} ∑ₐ G_{ca} vₐ‖² ≤ K² ∑ₐ ‖vₐ‖²`. -/
theorem sum_norm_sq_mul_le (p : Fin m → ℝ) {K : ℝ} (hp : ∀ k, E.lam k * p k ^ 2 ≤ K ^ 2)
    (v : Fin n → V) :
    ∑ k, p k ^ 2 * ‖∑ c, E.U c k • ∑ a, G c a • v a‖ ^ 2 ≤ K ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
  classical
  have hrw : ∀ k, p k ^ 2 * ‖∑ c, E.U c k • ∑ a, G c a • v a‖ ^ 2
      = ‖∑ a, (p k * ∑ c, E.U c k * G c a) • v a‖ ^ 2 := fun k => by
    have e : ∑ a, (p k * ∑ c, E.U c k * G c a) • v a
        = p k • ∑ c, E.U c k • ∑ a, G c a • v a := by
      simp only [Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [hrw]
  have h := sum_norm_sum_smul_sq_le_of_real (fun k a => p k * ∑ c, E.U c k * G c a)
    (1 : Matrix (Fin n) (Fin n) ℝ) (K := K ^ 2) (fun x => by
      have := E.sum_sq_mul_le p hp x
      have e1 : ∀ k, ∑ a, p k * (∑ c, E.U c k * G c a) * x a
          = p k * ∑ c, E.U c k * ∑ a, G c a * x a := fun k => by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      simp only [e1]
      simpa [Matrix.one_apply] using this) v
  simpa only [sum_one_smul] using h

end EigenData

/-! ### Integrals of pointwise bounds -/

section Integrals

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A pointwise bound `∑ᵢ Fᵢ ≤ c ∑ⱼ Gⱼ` between finite families of integrable functions gives
`∑ᵢ ∫ Fᵢ ≤ c ∑ⱼ ∫ Gⱼ`. -/
theorem sum_integral_le_of_ae {ι κ : Type*} [Fintype ι] [Fintype κ] {F : ι → Ω → ℝ}
    {F' : κ → Ω → ℝ} (hF : ∀ i, Integrable (F i) μ) (hF' : ∀ j, Integrable (F' j) μ) {c : ℝ}
    (h : ∀ᵐ ω ∂μ, ∑ i, F i ω ≤ c * ∑ j, F' j ω) :
    ∑ i, ∫ ω, F i ω ∂μ ≤ c * ∑ j, ∫ ω, F' j ω ∂μ := by
  rw [← integral_finsetSum _ fun i _ => hF i, ← integral_finsetSum _ fun j _ => hF' j,
    ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ => hF i)
    ((integrable_finsetSum _ fun j _ => hF' j).const_mul c) h

end Integrals

/-! ### The energies along the eigen-directions -/

namespace HVecLinearBase
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ}
  (D : HGridDrivers μ N H) {G : Matrix (Fin m) (Fin n) ℝ} (E : EigenData G) {β₁ β₂ : ℝ}
  (s : HVecPert D n m)

/-- The terminal defects along the eigen-directions: `∑ₖ E|ζ̂ₖ|² = E|ζ|²`. -/
theorem sum_integral_ζHat_sq :
    ∑ k, ∫ ω, (srcHat D E s k).ζ ω ^ 2 ∂μ = s.pζ := by
  have h1 : ∀ ω, ∑ k, (srcHat D E s k).ζ ω ^ 2 = ∑ c, (s.bwd c).ζ ω ^ 2 := fun ω =>
    E.sum_sq_Ut_mul fun c => (s.bwd c).ζ ω
  have hi : ∀ k, Integrable (fun ω => (srcHat D E s k).ζ ω ^ 2) μ := fun k =>
    (srcHat D E s k).memLp_ζ.integrable_sq
  have hi' : ∀ c, Integrable (fun ω => (s.bwd c).ζ ω ^ 2) μ := fun c =>
    (s.bwd c).memLp_ζ.integrable_sq
  rw [← integral_finsetSum _ fun k _ => hi k]
  simp only [h1]
  rw [integral_finsetSum _ fun c _ => hi' c]
  exact Finset.sum_congr rfl fun c _ => (norm_toLp_sq _).symm

variable {K : ℝ} (hK : ∀ k i, E.lam k * HLinearBase.P D (β₁ * E.lam k) β₂ i ^ 2 ≤ K ^ 2)
include hK

/-- The sources of the offsets along the eigen-directions:
`∑ₖ E|P⁽ᵏ⁾_{j+1} χ̂ₖ,ⱼ − φ̂ₖ,ⱼ|² ≤ 2 K² E|χⱼ|² + 2 E|φⱼ|²`. -/
theorem sum_integral_src_sq_le (j : Fin N) :
    ∑ k, ∫ ω, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω ^ 2 ∂μ
      ≤ 2 * K ^ 2 * s.pχ j + 2 * s.pφ j := by
  have hpt : ∀ ω, ∑ k, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω ^ 2
      ≤ 2 * K ^ 2 * ∑ a, (s.fwd a).χ j ω ^ 2 + 2 * ∑ c, (s.bwd c).φ j ω ^ 2 := fun ω => by
    have h1 := E.sum_sq_mul_le (fun k => HLinearBase.P D (β₁ * E.lam k) β₂ j.succ)
      (fun k => hK k j.succ) fun a => (s.fwd a).χ j ω
    have h2 := E.sum_sq_Ut_mul fun c => (s.bwd c).φ j ω
    have h3 : ∀ k, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω ^ 2
        ≤ 2 * (HLinearBase.P D (β₁ * E.lam k) β₂ j.succ
            * ∑ c, E.U c k * ∑ a, G c a * (s.fwd a).χ j ω) ^ 2
          + 2 * (∑ c, E.U c k * (s.bwd c).φ j ω) ^ 2 := fun k => by
      change (HLinearBase.P D (β₁ * E.lam k) β₂ j.succ
          * (∑ c, E.U c k * ∑ a, G c a * (s.fwd a).χ j ω)
          - ∑ c, E.U c k * (s.bwd c).φ j ω) ^ 2 ≤ _
      nlinarith [sq_nonneg (HLinearBase.P D (β₁ * E.lam k) β₂ j.succ
          * (∑ c, E.U c k * ∑ a, G c a * (s.fwd a).χ j ω)
          + ∑ c, E.U c k * (s.bwd c).φ j ω)]
    calc _ ≤ ∑ k, (2 * (HLinearBase.P D (β₁ * E.lam k) β₂ j.succ
            * ∑ c, E.U c k * ∑ a, G c a * (s.fwd a).χ j ω) ^ 2
          + 2 * (∑ c, E.U c k * (s.bwd c).φ j ω) ^ 2) := Finset.sum_le_sum fun k _ => h3 k
      _ = 2 * ∑ k, (HLinearBase.P D (β₁ * E.lam k) β₂ j.succ
            * ∑ c, E.U c k * ∑ a, G c a * (s.fwd a).χ j ω) ^ 2
          + 2 * ∑ k, (∑ c, E.U c k * (s.bwd c).φ j ω) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by rw [h2]; nlinarith
  have hi : ∀ k, Integrable
      (fun ω => HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω ^ 2) μ := fun k =>
    (HLinearBase.memLp_src D _ β₂ (srcHat D E s k) j).integrable_sq
  have hiχ : ∀ a, Integrable (fun ω => (s.fwd a).χ j ω ^ 2) μ := fun a =>
    ((s.fwd a).memLp_χ j).integrable_sq
  have hiφ : ∀ c, Integrable (fun ω => (s.bwd c).φ j ω ^ 2) μ := fun c =>
    ((s.bwd c).memLp_φ j).integrable_sq
  rw [← integral_finsetSum _ fun k _ => hi k]
  have hχ : s.pχ j = ∫ ω, ∑ a, (s.fwd a).χ j ω ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun a _ => hiχ a]
    exact Finset.sum_congr rfl fun a _ => norm_toLp_sq _
  have hφ : s.pφ j = ∫ ω, ∑ c, (s.bwd c).φ j ω ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun c _ => hiφ c]
    exact Finset.sum_congr rfl fun c _ => norm_toLp_sq _
  rw [hχ, hφ, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_finsetSum _ fun a _ => hiχ a).const_mul _)
      ((integrable_finsetSum _ fun c _ => hiφ c).const_mul _)]
  exact integral_mono (integrable_finsetSum _ fun k _ => hi k)
    (((integrable_finsetSum _ fun a _ => hiχ a).const_mul _).add
      ((integrable_finsetSum _ fun c _ => hiφ c).const_mul _)) hpt

/-- The integrand defects along the eigen-directions:
`∑ₖ (P⁽ᵏ⁾_{j+1})² E‖γ̂ₖ,ⱼ‖² ≤ K² ∑ₐ E‖γ_{a,j}‖²`. -/
theorem sum_P_sq_integral_γHat_le (j : Fin N) :
    ∑ k, HLinearBase.P D (β₁ * E.lam k) β₂ j.succ ^ 2
        * ∫ ω, ‖(srcHat D E s k).γ j ω‖ ^ 2 ∂μ
      ≤ K ^ 2 * s.pγ j := by
  have hpt : ∀ ω, ∑ k, HLinearBase.P D (β₁ * E.lam k) β₂ j.succ ^ 2
      * ‖(srcHat D E s k).γ j ω‖ ^ 2 ≤ K ^ 2 * ∑ a, ‖(s.fwd a).γ j ω‖ ^ 2 := fun ω =>
    E.sum_norm_sq_mul_le (fun k => HLinearBase.P D (β₁ * E.lam k) β₂ j.succ)
      (fun k => hK k j.succ) fun a => (s.fwd a).γ j ω
  have hi : ∀ k, Integrable (fun ω => HLinearBase.P D (β₁ * E.lam k) β₂ j.succ ^ 2
      * ‖(srcHat D E s k).γ j ω‖ ^ 2) μ := fun k =>
    (integrable_norm_sq_of_memLp ((srcHat D E s k).memLp_γ j)).const_mul _
  have hiγ : ∀ a, Integrable (fun ω => ‖(s.fwd a).γ j ω‖ ^ 2) μ := fun a =>
    integrable_norm_sq_of_memLp ((s.fwd a).memLp_γ j)
  have e : ∀ k, HLinearBase.P D (β₁ * E.lam k) β₂ j.succ ^ 2
      * ∫ ω, ‖(srcHat D E s k).γ j ω‖ ^ 2 ∂μ
      = ∫ ω, HLinearBase.P D (β₁ * E.lam k) β₂ j.succ ^ 2
        * ‖(srcHat D E s k).γ j ω‖ ^ 2 ∂μ := fun k => (integral_const_mul _ _).symm
  simp only [e]
  have := sum_integral_le_of_ae hi hiγ (c := K ^ 2) (Filter.Eventually.of_forall hpt)
  exact this

/-- **The offsets along the eigen-directions (bound (a))**:
`∑ₖ E|p⁽ᵏ⁾ᵢ|² ≤ 2 E|ζ|² + 2 N τ ∑ⱼ τ (2 K² E|χⱼ|² + 2 E|φⱼ|²)`. -/
theorem sum_integral_p_sq_le [IsProbabilityMeasure μ] (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (i : Fin (N + 1)) :
    ∑ k, ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 ∂μ
      ≤ 2 * s.pζ + 2 * ((N : ℝ) * D.τ) * ∑ j, D.τ * (2 * K ^ 2 * s.pχ j + 2 * s.pφ j) := by
  have hτ := D.τ_nonneg
  have hT : 0 ≤ (N : ℝ) * D.τ := mul_nonneg (Nat.cast_nonneg _) hτ
  have hk := fun k => HLinearBase.integral_p_sq_le D (srcHat D E s k)
    (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ i
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_integral_ζHat_sq]
  have hswap : ∑ k, ∑ j, D.τ * ∫ ω, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω ^ 2 ∂μ
      = ∑ j, D.τ * ∑ k, ∫ ω, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω ^ 2 ∂μ := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hswap]
  have hle : ∑ j, D.τ * ∑ k, ∫ ω, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω ^ 2 ∂μ
      ≤ ∑ j, D.τ * (2 * K ^ 2 * s.pχ j + 2 * s.pφ j) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (sum_integral_src_sq_le D E s hK j) hτ
  nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * ((N : ℝ) * D.τ))]

/-- **The martingale parts of the offsets along the eigen-directions (bound (b))**: for
`τ ≤ 1`, `∑ₖ ∑ᵢ (τ E‖Z̃ₖ,ᵢ‖² + E|Rₖ,ᵢ|²) ≤ E|ζ|² + ∑ᵢ τ ∑ₖ E|p⁽ᵏ⁾ᵢ|² + ∑ᵢ τ (2 K² E|χᵢ|² +
2 E|φᵢ|²)`. -/
theorem sum_kw_le [IsProbabilityMeasure μ] [CompleteSpace H] (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hτ1 : D.τ ≤ 1) :
    ∑ k, ∑ i, (D.τ * ∫ ω, ‖HLinearBase.Zp D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω‖ ^ 2 ∂μ
        + ∫ ω, HLinearBase.Rp D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 ∂μ)
      ≤ s.pζ + ∑ i : Fin N, D.τ
          * ∑ k, ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i.castSucc ω ^ 2 ∂μ
        + ∑ i, D.τ * (2 * K ^ 2 * s.pχ i + 2 * s.pφ i) := by
  have hτ := D.τ_nonneg
  have hk := fun k => HLinearBase.sum_kw_energy_le D (srcHat D E s k)
    (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ hτ1
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_integral_ζHat_sq]
  have hs1 : ∑ k, ∑ i : Fin N, D.τ
      * ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i.castSucc ω ^ 2 ∂μ
      = ∑ i : Fin N, D.τ
        * ∑ k, ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i.castSucc ω ^ 2 ∂μ := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hs2 : ∑ k, ∑ i, D.τ * ∫ ω, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 ∂μ
      = ∑ i, D.τ * ∑ k, ∫ ω, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 ∂μ := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hs1, hs2]
  have hle : ∑ i, D.τ * ∑ k, ∫ ω, HLinearBase.src D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 ∂μ
      ≤ ∑ i, D.τ * (2 * K ^ 2 * s.pχ i + 2 * s.pφ i) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (sum_integral_src_sq_le D E s hK i) hτ
  linarith

variable [IsProbabilityMeasure μ] [CompleteSpace H] {ξ₀ : Fin n → Ω → ℝ}
  (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
  (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))

/-- **The integrands (bound (c))**:
`∑_c E‖Z_{c,j}‖² ≤ 2 K² ∑ₐ E‖γ_{a,j}‖² + 2 ∑ₖ E‖Z̃ₖ,ⱼ‖²`. -/
theorem sum_Z_le (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (j : Fin N) :
    ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z j ω‖ ^ 2 ∂μ
      ≤ 2 * K ^ 2 * s.pγ j
        + 2 * ∑ k, ∫ ω, ‖HLinearBase.Zp D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω‖ ^ 2 ∂μ := by
  have hrot : ∑ c, ∫ ω, ‖((tuple D E β₁ β₂ s hξ hξm).bwd c).Z j ω‖ ^ 2 ∂μ
      ≤ 1 * ∑ k, ∫ ω, ‖HLinearBase.Z D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω‖ ^ 2 ∂μ :=
    sum_integral_le_of_ae
      (fun c => integrable_norm_sq_of_memLp (((tuple D E β₁ β₂ s hξ hξm).bwd c).memLp_Z j))
      (fun k => integrable_norm_sq_of_memLp (HLinearBase.memLp_Z D _ β₂ (srcHat D E s k) j))
      (Filter.Eventually.of_forall fun ω => by
        rw [one_mul]
        exact E.sum_norm_U_smul_sq_le
          fun k => HLinearBase.Z D (β₁ * E.lam k) β₂ (srcHat D E s k) j ω)
  have hk := fun k => HLinearBase.integral_norm_Z_sq_le D (srcHat D E s k)
    (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ j
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [Finset.sum_add_distrib] at hsum
  have hγ := sum_P_sq_integral_γHat_le D E s hK j
  have e1 : ∑ k, 2 * HLinearBase.P D (β₁ * E.lam k) β₂ j.succ ^ 2
      * ∫ ω, ‖(srcHat D E s k).γ j ω‖ ^ 2 ∂μ
      = 2 * ∑ k, HLinearBase.P D (β₁ * E.lam k) β₂ j.succ ^ 2
        * ∫ ω, ‖(srcHat D E s k).γ j ω‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, ← Finset.mul_sum] at hsum
  linarith

omit hK in
/-- **The orthogonal martingale**: `∑_c E|M_{c,N}|² = ∑ₖ ∑ᵢ E|Rₖ,ᵢ|²`. -/
theorem eM_eq :
    ∑ c, ∫ ω, ((tuple D E β₁ β₂ s hξ hξm).bwd c).M (Fin.last N) ω ^ 2 ∂μ
      = ∑ k, ∑ i, ∫ ω, HLinearBase.Rp D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 ∂μ := by
  have hi : ∀ c, Integrable
      (fun ω => ((tuple D E β₁ β₂ s hξ hξm).bwd c).M (Fin.last N) ω ^ 2) μ := fun c =>
    (((tuple D E β₁ β₂ s hξ hξm).bwd c).memLp_M _).integrable_sq
  have hi' : ∀ k, Integrable
      (fun ω => HLinearBase.M D (β₁ * E.lam k) β₂ (srcHat D E s k) (Fin.last N) ω ^ 2) μ :=
    fun k => (HLinearBase.memLp_M D _ β₂ (srcHat D E s k) _).integrable_sq
  have hpt : ∀ ω, ∑ c, ((tuple D E β₁ β₂ s hξ hξm).bwd c).M (Fin.last N) ω ^ 2
      = ∑ k, HLinearBase.M D (β₁ * E.lam k) β₂ (srcHat D E s k) (Fin.last N) ω ^ 2 := fun ω =>
    E.sum_sq_U_mul fun k => HLinearBase.M D (β₁ * E.lam k) β₂ (srcHat D E s k) (Fin.last N) ω
  rw [← integral_finsetSum _ fun c _ => hi c]
  simp only [hpt]
  rw [integral_finsetSum _ fun k _ => hi' k]
  exact Finset.sum_congr rfl fun k _ => HLinearBase.integral_M_last_sq D (srcHat D E s k)

omit hK in
/-- The scalar forward values along the eigen-directions are the rotated projected forward
values: `X̂ₖ = (Uᵀ G X)ₖ` almost everywhere at every node. -/
theorem sc_X_ae_eq (i : Fin (N + 1)) :
    ∀ᵐ ω ∂μ, ∀ k, (sc D E β₁ β₂ s hξ hξm k).X i ω
      = ∑ c, E.U c k * ∑ a, G c a * X D E β₁ β₂ s hξ hξm a i ω := by
  have h := ae_all_iff.mpr fun c => sum_G_X D E β₁ β₂ s hξ hξm c i
  filter_upwards [h] with ω hω k
  rw [Finset.sum_congr rfl fun c _ => by rw [hω c]]
  exact (E.sum_Ut_U (fun k' => (sc D E β₁ β₂ s hξ hξm k').X i ω) k).symm

/-- **The backward values through the forward values**:
`∑_c E|Y_{c,i}|² ≤ 2 K² E|Xᵢ|² + 2 ∑ₖ E|p⁽ᵏ⁾ᵢ|²`. -/
theorem eY_le (i : Fin (N + 1)) :
    ∑ c, ∫ ω, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i ω ^ 2 ∂μ
      ≤ 2 * K ^ 2 * ∑ a, ∫ ω, X D E β₁ β₂ s hξ hξm a i ω ^ 2 ∂μ
        + 2 * ∑ k, ∫ ω, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 ∂μ := by
  have hpt : ∀ᵐ ω ∂μ, ∑ c, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i ω ^ 2
      ≤ 2 * K ^ 2 * ∑ a, X D E β₁ β₂ s hξ hξm a i ω ^ 2
        + 2 * ∑ k, HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 := by
    filter_upwards [sc_X_ae_eq D E s (β₁ := β₁) (β₂ := β₂) hξ hξm i] with ω hω
    have hrot : ∑ c, ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i ω ^ 2
        = ∑ k, (sc D E β₁ β₂ s hξ hξm k).Y i ω ^ 2 :=
      E.sum_sq_U_mul fun k => (sc D E β₁ β₂ s hξ hξm k).Y i ω
    have hY : ∀ k, (sc D E β₁ β₂ s hξ hξm k).Y i ω
        = HLinearBase.P D (β₁ * E.lam k) β₂ i
            * ∑ c, E.U c k * ∑ a, G c a * X D E β₁ β₂ s hξ hξm a i ω
          + HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω := fun k => by
      rw [← hω k]
      rfl
    have hB := E.sum_sq_mul_le (fun k => HLinearBase.P D (β₁ * E.lam k) β₂ i)
      (fun k => hK k i) fun a => X D E β₁ β₂ s hξ hξm a i ω
    rw [hrot]
    simp only [hY]
    have h2 : ∀ k, (HLinearBase.P D (β₁ * E.lam k) β₂ i
          * ∑ c, E.U c k * ∑ a, G c a * X D E β₁ β₂ s hξ hξm a i ω
        + HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω) ^ 2
        ≤ 2 * (HLinearBase.P D (β₁ * E.lam k) β₂ i
          * ∑ c, E.U c k * ∑ a, G c a * X D E β₁ β₂ s hξ hξm a i ω) ^ 2
          + 2 * HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2 := fun k => by
      nlinarith [sq_nonneg (HLinearBase.P D (β₁ * E.lam k) β₂ i
          * ∑ c, E.U c k * ∑ a, G c a * X D E β₁ β₂ s hξ hξm a i ω
        - HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω)]
    refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hiY : ∀ c, Integrable (fun ω => ((tuple D E β₁ β₂ s hξ hξm).bwd c).Y i ω ^ 2) μ :=
    fun c => (((tuple D E β₁ β₂ s hξ hξm).bwd c).memLp_Y i).integrable_sq
  have hiX : ∀ a, Integrable (fun ω => X D E β₁ β₂ s hξ hξm a i ω ^ 2) μ := fun a =>
    (memLp_X D E β₁ β₂ s hξ hξm a i).integrable_sq
  have hip : ∀ k, Integrable
      (fun ω => HLinearBase.p D (β₁ * E.lam k) β₂ (srcHat D E s k) i ω ^ 2) μ := fun k =>
    (HLinearBase.memLp_p D _ β₂ (srcHat D E s k) i).integrable_sq
  rw [← integral_finsetSum _ fun c _ => hiY c, ← integral_finsetSum _ fun a _ => hiX a,
    ← integral_finsetSum _ fun k _ => hip k, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_finsetSum _ fun a _ => hiX a).const_mul _)
      ((integrable_finsetSum _ fun k _ => hip k).const_mul _)]
  exact integral_mono_ae (integrable_finsetSum _ fun c _ => hiY c)
    (((integrable_finsetSum _ fun a _ => hiX a).const_mul _).add
      ((integrable_finsetSum _ fun k _ => hip k).const_mul _)) hpt

end HVecLinearBase

end APosteriori.CoupledFBSDEJ
