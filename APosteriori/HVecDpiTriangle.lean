/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare

/-!
# Triangle and symmetry relations for the true discrete error of bare candidates

The true discrete error `Dπ(Θ, Θ')` of Definition 3.10 between two bare candidates over the same
grid drivers is a symmetric squared pseudo-distance in each of its four slots: the largest
squared `L²` distance of the forward states, the largest squared `L²` distance of the backward
states, the weighted squared `L²` distance of the integrands and the terminal squared `L²` distance
of the orthogonal martingales. Every slot obeys `‖a − c‖² ≤ 2‖a − b‖² + 2‖b − c‖²`, so

`Dπ(Θ, Θ'') ≤ 2 Dπ(Θ, Θ') + 2 Dπ(Θ', Θ'')`   and   `Dπ(Θ, Θ') = Dπ(Θ', Θ)`.

## Main statements

* `APosteriori.CoupledFBSDEJ.HVecCand.integral_norm_sub_sq_le_two` — the elementary bound for
  square-integrable random vectors.
* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi_nonneg` — `Dπ` is nonnegative.
* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi_comm` — `Dπ` is symmetric.
* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi_le_two_mul` — the triangle inequality for `Dπ`.
-/

open MeasureTheory

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
  {D : HGridDrivers μ N H} {n m : ℕ}

namespace HVecCand
open MVFBSDEJ APosteriori

omit [InnerProductSpace ℝ H] in
/-- For square-integrable `f, g, k`, `𝔼‖f − k‖² ≤ 2 𝔼‖f − g‖² + 2 𝔼‖g − k‖²`. -/
theorem integral_norm_sub_sq_le_two {F : Type*} [NormedAddCommGroup F] {f g k : Ω → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hk : MemLp k 2 μ) :
    ∫ ω, ‖f ω - k ω‖ ^ 2 ∂μ
      ≤ 2 * ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖g ω - k ω‖ ^ 2 ∂μ := by
  have h1 : Integrable (fun ω => ‖f ω - g ω‖ ^ 2) μ :=
    (hf.sub hg).integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun ω => ‖g ω - k ω‖ ^ 2) μ :=
    (hg.sub hk).integrable_norm_pow two_ne_zero
  have h3 : Integrable (fun ω => ‖f ω - k ω‖ ^ 2) μ :=
    (hf.sub hk).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2)
    (h2.const_mul 2)]
  refine integral_mono h3 ((h1.const_mul 2).add (h2.const_mul 2)) fun ω => ?_
  have ht : ‖f ω - k ω‖ ≤ ‖f ω - g ω‖ + ‖g ω - k ω‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  nlinarith [norm_nonneg (f ω - g ω), norm_nonneg (g ω - k ω), norm_nonneg (f ω - k ω),
    sq_nonneg (‖f ω - g ω‖ - ‖g ω - k ω‖)]

omit [InnerProductSpace ℝ H] in
/-- For square-integrable real `f, g, k`, `𝔼(f − k)² ≤ 2 𝔼(f − g)² + 2 𝔼(g − k)²`. -/
theorem integral_sub_sq_le_two {f g k : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hk : MemLp k 2 μ) :
    ∫ ω, (f ω - k ω) ^ 2 ∂μ ≤ 2 * ∫ ω, (f ω - g ω) ^ 2 ∂μ + 2 * ∫ ω, (g ω - k ω) ^ 2 ∂μ := by
  have e : ∀ a b : Ω → ℝ, (fun ω => (a ω - b ω) ^ 2) = fun ω => ‖a ω - b ω‖ ^ 2 :=
    fun a b => funext fun ω => (sq_abs _).symm
  rw [e f k, e f g, e g k]
  exact integral_norm_sub_sq_le_two hf hg hk

omit [InnerProductSpace ℝ H] in
/-- The maximum over the nodes of a sum of second moments of differences of families obeys the
triangle bound. -/
theorem sup'_sum_integral_sub_sq_le_two {ι : Type*} [Fintype ι] {f g k : ι → Fin (N + 1) → Ω → ℝ}
    (hf : ∀ a i, MemLp (f a i) 2 μ) (hg : ∀ a i, MemLp (g a i) 2 μ)
    (hk : ∀ a i, MemLp (k a i) 2 μ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ a, ∫ ω, (f a i ω - k a i ω) ^ 2 ∂μ)
      ≤ 2 * Finset.univ.sup' Finset.univ_nonempty
          (fun i => ∑ a, ∫ ω, (f a i ω - g a i ω) ^ 2 ∂μ)
        + 2 * Finset.univ.sup' Finset.univ_nonempty
          (fun i => ∑ a, ∫ ω, (g a i ω - k a i ω) ^ 2 ∂μ) := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  have h1 := Finset.le_sup' (fun i => ∑ a, ∫ ω, (f a i ω - g a i ω) ^ 2 ∂μ) (Finset.mem_univ i)
  have h2 := Finset.le_sup' (fun i => ∑ a, ∫ ω, (g a i ω - k a i ω) ^ 2 ∂μ) (Finset.mem_univ i)
  have h3 : ∑ a, ∫ ω, (f a i ω - k a i ω) ^ 2 ∂μ
      ≤ 2 * ∑ a, ∫ ω, (f a i ω - g a i ω) ^ 2 ∂μ + 2 * ∑ a, ∫ ω, (g a i ω - k a i ω) ^ 2 ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => integral_sub_sq_le_two (hf a i) (hg a i) (hk a i)
  linarith

/-- `Dπ` is nonnegative. -/
theorem Dpi_nonneg (Θ Θ' : HVecCand D n m) : 0 ≤ Θ.Dpi Θ' := by
  have hX := Finset.le_sup' (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂μ)
    (Finset.mem_univ 0)
  have hY := Finset.le_sup' (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂μ)
    (Finset.mem_univ 0)
  have hX0 : 0 ≤ ∑ a, ∫ ω, (Θ.X a 0 ω - Θ'.X a 0 ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _
  have hY0 : 0 ≤ ∑ c, ∫ ω, (Θ.Y c 0 ω - Θ'.Y c 0 ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _
  have hZ : 0 ≤ ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun i _ => mul_nonneg D.τ_nonneg
      (Finset.sum_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _)
  have hM : 0 ≤ ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _
  unfold Dpi
  linarith

/-- **`Dπ` is symmetric**: `Dπ(Θ, Θ') = Dπ(Θ', Θ)`. -/
theorem Dpi_comm (Θ Θ' : HVecCand D n m) : Θ.Dpi Θ' = Θ'.Dpi Θ := by
  have hX : ∀ (a : Fin n) (k : Fin (N + 1)), ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂μ
      = ∫ ω, (Θ'.X a k ω - Θ.X a k ω) ^ 2 ∂μ := fun a k =>
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  have hY : ∀ (c : Fin m) (k : Fin (N + 1)), ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂μ
      = ∫ ω, (Θ'.Y c k ω - Θ.Y c k ω) ^ 2 ∂μ := fun c k =>
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  have hZ : ∀ (c : Fin m) (i : Fin N), ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂μ
      = ∫ ω, ‖Θ'.Z c i ω - Θ.Z c i ω‖ ^ 2 ∂μ := fun c i =>
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp only
      rw [norm_sub_rev])
  have hM : ∀ c : Fin m, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ
      = ∫ ω, (Θ'.M c (Fin.last N) ω - Θ.M c (Fin.last N) ω) ^ 2 ∂μ := fun c =>
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  simp only [Dpi, hX, hY, hZ, hM]

/-- **The triangle inequality for `Dπ`**: `Dπ(Θ, Θ'') ≤ 2 Dπ(Θ, Θ') + 2 Dπ(Θ', Θ'')`. -/
theorem Dpi_le_two_mul (Θ Θ' Θ'' : HVecCand D n m) :
    Θ.Dpi Θ'' ≤ 2 * Θ.Dpi Θ' + 2 * Θ'.Dpi Θ'' := by
  have hX := sup'_sum_integral_sub_sq_le_two Θ.memLp_X Θ'.memLp_X Θ''.memLp_X
  have hY := sup'_sum_integral_sub_sq_le_two Θ.memLp_Y Θ'.memLp_Y Θ''.memLp_Y
  have hZ : ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ''.Z c i ω‖ ^ 2 ∂μ
      ≤ 2 * ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂μ
        + 2 * ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ'.Z c i ω - Θ''.Z c i ω‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs : ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ''.Z c i ω‖ ^ 2 ∂μ
        ≤ 2 * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂μ
          + 2 * ∑ c, ∫ ω, ‖Θ'.Z c i ω - Θ''.Z c i ω‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ =>
        integral_norm_sub_sq_le_two (Θ.memLp_Z c i) (Θ'.memLp_Z c i) (Θ''.memLp_Z c i)
    nlinarith [D.τ_nonneg]
  have hM : ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ''.M c (Fin.last N) ω) ^ 2 ∂μ
      ≤ 2 * ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ
        + 2 * ∑ c, ∫ ω, (Θ'.M c (Fin.last N) ω - Θ''.M c (Fin.last N) ω) ^ 2 ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => integral_sub_sq_le_two (Θ.memLp_M c _)
      (Θ'.memLp_M c _) (Θ''.memLp_M c _)
  unfold Dpi
  linarith

end HVecCand

end APosteriori.CoupledFBSDEJ
