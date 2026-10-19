/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.ScalarRiccatiMat
import Dissertation.Aposteriori.BenchmarkDiscreteFeedback
import Dissertation.Aposteriori.MModeAffine
import Dissertation.Aposteriori.FullTupleReference

/-!
# The scalar linear benchmark with a mark profile

The linear benchmark of the a-posteriori paper at `n = m = 1`, `G = 1`, over a mark measure `ν`,
with a jump floor `h₀ = h χ` given by a mark profile `χ`. With `A` the scalar Riccati recursion
`A_N = 1`, `Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})`, every exact discrete solution has
`Yᵢ = Aᵢ Xᵢ + pᵢ` for deterministic `pᵢ`, and the jump integrand is
`Uᵢ(e) = A_{i+1} h χ(e) / (1 + β₁ A_{i+1})` for `ν`-almost every mark. This is the scalar form
of the matrix Riccati recursion and the explicit feedback at `Pᵢ = Aᵢ • 1`.

## Main statements

* `HVecTuple.scalarBench_profile` — the affine relation and the jump integrand.
-/

open MeasureTheory Filter

namespace Dissertation.CoupledFBSDEJ

open Dissertation.Aposteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {abar cbar Gbar β₁ β₂ h T : ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {A : Fin (N + 1) → ℝ} {χ : E → ℝ}

namespace HVecTuple

variable {Θ : HVecTuple D 1 1}

/-- **The scalar linear benchmark with a mark profile.** For `β₁, β₂ ≥ 0`, `A` the scalar Riccati
recursion and a jump floor equal to `h χ` almost everywhere, every exact discrete solution of the
linear benchmark at `G = 1` has `Yₖ = Aₖ Xₖ + pₖ` almost surely for some `pₖ ∈ ℝ`, and, almost
surely, `Uᵢ(e) = A_{i+1} h χ(e) / (1 + β₁ A_{i+1})` for `ν`-almost every `e`. -/
theorem scalarBench_profile (hτ : 0 ≤ D.τ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ * β₂) / (1 + D.τ * β₁ * A i.succ))
    (hh : ∀ᵐ e ∂ν, h₀ e 0 = h * χ e) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T) :
    (∀ k, ∃ p : ℝ, (Θ.bwd 0).Y k =ᵐ[μ] fun ω => A k * (Θ.fwd 0).X k ω + p)
    ∧ ∀ i : Fin N, ∀ᵐ ω ∂μ, ∀ᵐ e ∂ν,
      ((Θ.bwd 0).Z i ω).snd e = A i.succ * h / (1 + β₁ * A i.succ) * χ e := by
  have hA : ∀ k, 0 ≤ A k := fullRic_nonneg hτ hβ₁ hβ₂ hlast hrec
  set Pr : Fin (N + 1) → Matrix (Fin 1) (Fin 1) ℝ := fun k => A k • 1 with hPr
  have hl : Pr (Fin.last N) = 1 := by
    simp only [hPr, hlast, one_smul]
  have hc : ∀ i : Fin N, Pr i.castSucc = (1 + (β₁ * D.τ) • (Pr i.succ
      * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose))⁻¹ * (Pr i.succ + (β₂ * D.τ) • 1) := fun i => by
    have hne : 1 + β₁ * D.τ * A i.succ ≠ 0 := by
      have := mul_nonneg (mul_nonneg hβ₁ hτ) (hA i.succ)
      linarith
    simp only [hPr]
    rw [riccati_step_scalar hne, hrec i, mul_comm D.τ β₂, mul_comm D.τ β₁]
  have hPrEq : Pr = riccatiMat 1 β₁ β₂ D.τ N := HLinearBase.eq_riccatiMat_of_rec hl hc
  refine ⟨fun k => ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := exists_Y_ae_eq_riccatiMat_of_benchCoeffs hβ₁ hβ₂ hs hf k
    refine ⟨p 0, ?_⟩
    filter_upwards [hp 0] with ω hω
    rw [hω, ← hPrEq]
    simp [hPr]
  · have hne : 1 + β₁ * A i.succ ≠ 0 := by
      have := mul_nonneg hβ₁ (hA i.succ)
      linarith
    filter_upwards [feedback_explicit_of_benchCoeffs hβ₁ hβ₂ hs hf i] with ω hω
    filter_upwards [hω.2, hh] with e he hhe
    have h0 := congrFun he 0
    rw [← hPrEq] at h0
    simp only [hPr] at h0
    rw [inv_one_add_smul_scalar_mul hne] at h0
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h0
    rw [h0]
    change (1 + β₁ * A i.succ)⁻¹ * (A i.succ * h₀ e 0) = _
    rw [hhe]
    field_simp

end HVecTuple

end Dissertation.CoupledFBSDEJ
