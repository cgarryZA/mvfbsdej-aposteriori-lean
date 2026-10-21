/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.InventoryReference

/-!
# The jump integrand of the inventory benchmark is nonzero

On the uniform grid of step `τ > 0`, the backward Riccati recursion of the inventory benchmark,
`P_N = Q_T`, `Pᵢ = ((1 − κτ) P_{i+1} + τ Q) / (1 + κτ + τ P_{i+1} / R)`, stays positive when
`Q_T > 0`, `1 + κτ > 0` and either `κτ < 1`, or `κτ ≤ 1` and `Q > 0`. The jump integrand of every
exact discrete solution is `Uᵢ = P_{i+1} h₀`, coordinate by coordinate, so for a jump floor
`h₀ ≠ 0` in `L²(ν; ℝⁿ)` it is almost surely nonzero at every step, with
`∑_c E‖U_{c,i}‖²_{L²(ν)} = P_{i+1}² ‖h₀‖² > 0`.

## Main statements

* `invRic_pos_of_mesh` — positivity of the backward recursion.
* `HVecTuple.snd_Z_ae_eq_inventory` — `U_{c,i} = P_{i+1} (h₀)_c` in `L²(ν)`, almost surely.
* `HVecTuple.jump_ne_zero_inventory` — the jump integrand is nonzero at every step.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    APosteriori

namespace APosteriori
open MVFBSDEJ APosteriori

/-- **The backward Riccati recursion of the inventory benchmark stays positive** when `q_T > 0`,
`q ≥ 0`, `τ > 0`, `1 + k τ > 0` and either `k τ < 1`, or `k τ ≤ 1` and `q > 0`. -/
theorem invRic_pos_of_mesh {k R q qT τ : ℝ} {N : ℕ} (hR : 0 < R) (hq : 0 ≤ q) (hqT : 0 < qT)
    (hk : 0 < 1 + k * τ) (hτ : 0 < τ) (hkτ : k * τ < 1 ∨ (k * τ ≤ 1 ∧ 0 < q))
    (i : Fin (N + 1)) : 0 < invRic k R q qT τ N i := by
  induction i using Fin.reverseInduction with
  | last => rw [invRic_last]; exact hqT
  | cast i ih =>
    rw [invRic_castSucc]
    have hden : 0 < 1 + k * τ + τ * invRic k R q qT τ N i.succ / R := by
      have h2 : 0 < τ * invRic k R q qT τ N i.succ / R := by positivity
      linarith
    refine div_pos ?_ hden
    rcases hkτ with h | ⟨h, hq'⟩
    · have h1 : 0 < (1 - k * τ) * invRic k R q qT τ N i.succ := mul_pos (by linarith) ih
      have h2 : 0 ≤ τ * q := mul_nonneg hτ.le hq
      linarith
    · have h1 : 0 ≤ (1 - k * τ) * invRic k R q qT τ N i.succ := mul_nonneg (by linarith) ih.le
      have h2 : 0 < τ * q := mul_pos hτ hq'
      linarith

end APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {κ abar R Q Qbar QT QbarT : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {T : ℝ} {Θ : HVecTuple D n n}

/-- **The jump integrand of the inventory benchmark**: under the hypotheses of
`Yc_ae_eq_inventory`, almost surely `U_{c,i} = P_{i+1} (h₀)_c` in `L²(ν)`. -/
theorem snd_Z_ae_eq_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQT : 0 ≤ QT)
    (hκ : 0 < 1 + κ * D.τ) (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (i : Fin N)
    (c : Fin n) :
    ∀ᵐ ω ∂μ, ((Θ.bwd c).Z i ω).snd = invRic κ R Q QT D.τ N i.succ • lpCoord ν c h₀ := by
  filter_upwards [Z_ae_eq_inventory hR hQ hQT hκ hs hf i c] with ω hω
  rw [hω, WithLp.smul_snd, integrandCoordEquiv_apply, toLp_snd]
  rfl

/-- **The jump integrand of the inventory benchmark is nonzero at every step**: under the
hypotheses of `Yc_ae_eq_inventory` with `Q_T > 0`, a step `τ > 0` with `κτ < 1`, or `κτ ≤ 1` and
`Q > 0`, and a jump floor `h₀ ≠ 0`, at every step `i` the jump integrand
`(U_{c,i})_c ∈ L²(ν; ℝⁿ)` is almost surely nonzero and `∑_c E‖U_{c,i}‖²_{L²(ν)} > 0`. -/
theorem jump_ne_zero_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQT : 0 < QT)
    (hκ : 0 < 1 + κ * D.τ) (hτ : 0 < D.τ)
    (hmesh : κ * D.τ < 1 ∨ (κ * D.τ ≤ 1 ∧ 0 < Q)) (hh : h₀ ≠ 0) (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (i : Fin N) :
    (∀ᵐ ω ∂μ, ∃ c, ((Θ.bwd c).Z i ω).snd ≠ 0)
      ∧ 0 < ∑ c, ∫ ω, ‖((Θ.bwd c).Z i ω).snd‖ ^ 2 ∂μ := by
  set p := invRic κ R Q QT D.τ N i.succ with hp_def
  have hp : 0 < p := invRic_pos_of_mesh hR hQ hQT hκ hτ hmesh _
  have hU := fun c => snd_Z_ae_eq_inventory hR hQ hQT.le hκ hs hf i c
  have hsum : ∑ c, ‖p • lpCoord ν c h₀‖ ^ 2 = p ^ 2 * ‖h₀‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_lpCoord_sq h₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hpos : 0 < p ^ 2 * ‖h₀‖ ^ 2 := by
    have : 0 < ‖h₀‖ := norm_pos_iff.mpr hh
    positivity
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hU] with ω hω
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    have h0 : ∑ c, ‖p • lpCoord ν c h₀‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [← hω c, hcon c, norm_zero, sq, mul_zero]
    linarith
  · have hint : ∀ c, ∫ ω, ‖((Θ.bwd c).Z i ω).snd‖ ^ 2 ∂μ = ‖p • lpCoord ν c h₀‖ ^ 2 := by
      intro c
      rw [integral_congr_ae ((hU c).mono fun ω h => by
        rw [h])]
      simp [hp_def]
    rw [Finset.sum_congr rfl fun c _ => hint c, hsum]
    exact hpos

end HVecTuple

end APosteriori.CoupledFBSDEJ
