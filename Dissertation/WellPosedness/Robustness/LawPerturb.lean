/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.WellPosedness.Robustness.Perturb
import Dissertation.WellPosedness.Robustness.Margin
import Dissertation.WellPosedness.Robustness.CouplingNorm
import Dissertation.WellPosedness.System.DiagonalLipschitzH

/-!
# The pointwise pairing bound behind (3.4) for law-Lipschitz perturbations

The second half of Corollary 3.6 of the well-posedness paper takes perturbations Lipschitz in the
law, (3.5): `|δp_b| + |δp_σ|_F + ‖δp_h‖_{L²(ν)} + |δp_f| ≤ L_p W₂(μ, μ')` with `L_p ≥ 0`. Write
`R = (|δX|² + |δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)})^{1/2}`, which bounds each channel difference. By
Cauchy–Schwarz in each pairing, the bounds of `G` and `Gᵀ` on the three channels by `‖G‖`, and
`2 W R ≤ W² + R²`, the interior pairing of coefficient differences summing to at most `L_p W` is
at most

`‖G‖ (|δp_b| + |δp_σ|_F + ‖δp_h‖ + |δp_f|) R ≤ ‖G‖ L_p W R ≤ ‖G‖ L_p (W² + R²) / 2`

in absolute value, with `‖G‖` the operator norm of `GX G`.

## Main statements

* `norm_channels_le_norm_toL2` — each channel of a tuple has norm at most its Hilbert norm.
* `abs_interiorPairing_diagDiff_le` — the pointwise bound on the interior pairing.
-/

open MeasureTheory Filter Dissertation.Law
open scoped ENNReal

namespace Dissertation.WellPosedness.System

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- Each channel of a tuple has norm at most the Hilbert norm `R` of the tuple:
`‖x‖, ‖y‖, ‖z‖, ‖u‖ ≤ (‖x‖² + ‖y‖² + ‖z‖² + ‖u‖²)^{1/2}`. -/
theorem norm_channels_le_norm_toL2 (θ : TupleH ν n m d) :
    ‖θ.1‖ ≤ ‖toL2 θ‖ ∧ ‖θ.2.1‖ ≤ ‖toL2 θ‖ ∧ ‖θ.2.2.1‖ ≤ ‖toL2 θ‖ ∧ ‖θ.2.2.2‖ ≤ ‖toL2 θ‖ := by
  have h := norm_toL2_sq θ
  unfold channelSq at h
  have h1 := sq_nonneg ‖θ.1‖
  have h2 := sq_nonneg ‖θ.2.1‖
  have h3 := sq_nonneg ‖θ.2.2.1‖
  have h4 := sq_nonneg ‖θ.2.2.2‖
  have key : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ ‖toL2 θ‖ ^ 2 → a ≤ ‖toL2 θ‖ := fun a ha hle =>
    (pow_le_pow_iff_left₀ ha (norm_nonneg _) two_ne_zero).mp hle
  exact ⟨key _ (norm_nonneg _) (by linarith), key _ (norm_nonneg _) (by linarith),
    key _ (norm_nonneg _) (by linarith), key _ (norm_nonneg _) (by linarith)⟩

/-- **The pointwise bound behind (3.4)**: if the four coefficient differences sum to at most
`L_p W` with `L_p ≥ 0`, the interior pairing is at most `‖G‖ L_p (W² + R²) / 2` in absolute
value, with `R² = |δX|² + |δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)}`. -/
theorem abs_interiorPairing_diagDiff_le (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
    (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) {Lₚ W : ℝ} (hLp : 0 ≤ Lₚ)
    (h : ‖C.b t θ μ - C.b t θ' μ'‖ + ‖C.σ t θ μ - C.σ t θ' μ'‖ + ‖C.h t θ μ - C.h t θ' μ'‖
      + ‖C.f t θ μ - C.f t θ' μ'‖ ≤ Lₚ * W) :
    |interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' μ μ')|
      ≤ ‖GX G‖ * Lₚ * (W ^ 2 + channelSq (θ - θ')) / 2 := by
  have hCS := abs_interiorPairing_le G ν (diagDiff C t θ θ' μ μ')
  obtain ⟨hX, hY, hZ, hU⟩ := norm_channels_le_norm_toL2 (θ - θ')
  set R := ‖toL2 (θ - θ')‖ with hR
  have hRsq : R ^ 2 = channelSq (θ - θ') := norm_toL2_sq _
  simp only [diagDiff] at hCS
  have hR0 : 0 ≤ R := norm_nonneg _
  have hsum : ‖C.b t θ μ - C.b t θ' μ'‖ * ‖θ.2.1 - θ'.2.1‖
        + ‖C.σ t θ μ - C.σ t θ' μ'‖ * ‖θ.2.2.1 - θ'.2.2.1‖
        + ‖C.f t θ μ - C.f t θ' μ'‖ * ‖θ.1 - θ'.1‖
        + ‖C.h t θ μ - C.h t θ' μ'‖ * ‖θ.2.2.2 - θ'.2.2.2‖
      ≤ Lₚ * W * R := by
    calc _ ≤ ‖C.b t θ μ - C.b t θ' μ'‖ * R + ‖C.σ t θ μ - C.σ t θ' μ'‖ * R
          + ‖C.f t θ μ - C.f t θ' μ'‖ * R + ‖C.h t θ μ - C.h t θ' μ'‖ * R := by
          gcongr
          exacts [hY, hZ, hX, hU]
      _ = (‖C.b t θ μ - C.b t θ' μ'‖ + ‖C.σ t θ μ - C.σ t θ' μ'‖
          + ‖C.h t θ μ - C.h t θ' μ'‖ + ‖C.f t θ μ - C.f t θ' μ'‖) * R := by ring
      _ ≤ Lₚ * W * R := mul_le_mul_of_nonneg_right h hR0
  have hWR : W * R ≤ (W ^ 2 + R ^ 2) / 2 := by nlinarith [sq_nonneg (W - R)]
  have hG := norm_nonneg (GX G)
  calc _ ≤ ‖GX G‖ * (Lₚ * W * R) := hCS.trans (mul_le_mul_of_nonneg_left hsum hG)
    _ = ‖GX G‖ * Lₚ * (W * R) := by ring
    _ ≤ ‖GX G‖ * Lₚ * ((W ^ 2 + R ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hWR (mul_nonneg hG hLp)
    _ = _ := by rw [hRsq]; ring

end Dissertation.WellPosedness.System
