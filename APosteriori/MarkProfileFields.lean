/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MarkProfileFeedback
import APosteriori.IntegrandEffectivity

/-!
# The evaluated fields of the scalar benchmark with a mark profile

The linear benchmark of the a-posteriori paper at `n = m = 1`, `G = 1`, over a mark measure `ν`,
with a jump floor `h₀ = h χ` given by a mark profile `χ`. Its jump coefficient read along an exact
discrete solution is `hᵢ = h₀ − β₁ Uᵢ`. With `A` the scalar Riccati recursion, the jump integrand
is `Uᵢ = uᵢ χ` with `uᵢ = A_{i+1} h / (1 + β₁ A_{i+1})` (`HVecTuple.scalarBench_profile`), so the
evaluated jump coefficient is `hᵢ = γᵢ χ` with `γᵢ = h / (1 + β₁ A_{i+1})`.

## Main statements

* `HVecTuple.snd_s_eq_of_benchCoeffs_one` — the jump coefficient along an exact solution of the
  benchmark with `G = 1` is `h₀ − β₁ Uᵢ`, coordinatewise.
* `HVecTuple.scalarBench_fields` — `hᵢ = γᵢ χ` and `Uᵢ = uᵢ χ`, `ν`-almost everywhere.
-/

open MeasureTheory Filter

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {abar cbar Gbar β₁ β₂ h T : ℝ} {A : Fin (N + 1) → ℝ} {χ : E → ℝ}

namespace HVecTuple
open MVFBSDEJ APosteriori

/-- **The jump coefficient of the benchmark with `G = 1`** read along a tuple following it is
`h₀ − β₁ Uᵢ` on every coordinate: `(hᵢ)_a = (h₀)_a − β₁ (Uᵢ)_a` in `L²(ν)`. -/
theorem snd_s_eq_of_benchCoeffs_one {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
    {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {Θ : HVecTuple D n n}
    (hf : Θ.Follows (benchCoeffs ν (1 : Matrix (Fin n) (Fin n) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (i : Fin N) (a : Fin n) (ω : Ω) :
    ((Θ.fwd a).s i ω).snd = lpCoord ν a h₀ - β₁ • ((Θ.bwd a).Z i ω).snd := by
  rw [hf.s i a, snd_Z_eq]
  simp only [evalS, integrandCoordEquiv_apply, WithLp.toLp_snd, benchCoeffs, adjoint_GU_one,
    ContinuousLinearMap.id_apply, map_sub, map_smul]
  rfl

/-- **The evaluated fields of the scalar benchmark with a mark profile.** For `β₁, β₂ ≥ 0`, `A` the
scalar Riccati recursion and a jump floor equal to `h χ` almost everywhere, every exact discrete
solution of the linear benchmark at `G = 1` has, almost surely, for `ν`-almost every `e`, the
evaluated jump coefficient `hᵢ(e) = h χ(e) / (1 + β₁ A_{i+1})` and the jump integrand
`Uᵢ(e) = A_{i+1} h χ(e) / (1 + β₁ A_{i+1})`. -/
theorem scalarBench_fields {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)}
    {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {Θ : HVecTuple D 1 1} (hτ : 0 ≤ D.τ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ * β₂) / (1 + D.τ * β₁ * A i.succ))
    (hh : ∀ᵐ e ∂ν, h₀ e 0 = h * χ e) (hs : Θ.IsScheme)
    (hf : Θ.Follows (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) T)
    (i : Fin N) :
    ∀ᵐ ω ∂μ, ∀ᵐ e ∂ν, ((Θ.fwd 0).s i ω).snd e = h / (1 + β₁ * A i.succ) * χ e
      ∧ ((Θ.bwd 0).Z i ω).snd e = A i.succ * h / (1 + β₁ * A i.succ) * χ e := by
  have hA := fullRic_nonneg hτ hβ₁ hβ₂ hlast hrec i.succ
  have hne : 1 + β₁ * A i.succ ≠ 0 := by
    have := mul_nonneg hβ₁ hA
    linarith
  filter_upwards [(scalarBench_profile hτ hβ₁ hβ₂ hlast hrec hh hs hf).2 i] with ω hω
  filter_upwards [hω, hh, coeFn_lpCoord (0 : Fin 1) h₀,
    Lp.coeFn_sub (lpCoord ν 0 h₀) (β₁ • ((Θ.bwd 0).Z i ω).snd),
    Lp.coeFn_smul β₁ ((Θ.bwd 0).Z i ω).snd] with e hU h0 hc hsub hsm
  refine ⟨?_, hU⟩
  rw [snd_s_eq_of_benchCoeffs_one hf i 0 ω, hsub, Pi.sub_apply, hsm, Pi.smul_apply, hc, h0, hU,
    smul_eq_mul]
  field_simp
  ring

end HVecTuple

end APosteriori.CoupledFBSDEJ
