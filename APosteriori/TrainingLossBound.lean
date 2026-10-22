/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecDefect
/-!
# The plug-in estimator of a forward-simulated candidate

§6.2.1 of the a-posteriori paper. Let the drivers of the discrete scheme carry integrands in
`ℝᵈ ⊕₂ L²(ν)`, let `C = (b, σ, h, f, g)` be coefficients on the tuple space, and let `Θ` be a bare
candidate with the states `X, Y`, the integrands `(Z, U)` and the martingale `M`. For a law flow
`ϱ = (ϱᵢ)_{i<N} ⊂ P₂(H)` and a terminal law `ρ ∈ P₂(ℝⁿ)`, the training laws, the plug-in
estimator `Eπ^plug(ϱ)` reads every interior coefficient at `ϱᵢ` and the terminal datum at `ρ`.

A forward-simulated candidate, `X₀ = ξ₀` and
`X_{i+1} = Xᵢ + b(tᵢ, Θᵢ, ϱᵢ) τ + Iᵢ (σ, h)(tᵢ, Θᵢ, ϱᵢ)`, has vanishing initial residual and
vanishing cumulative forward residuals at the training laws, so

`Eπ^plug(ϱ) = E|Y_N − g(X_N, ρ)|² + maxᵢ E|Cʸᵢ(ϱ)|²`.

## Main statements

* `HVecCand.resXAt_ae_eq_zero` — the forward residuals of a forward-simulated candidate vanish.
* `HVecCand.EpiPlug_eq_of_forward` — the plug-in estimator of a forward-simulated candidate with
  `X₀ = ξ₀` is `E|Y_N − g(X_N, ρ)|² + maxᵢ E|Cʸᵢ(ϱ)|²`.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver APosteriori.OneStep
    MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
        MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori
                APosteriori.Spec

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecCand
open MVFBSDEJ APosteriori

/-! ### The defects and the loss -/

section General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecCand D n m) (C : Coeffs ν n m d) (T : ℝ) (ϱ : Fin N → P2 (TupleH ν n m d))
  (ρ : P2 (EuclideanSpace ℝ (Fin n)))

variable {C T ϱ}

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The forward residuals of a forward-simulated candidate vanish at the training laws**: if
`X_{i+1} = Xᵢ + b(tᵢ, Θᵢ, ϱᵢ) τ + Iᵢ (σ, h)(tᵢ, Θᵢ, ϱᵢ)` almost everywhere at every node, then
`Cˣᵢ(ϱ) = 0` almost everywhere on every forward coordinate. -/
theorem resXAt_ae_eq_zero
    (hfwd : ∀ (i : Fin N) a, Θ.X a i.succ =ᵐ[μ] fun ω => Θ.X a i.castSucc ω
      + D.τ * Θ.toTuple.evalAtB C T ϱ i a ω + D.incr i (Θ.toTuple.evalAtS C T ϱ i a) ω)
    (i : Fin N) (a : Fin n) : Θ.resXAt C T ϱ i a =ᵐ[μ] 0 := by
  filter_upwards [ae_all_iff.mpr fun j => hfwd j a] with ω hω
  have hz : ∀ j : Fin N, Θ.X a j.succ ω - Θ.X a j.castSucc ω
      - (D.τ * Θ.toTuple.evalAtB C T ϱ j a ω + D.incr j (Θ.toTuple.evalAtS C T ϱ j a) ω) = 0 :=
    fun j => by
      rw [hω j]
      ring
  have e : Θ.resXAt C T ϱ i a ω = cum (fun j => Θ.X a j.succ ω - Θ.X a j.castSucc ω
      - (D.τ * Θ.toTuple.evalAtB C T ϱ j a ω + D.incr j (Θ.toTuple.evalAtS C T ϱ j a) ω))
        i.succ := by
    rw [cum_sub (fun j => Θ.X a j.succ ω - Θ.X a j.castSucc ω),
      cum_telescope (fun k => Θ.X a k ω)]
    rfl
  rw [e, Pi.zero_apply]
  simp only [hz]
  simp [cum]

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The plug-in estimator of a forward-simulated candidate**: if `X₀ = ξ₀` and
`X_{i+1} = Xᵢ + b(tᵢ, Θᵢ, ϱᵢ) τ + Iᵢ (σ, h)(tᵢ, Θᵢ, ϱᵢ)` almost everywhere at every node, then
`Eπ^plug(ϱ, ρ) = E|Y_N − g(X_N, ρ)|² + maxᵢ E|Cʸᵢ(ϱ)|²`. -/
theorem EpiPlug_eq_of_forward [NeZero N] {ξ₀ : Fin n → Ω → ℝ} (hX0 : ∀ a, Θ.X a 0 =ᵐ[μ] ξ₀ a)
    (hfwd : ∀ (i : Fin N) a, Θ.X a i.succ =ᵐ[μ] fun ω => Θ.X a i.castSucc ω
      + D.τ * Θ.toTuple.evalAtB C T ϱ i a ω + D.incr i (Θ.toTuple.evalAtS C T ϱ i a) ω) :
    Θ.EpiPlug C T ξ₀ ϱ ρ
      = ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalAtG C ρ c ω) ^ 2 ∂μ
        + Finset.univ.sup' Finset.univ_nonempty
            (fun i => ∑ c, ∫ ω, Θ.resYAt C T ϱ i c ω ^ 2 ∂μ) := by
  have h1 : ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_eq_zero_of_ae]
    filter_upwards [hX0 a] with ω hω
    simp [hω]
  have h3 : (fun i => ∑ a, ∫ ω, Θ.resXAt C T ϱ i a ω ^ 2 ∂μ) = fun _ => 0 := by
    funext i
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_eq_zero_of_ae]
    filter_upwards [Θ.resXAt_ae_eq_zero hfwd i a] with ω hω
    simp [hω]
  rw [HVecCand.EpiPlug, h1, h3, Finset.sup'_const]
  ring

end General

end HVecCand

end APosteriori.CoupledFBSDEJ
