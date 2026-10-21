/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.DiscgapAux
import APosteriori.HVecDpiTriangle
import APosteriori.HVecPlugInEnl

/-!
# The one-step backward defect of a bare candidate

Let `Θ = (X, Y, Z, M)` be a bare candidate with `n` forward and `m` backward coordinates over
drivers with integrands in `ℝᵈ ⊕₂ L²(ν)`, and `C = (b, σ, h, f, g)` coefficients on the tuple
space, read along the candidate at the nodes `t_i = i T / N`, its node states and their laws. The
one-step backward defect on the backward coordinate `c` is

`ρ_{i,c} = Y_{c,i+1} − Y_{c,i} + f(tᵢ, Θᵢ, Law Θᵢ)_c τ − Iᵢ (Z_{c·,i}, U_{c,i}) − ΔM_{c,i}`.

Since `M₀ = 0`, the cumulative backward residual path of the estimator is the cumulative sum of
the one-step defects, `Cʸᵢ = ∑_{j ≤ i} ρⱼ`.

## Main definitions

* `HVecCand.rho` — the one-step backward defect `ρ_{i,c}`.

## Main statements

* `HVecCand.resY_ae_eq_cum_rho` — `Cʸᵢ = ∑_{j ≤ i} ρⱼ` almost everywhere.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver APosteriori.OneStep
    MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
        MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecCand
open MVFBSDEJ APosteriori

/-! ### The one-step defect -/

section General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecCand D n m) (C : Coeffs ν n m d) (T : ℝ)

/-- **The one-step backward defect** on the backward coordinate `c` at the node `i`:
`ρ_{i,c} = Y_{c,i+1} − Y_{c,i} + f(tᵢ, Θᵢ, Law Θᵢ)_c τ − Iᵢ (Z_{c·,i}, U_{c,i}) − ΔM_{c,i}`. -/
noncomputable def rho (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  Θ.Y c i.succ ω - Θ.Y c i.castSucc ω + D.τ * Θ.toTuple.evalF C T i c ω
    - D.incr i (Θ.Z c i) ω - (Θ.M c i.succ ω - Θ.M c i.castSucc ω)

/-- **The cumulative backward residual is the cumulative one-step defect**: since `M₀ = 0`,
`Cʸᵢ = ∑_{j ≤ i} ρⱼ` almost everywhere, on every backward coordinate. -/
theorem resY_ae_eq_cum_rho (i : Fin N) (c : Fin m) :
    Θ.resY C T i c =ᵐ[μ] fun ω => cum (fun j => Θ.rho C T j c ω) i.succ := by
  filter_upwards [Θ.M_zero c] with ω h0
  have hY := cum_telescope (fun k => Θ.Y c k ω) i.succ
  have hM := cum_telescope (fun k => Θ.M c k ω) i.succ
  have hsplit : cum (fun j => Θ.rho C T j c ω) i.succ
      = cum (fun j => Θ.Y c j.succ ω - Θ.Y c j.castSucc ω) i.succ
        + cum (fun j => D.τ * Θ.toTuple.evalF C T j c ω - D.incr j (Θ.Z c j) ω) i.succ
        - cum (fun j => Θ.M c j.succ ω - Θ.M c j.castSucc ω) i.succ := by
    rw [← cum_add, ← cum_sub]
    congr 1
    funext j
    unfold rho
    ring
  rw [hsplit, hY, hM]
  unfold resY
  rw [h0, Pi.zero_apply]
  ring

end General

end HVecCand

end APosteriori.CoupledFBSDEJ
