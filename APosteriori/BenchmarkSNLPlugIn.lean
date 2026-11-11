/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecStatPlugIn

/-!
# The plug-in estimators of law-independent coefficients

If the coefficients `b, σ, h, f, g` do not depend on their law argument, reading them at a law
flow `ϱ` and a terminal law `ρ` does not change them, so the plug-in estimator `Eπ^plug(ϱ)` of
Proposition C.1 is the estimator `Eπ` of Definition 3.6, for every `ϱ` and `ρ`. Likewise the
statistic plug-in estimator `Eπ^plug(s)` of Corollary C.2 is `Eπ` at every statistic path `s`
when the maps `b̃, f̃, g̃` that read the statistics do not depend on them.

## Main statements

* `HVecCand.EpiStat_eq_Epi_of_const` — the statistic plug-in estimator is `Eπ` at a statistic
  path at which `b̃, f̃, g̃` agree with `b, f, g`.
* `HVecCand.EpiPlug_eq_Epi_of_law_eq` — for law-independent coefficients `Eπ^plug(ϱ) = Eπ`.
-/

open MeasureTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

namespace APosteriori.CoupledFBSDEJ.HVecCand
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecCand D n m) {C : Coeffs ν n m d} {T : ℝ}

/-- **The statistic plug-in estimator at a statistic path where the readings agree**: if
`b(tᵢ, θ, μ) = b̃(tᵢ, θ, sᵢ)`, `f(tᵢ, θ, μ) = f̃(tᵢ, θ, sᵢ)` and `g(x, ρ) = g̃(x, s_N)` for all
`θ, μ, x, ρ`, then `Eπ^plug(s) = Eπ`. -/
theorem EpiStat_eq_Epi_of_const [NeZero N] {V W : Type*}
    {bt : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin n)}
    {ft : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin m)}
    {gt : EuclideanSpace ℝ (Fin n) → W → EuclideanSpace ℝ (Fin m)} {s : Fin N → V} {sN : W}
    (hb : ∀ (i : Fin N) θ μ', C.b (gridPt T N i) θ μ' = bt (gridPt T N i) θ (s i))
    (hf : ∀ (i : Fin N) θ μ', C.f (gridPt T N i) θ μ' = ft (gridPt T N i) θ (s i))
    (hg : ∀ x ρ, C.g x ρ = gt x sN) (ξ₀ : Fin n → Ω → ℝ) :
    Θ.EpiStat C T bt ft gt s sN ξ₀ = Θ.Epi C T ξ₀ :=
  Θ.EpiStat_own (S := fun i _ => s i) (SN := fun _ => sN) hb hf hg ξ₀

/-- **For law-independent coefficients the plug-in estimator is the estimator**: if no
coefficient depends on its law argument, then `Eπ^plug(ϱ) = Eπ` for every law flow `ϱ` and
terminal law `ρ`. -/
theorem EpiPlug_eq_Epi_of_law_eq [NeZero N]
    (hC : ∀ t θ (μ ϱ : P2 (TupleH ν n m d)), C.b t θ μ = C.b t θ ϱ ∧ C.σ t θ μ = C.σ t θ ϱ
      ∧ C.h t θ μ = C.h t θ ϱ ∧ C.f t θ μ = C.f t θ ϱ)
    (hg : ∀ x (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))), C.g x ρ = C.g x ρ')
    (ξ₀ : Fin n → Ω → ℝ) (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    Θ.EpiPlug C T ξ₀ ϱ ρ = Θ.Epi C T ξ₀ := by
  rw [Θ.EpiPlug_eq_EpiStat (bt := C.b) (ft := C.f) (gt := C.g) (S := fun _ => id) (SN := id)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun i θ μ' μ'' => (hC _ θ μ' μ'').2.1) (fun i θ μ' μ'' => (hC _ θ μ' μ'').2.2.1) ξ₀ ϱ ρ]
  exact Θ.EpiStat_eq_Epi_of_const (fun i θ μ' => (hC _ θ μ' (ϱ i)).1)
    (fun i θ μ' => (hC _ θ μ' (ϱ i)).2.2.2) (fun x ρ' => hg x ρ' ρ) ξ₀

end APosteriori.CoupledFBSDEJ.HVecCand
