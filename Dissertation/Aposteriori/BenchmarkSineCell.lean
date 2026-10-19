/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkSine
import Dissertation.Aposteriori.HVecFollows
import Dissertation.Aposteriori.EnlCellSigma
import Dissertation.CoupledFBSDEJ.SineTailConstants
import LevyStochCalc.Driver.CellExpPairing

/-!
# The forward state of the sine-terminal benchmark

Let `D` be a Lévy driver with one Brownian coordinate and intensity `ν`. Over a cell `(s, t]`
the cell map of a deterministic integrand `h = (z, u) ∈ ℝ ⊕₂ L²(ν)` is
`j h = z ΔW + ∫ u dÑ`. Its character is a Gaussian factor times the character of a compensated
integral,

`E[e^{iλ j h}] = exp ((t − s) ψ(λ))`,   `ψ(λ) = −λ² z² / 2 + ∫ (e^{iλu} − 1 − iλu) dν`.

For the sine-terminal benchmark of §8.1.3 the drift vanishes and the forward integrand is the
constant `s₀ = (σ₀, h₀) ∈ ℝ ⊕₂ L²(ν)`. On the grid drivers over the enlarged filtration, with
nodes `tᵢ = iτ`, `τ = T / N`, the step sends the constant integrand `s₀` to the cell map
`ξᵢ = j s₀` over `(tᵢ, tᵢ₊₁]`, so every exact solution following the benchmark has the forward
state `Xᵢ₊₁ = Xᵢ + ξᵢ`, whatever its initial value.

## Main definitions

* `sineFwdIntegrand` — the forward integrand `s₀ = (σ₀, h₀)` of the benchmark.

## Main statements

* `integral_exp_levyCellMap` — the character of the cell map.
* `HVecTuple.X_succ_ae_eq_of_sineCoeffs` — `Xᵢ₊₁ = Xᵢ + ξᵢ` for an exact solution.
-/

universe u v w

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver Dissertation.OneStep
  Dissertation.WellPosedness.Enlarged

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ

/-! ### The character of the cell map -/

section Cell

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] (D : LevyDriver.{u, v, w} P 1 ν)

/-- The cell map of a deterministic integrand `h = (z, u)` is `z ΔW + ∫ u dÑ`, as the Brownian
and jump coordinates of the cell increment along the single profile `u`. -/
private theorem levyCellMap_eq_levyCellProfileStep (s t : ℝ) (h : LevyL2Integrand 1 ν) :
    levyCellMap D s t h = fun ω =>
      h.fst 0 * levyCellProfileStep D s t (fun _ : Fin 1 => (h.snd : E → ℝ)) ω (Fin.castAdd 1 0)
        + levyCellProfileStep D s t (fun _ : Fin 1 => (h.snd : E → ℝ)) ω (Fin.natAdd 1 0) := by
  funext ω
  simp only [levyCellMap, levyCellProfileStep_castAdd, levyCellProfileStep_natAdd,
    Fin.sum_univ_one]

/-- **The character of the cell map.** For a deterministic integrand `h = (z, u)` and
`0 ≤ s ≤ t`, `E[e^{iλ j h}] = exp ((t − s) ψ(λ))` with
`ψ(λ) = −λ² z² / 2 + ∫ (e^{iλu} − 1 − iλu) dν`. -/
theorem integral_exp_levyCellMap (h : LevyL2Integrand 1 ν) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (l : ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((l * levyCellMap D s t h ω : ℝ) : ℂ)) ∂P
      = Complex.exp (((t - s : ℝ) : ℂ) * sineLevyExponent ν (h.snd : E → ℝ) (h.fst 0) l) := by
  have hcell := integral_exp_I_mul_levyCellProfileStep (P := P) D 0
    (η := fun _ : Fin 1 => (h.snd : E → ℝ)) 0 (Lp.memLp h.snd) hs hst (h.fst 0) l
  rw [levyCellMap_eq_levyCellProfileStep, hcell]
  simp only [levyCellProfileStep_natAdd]
  rw [integral_congr_ae (by
      filter_upwards [Poisson.compensatedProfileRepr_ae_eq (D.filtration t) D.N
        (h.snd : E → ℝ) s t] with ω hω
      rw [hω]),
    Poisson.integral_exp_I_mul_compensatedProfile_of_memLp D.N (Lp.memLp h.snd) hs hst l,
    ← Complex.exp_add, sineLevyExponent]
  congr 1
  push_cast
  ring

end Cell

/-! ### The forward integrand -/

section Integrand

variable {E : Type*} [MeasurableSpace E] (ν : Measure E)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)

/-- The forward integrand `s₀ = (σ₀, h₀) ∈ ℝ ⊕₂ L²(ν)` of the sine-terminal benchmark: the
diffusion floor on the Brownian coordinate and the jump floor on the jump coordinate. -/
noncomputable def sineFwdIntegrand : LevyL2Integrand 1 ν :=
  integrandCoordEquiv ν (Fin 1) (Fin 1) (WithLp.toLp 2 (σ₀, h₀)) 0

/-- The Brownian coordinate of the forward integrand is the diffusion floor `σ₀`. -/
@[simp]
theorem sineFwdIntegrand_fst : (sineFwdIntegrand ν σ₀ h₀).fst 0 = σ₀ (0, 0) := rfl

/-- The jump coordinate of the forward integrand is the jump floor `h₀`. -/
@[simp]
theorem sineFwdIntegrand_snd : (sineFwdIntegrand ν σ₀ h₀).snd = lpCoord ν 0 h₀ := rfl

end Integrand

end Dissertation.Aposteriori

/-! ### The forward state of an exact solution -/

namespace Dissertation.CoupledFBSDEJ.HVecTuple

open Dissertation.Aposteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {T : ℝ} {N : ℕ} {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {D : LevyDriver.{u, v, w} P 1 ν} {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {hτ : 0 < T / N} {Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1}

/-- **The forward relation of an exact solution of the sine-terminal benchmark.** On the grid
drivers over the enlarged filtration, an exact solution following the benchmark has
`Xᵢ₊₁ = Xᵢ + ξᵢ` almost surely, with `ξᵢ` the cell map of `s₀ = (σ₀, h₀)` over
`(tᵢ, tᵢ₊₁]`. -/
theorem X_succ_ae_eq_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    (Θ.fwd 0).X i.succ =ᵐ[P] fun ω => (Θ.fwd 0).X i.castSucc ω
      + levyCellMap D (gridNode (T / N) i) (gridNode (T / N) (i + 1))
        (sineFwdIntegrand ν σ₀ h₀) ω := by
  set s₀ := sineFwdIntegrand ν σ₀ h₀ with hs₀
  have h𝒟 := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient
  have hb : (Θ.fwd 0).b i = fun _ => 0 := by rw [hF.b i 0]; rfl
  have hs : (Θ.fwd 0).s i = fun _ => s₀ := by rw [hF.s i 0]; rfl
  have hμ : P Set.univ ≠ ⊤ := measure_ne_top P _
  have hsv : (Θ.fwd 0).sv i = ⟨indicatorConstLp 2 (h𝒟 i.castSucc _ MeasurableSet.univ) hμ s₀,
      mem_lpMeas_indicatorConstLp (h𝒟 i.castSucc) MeasurableSet.univ hμ⟩ := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [((Θ.fwd 0).memLp_s i).coeFn_toLp,
      indicatorConstLp_coeFn (p := 2) (hs := h𝒟 i.castSucc _ MeasurableSet.univ) (hμs := hμ)
        (c := s₀)] with ω h1 h2
    change (((Θ.fwd 0).memLp_s i).toLp _ : Ω → _) ω = _
    rw [h1, h2, Set.indicator_univ, hs]
  have hI := (levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).I_indicator i Set.univ MeasurableSet.univ
    hμ s₀
  rw [← hsv] at hI
  filter_upwards [hS.fwd 0 i,
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).coeFn_I_ae_eq_incrFun ((Θ.fwd 0).sv i),
    hI] with ω h1 h2 h3
  rw [h1, hb, ← h2, h3, Set.indicator_univ]
  simp only [mul_zero, add_zero, levyL2CellSigmaEnl_j]

end Dissertation.CoupledFBSDEJ.HVecTuple
