/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSineEnergy
import APosteriori.SineMassNumerics

/-!
# The energy of the martingale of the sine-terminal benchmark in closed form

For the sine-terminal benchmark of §6.1.3 on the grid drivers over the enlarged filtration, an
exact solution has `E[e^{ilX_{i+1}} | ℱᵢ] = e^{ilXᵢ} φ(l)`, so `E[e^{ilXⱼ}] = E[e^{ilX₀}] φ(l)ʲ`,
and with the energies of the increments `E|M_N|² = ∑ᵢ (ε²/2) (|Ψᵢ|² E₂(τR) − ℜ(Ψᵢ² χᵢ E₂(τS)))`,
`Ψᵢ = φ(k)^{N−i}`, `χᵢ = E[e^{2ikX₀}] φ(2k)ⁱ`. Over a single mark with a constant jump floor, the
Lévy exponent and the second moments are explicit. At the data printed in §6.1.3, with
`X₀ ∼ N(0.3, 0.5²)` and `N = 80`, the energy is the closed form
`APosteriori.SineMassNumerics.mass`.

## Main statements

* `HVecTuple.integral_exp_X_of_sineCoeffs` — the character of the forward state.
* `HVecTuple.integral_M_last_sq_eq_sum_sineDMEnergy` — the terminal energy of the martingale.
* `sineLevyExponent_dirac`, `sineTailR_dirac`, `sineTailS_dirac` — the exponent and the second
  moments over a single mark with a constant jump floor.
* `HVecTuple.integral_M_last_sq_sine_printed` — the energy at the printed data on the grid
  `N = 80`.
-/
universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver
  APosteriori.OneStep MVFBSDEJ.WellPosedness.Enlarged Complex

namespace APosteriori.CoupledFBSDEJ.HVecTuple
open MVFBSDEJ APosteriori

open APosteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {T : ℝ} {N : ℕ} {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {D : LevyDriver.{u, v, w} P 1 ν} {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {hτ : 0 < T / N} {Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N

/-- **The character of the forward state** of an exact solution of the sine-terminal benchmark:
`E[e^{ilXⱼ}] = E[e^{ilX₀}] φ(l)ʲ`. -/
theorem integral_exp_X_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (l : ℝ) (j : Fin (N + 1)) :
    ∫ ω, cexp (I * ((l * (Θ.fwd 0).X j ω : ℝ) : ℂ)) ∂P
      = (∫ ω, cexp (I * ((l * (Θ.fwd 0).X 0 ω : ℝ) : ℂ)) ∂P)
        * sineStepChar ν σ₀ h₀ (T / N) l ^ (j : ℕ) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hm := (𝔇).le_ambient i.castSucc
    rw [← integral_condExp hm, integral_congr_ae (condExp_exp_X_succ_of_sineCoeffs hS hF l i),
      integral_mul_const, ih, Fin.val_succ, Fin.val_castSucc, pow_succ, mul_assoc]

/-- **The terminal energy of the martingale** of an exact solution of the sine-terminal
benchmark in closed form: `E|M_N|² = ∑ᵢ (ε²/2) (|Ψᵢ|² E₂(τR) − ℜ(Ψᵢ² χ₀ φ(2k)ⁱ E₂(τS)))`, with
`Ψᵢ = φ(k)^{N − i}` and `χ₀ = E[e^{2ikX₀}]`. -/
theorem integral_M_last_sq_eq_sum_sineDMEnergy (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) :
    ∫ ω, (Θ.bwd 0).M (Fin.last N) ω ^ 2 ∂P
      = ∑ i : Fin N, sineDMEnergy ν σ₀ h₀ ε k (T / N)
          (sineStepChar ν σ₀ h₀ (T / N) k ^ (N - (i : ℕ)))
          ((∫ ω, cexp (I * ((2 * k * (Θ.fwd 0).X 0 ω : ℝ) : ℂ)) ∂P)
            * sineStepChar ν σ₀ h₀ (T / N) (2 * k) ^ (i : ℕ)) := by
  rw [(Θ.bwd 0).integral_M_last_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_dM_sq_of_sineCoeffs hS hF i, integral_exp_X_of_sineCoeffs hS hF (2 * k) i.castSucc,
    Fin.val_castSucc]

end APosteriori.CoupledFBSDEJ.HVecTuple

namespace APosteriori.CoupledFBSDEJ

section Data

variable {E : Type*} [MeasurableSpace E] (e₀ : E) (c : ℝ)

/-- Over a single mark, a function of the coordinate of a constant jump floor integrates to its
value at the constant. -/
theorem integral_dirac_lpCoord_const {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    [CompleteSpace β]
    (F : ℝ → β) :
    ∫ e, F ((lpCoord (Measure.dirac e₀) 0
        (Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) c)) : E → ℝ) e)
        ∂(Measure.dirac e₀) = F c := by
  have h : (fun e => F ((lpCoord (Measure.dirac e₀) 0
      (Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) c)) : E → ℝ) e))
      =ᵐ[Measure.dirac e₀] fun _ => F c := by
    filter_upwards [coeFn_lpCoord (0 : Fin 1)
        (Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) c)),
      Lp.coeFn_const (p := 2) (μ := Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) c)]
      with e h1 h2
    rw [h1, h2]
    simp
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

variable (s : ℝ)

/-- The Lévy exponent over a single mark with the constant jump floor `c`:
`ψ(u) = −u² s²/2 + e^{iuc} − 1 − iuc`. -/
theorem sineLevyExponent_dirac (u : ℝ) :
    sineLevyExponent (Measure.dirac e₀) (lpCoord (Measure.dirac e₀) 0
        (Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) c)) : E → ℝ) s u
      = ((-(u ^ 2 * s ^ 2 / 2) : ℝ) : ℂ) + LevyStochCalc.Poisson.levyCharIntegrand u c := by
  rw [sineLevyExponent, integral_dirac_lpCoord_const e₀ c
    (fun x => LevyStochCalc.Poisson.levyCharIntegrand u x)]

/-- The real second moment over a single mark: `R = k² s² + |e^{ikc} − 1|²`. -/
theorem sineTailR_dirac (k : ℝ) :
    sineTailR (Measure.dirac e₀) (lpCoord (Measure.dirac e₀) 0
        (Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) c)) : E → ℝ) s k
      = k ^ 2 * s ^ 2 + ‖cexp (I * ((k * c : ℝ) : ℂ)) - 1‖ ^ 2 := by
  rw [sineTailR]
  congr 1
  exact integral_dirac_lpCoord_const e₀ c (fun x => ‖cexp (I * ((k * x : ℝ) : ℂ)) - 1‖ ^ 2)

/-- The complex second moment over a single mark: `S = −k² s² + (e^{ikc} − 1)²`. -/
theorem sineTailS_dirac (k : ℝ) :
    sineTailS (Measure.dirac e₀) (lpCoord (Measure.dirac e₀) 0
        (Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) c)) : E → ℝ) s k
      = ((-(k ^ 2 * s ^ 2) : ℝ) : ℂ) + (cexp (I * ((k * c : ℝ) : ℂ)) - 1) ^ 2 := by
  rw [sineTailS]
  congr 1
  exact integral_dirac_lpCoord_const e₀ c (fun x => (cexp (I * ((k * x : ℝ) : ℂ)) - 1) ^ 2)

end Data

end APosteriori.CoupledFBSDEJ

namespace APosteriori.CoupledFBSDEJ.HVecTuple
open MVFBSDEJ APosteriori APosteriori.SineMassNumerics

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] {e₀ : E} {P : Measure Ω}
  [IsProbabilityMeasure P] {D : LevyDriver.{u, v, w} P 1 (Measure.dirac e₀)} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {hτ : 0 < (1 : ℝ) / (80 : ℕ)}
  {Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ 80) 1 1}

omit [MeasurableSpace.CountablyGenerated E] in
/-- The one-step factor at the printed data on the grid `N = 80`:
`φ(u) = exp(τ (−u² (2/5)²/2 + e^{iu·3/10} − 1 − iu·3/10))`, `τ = 1/80`. -/
theorem sineStepChar_printed (u : ℝ) :
    sineStepChar (Measure.dirac e₀) (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
        (Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))
        (1 / (80 : ℕ)) u
      = cexp (((1 / 80 : ℝ) : ℂ) * (((-(u ^ 2 * (2 / 5) ^ 2 / 2)) : ℝ)
        + (cexp (I * ((u * (3 / 10) : ℝ) : ℂ)) - 1 - I * ((u * (3 / 10) : ℝ) : ℂ)))) := by
  rw [sineStepChar, sineLevyExponent_dirac]
  simp [LevyStochCalc.Poisson.levyCharIntegrand]

/-- **The terminal energy of the martingale at the printed data**: at `a = 1`, `ε = 3/10`, `k = 2`,
`β₂ = 1/2`, `σ₀ = 2/5`, a single mark with jump floor `3/10`, `T = 1` and `N = 80`, every exact
solution with `X₀ ∼ N(0.3, 0.5²)` has `E|M_N|² = mass`. -/
theorem integral_M_last_sq_sine_printed (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs (Measure.dirac e₀) (1 / 2) 1 (3 / 10) 2
      (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5))
      (Lp.const 2 (Measure.dirac e₀) (EuclideanSpace.single (0 : Fin 1) (3 / 10)))) 1)
    (hlaw : HasLaw ((Θ.fwd 0).X 0) (gaussianReal (3 / 10) (1 / 4)) P) :
    ∫ ω, (Θ.bwd 0).M (Fin.last 80) ω ^ 2 ∂P = mass := by
  rw [integral_M_last_sq_eq_sum_sineDMEnergy hS hF]
  have hχ : ∫ ω, cexp (I * ((2 * 2 * (Θ.fwd 0).X 0 ω : ℝ) : ℂ)) ∂P = chi0C := by
    have hc : Continuous fun x : ℝ => cexp (I * ((2 * 2 * x : ℝ) : ℂ)) := by fun_prop
    have h := integral_map hlaw.aemeasurable hc.aestronglyMeasurable
    rw [hlaw.map_eq] at h
    rw [← h]
    have h2 := charFun_gaussianReal (μ := (3 / 10 : ℝ)) (v := (1 / 4 : NNReal)) 4
    rw [charFun_apply_real] at h2
    rw [show (fun x : ℝ => cexp (I * ((2 * 2 * x : ℝ) : ℂ)))
        = fun x : ℝ => cexp ((4 : ℝ) * x * I) by funext x; congr 1; push_cast; ring, h2,
      chi0C]
    congr 1
    push_cast
    ring
  rw [hχ]
  simp only [mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heu : cexp (I * ((2 * (3 / 10) : ℝ) : ℂ)) = eu := by rw [eu]; norm_num
  have heu2 : cexp (I * ((2 * 2 * (3 / 10) : ℝ) : ℂ)) = cexp (I * ((6 / 5 : ℝ) : ℂ)) := by
    norm_num
  have hσ : (EuclideanSpace.single ((0 : Fin 1), (0 : Fin 1)) (2 / 5 : ℝ)) (0, 0) = 2 / 5 := by
    simp
  have hτ80 : (1 : ℝ) / ((80 : ℕ) : ℝ) = 1 / 80 := by norm_num
  rw [sineDMEnergy, sineStepChar_printed, sineStepChar_printed, sineTailR_dirac, sineTailS_dirac,
    hσ, hτ80, heu, heu2]
  have hφ : cexp (((1 / 80 : ℝ) : ℂ) * (((-(2 ^ 2 * (2 / 5) ^ 2 / 2)) : ℝ)
      + (eu - 1 - I * ((2 * (3 / 10) : ℝ) : ℂ)))) = phiC := by
    rw [phiC]; congr 3 <;> norm_num
  have hφ4 : cexp (((1 / 80 : ℝ) : ℂ) * (((-((2 * 2) ^ 2 * (2 / 5) ^ 2 / 2)) : ℝ)
      + (cexp (I * ((6 / 5 : ℝ) : ℂ)) - 1 - I * ((2 * 2 * (3 / 10) : ℝ) : ℂ)))) = phi4C := by
    rw [phi4C]; congr 3 <;> norm_num
  have hR : expRemainder 2 (1 / 80 * (2 ^ 2 * (2 / 5) ^ 2 + ‖eu - 1‖ ^ 2)) = E2R := by
    rw [E2R, tailR, expRemainder]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  have hS : expRemainderC 2 ((((1 / 80 : ℝ)) : ℂ) * (((-(2 ^ 2 * (2 / 5) ^ 2)) : ℝ)
      + (eu - 1) ^ 2)) = E2S := by
    rw [E2S, tailS, expRemainderC]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  rw [hφ, hφ4, hR, hS]
  norm_num

end APosteriori.CoupledFBSDEJ.HVecTuple
