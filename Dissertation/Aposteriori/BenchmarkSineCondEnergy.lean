/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkSineEnergy
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The conditional energy of the orthogonal martingale of the sine-terminal benchmark

For the sine-terminal benchmark of §8.1.3 on the grid drivers over the enlarged filtration, every
exact solution has the martingale increments `ΔM̄ᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)`, with the one-step
remainder `Rᵢ` measurable for the cell σ-algebra, which is independent of the state `Xᵢ`. Write
`vᵢ(x) = E[(ε ℑ(Ψᵢ₊₁ e^{ikx} Rᵢ))²]` for the energy of the increment with the state frozen at
`x`. Since `(ε ℑ(cR))² = (ε²/2) (|c|² |R|² − ℜ(c²) ℜ(R²) + ℑ(c²) ℑ(R²))` with `|c| = |Ψᵢ₊₁|`,

`E[(ΔMᵢ)² | Xᵢ] = vᵢ(Xᵢ)`,
`vᵢ(x) = (ε²/2) (|Ψᵢ₊₁|² E|Rᵢ|² − ℜ(Ψᵢ₊₁² e^{2ikx} E[Rᵢ²]))`.

Replacing `x` by `x + π/k` changes the sign of `e^{ikx}`, so `vᵢ` has period `π/k`; it oscillates
between `vᵢ` at its two extreme phases, which differ exactly when `ε E[Rᵢ²] ≠ 0`.

## Main statements

* `HVecTuple.condExp_dM_sq_of_sineCoeffs` — `E[(ΔMᵢ)² | Xᵢ] = vᵢ(Xᵢ)`.
* `sineDMbar_const_add_pi_div` — the frozen increment changes sign under `x ↦ x + π/k`.
* `integral_sineDMbar_const_sq` — the closed form of `vᵢ`.
* `exists_integral_sineDMbar_const_sq_ne_iff` — `vᵢ` is not constant exactly when
  `ε E[Rᵢ²] ≠ 0`.
* `integral_sineCellRem_sq_ne_zero_of_jump_zero` — `E[Rᵢ²] ≠ 0` for `h₀ = 0`, `σ₀ ≠ 0`,
  `k ≠ 0`.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver
  Dissertation.OneStep Dissertation.WellPosedness.Enlarged

namespace Dissertation.Aposteriori

section Frozen

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] (D : LevyDriver.{u, v, w} P 1 ν)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
  (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (ε k T : ℝ) {N : ℕ}

/-- The squared increment with the state frozen at `x`, as a combination of `|R|²`, `ℜ(R²)` and
`ℑ(R²)` with the coefficients `c = Ψᵢ₊₁ e^{ikx}`. -/
theorem sineDMbar_const_sq (x : ℝ) (i : Fin N) (ω : Ω) :
    sineDMbar D σ₀ h₀ ε k T (fun _ _ => x) i ω ^ 2
      = ε ^ 2 / 2 * (‖sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))‖ ^ 2
          * ‖sineCellRem D σ₀ h₀ k (T / N) i ω‖ ^ 2
        - ((sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))
            * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) ^ 2).re
          * (sineCellRem D σ₀ h₀ k (T / N) i ω ^ 2).re
        + ((sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))
            * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) ^ 2).im
          * (sineCellRem D σ₀ h₀ k (T / N) i ω ^ 2).im) := by
  set c : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))
    * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) with hc
  set R := sineCellRem D σ₀ h₀ k (T / N) i ω with hR
  have hnorm : ‖c‖ = ‖sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))‖ := by
    rw [hc, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  change (ε * (c * R).im) ^ 2 = _
  rw [← hnorm]
  have key : ∀ z : ℂ, (ε * z.im) ^ 2 = ε ^ 2 / 2 * (‖z‖ ^ 2 - (z ^ 2).re) := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply, sq z, Complex.mul_re]
    ring
  rw [key, norm_mul, mul_pow, mul_pow, Complex.mul_re]
  ring

/-- **The frozen increment changes sign under a half period of the character**: for `k ≠ 0`,
the increment with the state frozen at `x + π/k` is minus that at `x`. -/
theorem sineDMbar_const_add_pi_div {k : ℝ} (hk : k ≠ 0) (x : ℝ) (i : Fin N) (ω : Ω) :
    sineDMbar D σ₀ h₀ ε k T (fun _ _ => x + Real.pi / k) i ω
      = -sineDMbar D σ₀ h₀ ε k T (fun _ _ => x) i ω := by
  have hexp : Complex.exp (Complex.I * ((k * (x + Real.pi / k) : ℝ) : ℂ))
      = -Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have h : Complex.I * ((k * (x + Real.pi / k) : ℝ) : ℂ)
        = Complex.I * ((k * x : ℝ) : ℂ) + Real.pi * Complex.I := by
      push_cast
      rw [mul_add, mul_div_cancel₀ _ hk']
      ring
    rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  simp only [sineDMbar]
  rw [hexp]
  simp only [neg_mul, mul_neg, Complex.neg_im]

/-- **The closed form of the frozen energy**: with `Ψᵢ₊₁ = φ(k)^{N − i − 1}`,
`vᵢ(x) = (ε²/2) (|Ψᵢ₊₁|² E|Rᵢ|² − ℜ(e^{2ikx} Ψᵢ₊₁² E[Rᵢ²]))`. -/
theorem integral_sineDMbar_const_sq {T : ℝ} (hτ : 0 < T / N) (x : ℝ) (i : Fin N) :
    ∫ ω, sineDMbar D σ₀ h₀ ε k T (fun _ _ => x) i ω ^ 2 ∂P
      = ε ^ 2 / 2 * (‖sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))‖ ^ 2
          * ∫ ω, ‖sineCellRem D σ₀ h₀ k (T / N) i ω‖ ^ 2 ∂P
        - (Complex.exp (Complex.I * ((2 * k * x : ℝ) : ℂ))
          * ((sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1))) ^ 2
            * ∫ ω, sineCellRem D σ₀ h₀ k (T / N) i ω ^ 2 ∂P)).re) := by
  set Ψ' : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1)) with hΨ'
  set R := sineCellRem D σ₀ h₀ k (T / N) i with hR
  set c : ℂ := Ψ' * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) with hc
  have hc2 : c ^ 2 = Complex.exp (Complex.I * ((2 * k * x : ℝ) : ℂ)) * Ψ' ^ 2 := by
    rw [hc, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hRL : MemLp R 2 P := memLp_sineCellRem D σ₀ h₀ k hτ i
  have hf₀i : Integrable (fun ω => ‖R ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hRL.aestronglyMeasurable).1 hRL
  have hR2 : Integrable (fun ω => R ω ^ 2) P := by
    simpa only [sq, Pi.mul_def] using hRL.integrable_mul hRL
  have hf₁i : Integrable (fun ω => (R ω ^ 2).re) P := Complex.reCLM.integrable_comp hR2
  have hf₂i : Integrable (fun ω => (R ω ^ 2).im) P := Complex.imCLM.integrable_comp hR2
  refine (integral_congr_ae (ae_of_all _ fun ω => sineDMbar_const_sq D σ₀ h₀ ε k T x i ω)).trans
    ?_
  change ∫ ω, ε ^ 2 / 2 * (‖Ψ'‖ ^ 2 * ‖R ω‖ ^ 2 - (c ^ 2).re * (R ω ^ 2).re
    + (c ^ 2).im * (R ω ^ 2).im) ∂P = _
  rw [integral_const_mul, integral_add, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul]
  · have hre : ∫ ω, (R ω ^ 2).re ∂P = (∫ ω, R ω ^ 2 ∂P).re := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hR2]
      rfl
    have him : ∫ ω, (R ω ^ 2).im ∂P = (∫ ω, R ω ^ 2 ∂P).im := by
      rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hR2]
      rfl
    rw [hre, him, ← mul_assoc, ← hc2, Complex.mul_re]
    ring
  · exact hf₀i.const_mul _
  · exact hf₁i.const_mul _
  · exact (hf₀i.const_mul _).sub (hf₁i.const_mul _)
  · exact hf₂i.const_mul _

/-- **The frozen energy varies with the state exactly when `ε E[Rᵢ²] ≠ 0`**: for `k ≠ 0`, two
states with different frozen energies exist if and only if `ε ≠ 0` and `E[Rᵢ²] ≠ 0`. -/
theorem exists_integral_sineDMbar_const_sq_ne_iff {T : ℝ} (hτ : 0 < T / N) (hk : k ≠ 0)
    (i : Fin N) :
    (∃ x y : ℝ, ∫ ω, sineDMbar D σ₀ h₀ ε k T (fun _ _ => x) i ω ^ 2 ∂P
        ≠ ∫ ω, sineDMbar D σ₀ h₀ ε k T (fun _ _ => y) i ω ^ 2 ∂P)
      ↔ ε ≠ 0 ∧ ∫ ω, sineCellRem D σ₀ h₀ k (T / N) i ω ^ 2 ∂P ≠ 0 := by
  set Ψ' : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1)) with hΨ'
  set ρ : ℂ := ∫ ω, sineCellRem D σ₀ h₀ k (T / N) i ω ^ 2 ∂P with hρ
  set A : ℝ := ‖Ψ'‖ ^ 2 * ∫ ω, ‖sineCellRem D σ₀ h₀ k (T / N) i ω‖ ^ 2 ∂P with hA
  have hv : ∀ x, ∫ ω, sineDMbar D σ₀ h₀ ε k T (fun _ _ => x) i ω ^ 2 ∂P
      = ε ^ 2 / 2 * (A - (Complex.exp (Complex.I * ((2 * k * x : ℝ) : ℂ)) * (Ψ' ^ 2 * ρ)).re) :=
    fun x => integral_sineDMbar_const_sq D σ₀ h₀ ε k hτ x i
  simp_rw [hv]
  have hΨ0 : Ψ' ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨fun hε => hxy (by rw [hε]; ring), fun h0 => hxy ?_⟩
    rw [h0, mul_zero, mul_zero, mul_zero]
  · rintro ⟨hε, hρ0⟩
    set w : ℂ := Ψ' ^ 2 * ρ with hw
    have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hΨ0) hρ0
    have hε2 : ε ^ 2 / 2 ≠ 0 := by positivity
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have he : ∀ t : ℝ, Complex.exp (Complex.I * ((2 * k * (t / k) : ℝ) : ℂ))
        = Complex.exp (2 * t * Complex.I) := by
      intro t
      congr 1
      push_cast
      field_simp
    by_cases hre : w.re = 0
    · have him : w.im ≠ 0 := fun h => hw0 (Complex.ext hre h)
      refine ⟨Real.pi / 4 / k, 3 * Real.pi / 4 / k, fun h => him ?_⟩
      rw [he, he] at h
      have h1 : Complex.exp (2 * (Real.pi / 4 : ℝ) * Complex.I) = Complex.I := by
        rw [show (2 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = ((Real.pi : ℂ) / 2) * Complex.I by
          push_cast; ring]
        exact Complex.exp_pi_div_two_mul_I
      have h2 : Complex.exp (2 * (3 * Real.pi / 4 : ℝ) * Complex.I) = -Complex.I := by
        rw [show (2 * ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)
            = (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
        ring
      rw [h1, h2] at h
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, zero_mul, one_mul,
        zero_sub, neg_mul] at h
      have := mul_left_cancel₀ hε2 h
      linarith
    · refine ⟨0, Real.pi / 2 / k, fun h => hre ?_⟩
      rw [he] at h
      have h0 : Complex.exp (Complex.I * ((2 * k * 0 : ℝ) : ℂ)) = 1 := by simp
      have h1 : Complex.exp (2 * (Real.pi / 2 : ℝ) * Complex.I) = -1 := by
        rw [show (2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.exp_pi_mul_I
      rw [h0, h1] at h
      simp only [one_mul, neg_mul, Complex.neg_re] at h
      have := mul_left_cancel₀ hε2 h
      linarith

end Frozen

section Brownian

open Dissertation.CoupledFBSDEJ

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] (D : LevyDriver.{u, v, w} P 1 ν)
  (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)) (k : ℝ)

/-- **Without a jump floor the remainder has a nonzero square mean**: for `h₀ = 0`, `σ₀ ≠ 0`,
`k ≠ 0` and `τ > 0`, `E[Rᵢ²] = φ(k)² E₂(−τk²σ₀²) ≠ 0`. -/
theorem integral_sineCellRem_sq_ne_zero_of_jump_zero {τ : ℝ} (hτ : 0 < τ) (i : ℕ)
    (hσ : σ₀ (0, 0) ≠ 0) (hk : k ≠ 0) :
    ∫ ω, sineCellRem D σ₀ (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) k τ i ω ^ 2 ∂P ≠ 0 := by
  rw [integral_sineCellRem_sq D σ₀ 0 k hτ i]
  refine mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) ?_
  have hJ : ∫ e, jumpFourierMode (lpCoord ν 0 (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) : E → ℝ)
      k e ^ 2 ∂ν = 0 := by
    have h0 : (lpCoord ν 0 (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) : E → ℝ) =ᵐ[ν] 0 := by
      rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 ν
    refine (integral_congr_ae ?_).trans (integral_zero E ℂ)
    filter_upwards [h0] with e he
    rw [jumpFourierMode, he]
    simp
  have hS : (τ : ℂ) * sineTailS ν (lpCoord ν 0 (0 : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) : E → ℝ)
      (σ₀ (0, 0)) k = ((-(τ * (k ^ 2 * σ₀ (0, 0) ^ 2)) : ℝ) : ℂ) := by
    rw [sineTailS, hJ, add_zero]
    push_cast
    ring
  have hx : 0 < τ * (k ^ 2 * σ₀ (0, 0) ^ 2) := by positivity
  rw [hS, expRemainderC]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    Complex.ofReal_ne_zero]
  have := Real.add_one_lt_exp (x := -(τ * (k ^ 2 * σ₀ (0, 0) ^ 2))) (by linarith)
  linarith

end Brownian

end Dissertation.Aposteriori

namespace Dissertation.CoupledFBSDEJ.HVecTuple

open Dissertation.Aposteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {T : ℝ} {N : ℕ} {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {D : LevyDriver.{u, v, w} P 1 ν} {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {hτ : 0 < T / N} {Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N

/-- **The conditional energy of a martingale increment of the sine-terminal benchmark given the
state.** Every exact solution following the benchmark on the grid drivers over the enlarged
filtration has `E[(Mᵢ₊₁ − Mᵢ)² | Xᵢ] = vᵢ(Xᵢ)` almost surely, with `vᵢ(x)` the energy of the
increment with the state frozen at `x`. -/
theorem condExp_dM_sq_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    P[fun ω => ((Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω) ^ 2 |
        MeasurableSpace.comap ((Θ.fwd 0).X i.castSucc) inferInstance]
      =ᵐ[P] fun ω => ∫ ω', sineDMbar D σ₀ h₀ ε k T
        (fun _ _ => (Θ.fwd 0).X i.castSucc ω) i ω' ^ 2 ∂P := by
  set X := (Θ.fwd 0).X i.castSucc with hX
  set Ψ' : ℂ := sineStepChar ν σ₀ h₀ (T / N) k ^ (N - ((i : ℕ) + 1)) with hΨ'
  set R := sineCellRem D σ₀ h₀ k (T / N) i with hR
  set α : ℝ → ℝ := fun x => ((Ψ' * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) ^ 2).re
    with hα
  set β : ℝ → ℝ := fun x => ((Ψ' * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))) ^ 2).im
    with hβ
  set f₀ : Ω → ℝ := fun ω => ‖R ω‖ ^ 2 with hf₀
  set f₁ : Ω → ℝ := fun ω => (R ω ^ 2).re with hf₁
  set f₂ : Ω → ℝ := fun ω => (R ω ^ 2).im with hf₂
  -- the σ-algebras
  have hXm : StronglyMeasurable[(𝔇).ℱ i.castSucc] X := (Θ.fwd 0).adapted_X i.castSucc
  have hmℱ : MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ) ≤ (𝔇).ℱ i.castSucc :=
    hXm.measurable.comap_le
  have hmle : MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ) ≤ mΩ :=
    hmℱ.trans ((𝔇).le_ambient i.castSucc)
  have h𝒢le : (levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i ≤ mΩ :=
    ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).le_succ i).trans ((𝔇).le_ambient i.succ)
  have hind : Indep ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i)
      (MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)) P :=
    indep_of_indep_of_le_right ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).indep i) hmℱ
  have hRm : StronglyMeasurable[(levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i] R :=
    stronglyMeasurable_sineCellRem D σ₀ h₀ k (T / N) i
  have hf₀m : StronglyMeasurable[(levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i] f₀ :=
    (continuous_norm.pow 2).comp_stronglyMeasurable hRm
  have hf₁m : StronglyMeasurable[(levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i] f₁ :=
    (Complex.continuous_re.comp (continuous_pow 2)).comp_stronglyMeasurable hRm
  have hf₂m : StronglyMeasurable[(levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i] f₂ :=
    (Complex.continuous_im.comp (continuous_pow 2)).comp_stronglyMeasurable hRm
  have hXmm : StronglyMeasurable[MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)] X :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hcα : Continuous α := by fun_prop
  have hcβ : Continuous β := by fun_prop
  have hαm : StronglyMeasurable[MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)]
      fun ω => α (X ω) := hcα.comp_stronglyMeasurable hXmm
  have hβm : StronglyMeasurable[MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)]
      fun ω => β (X ω) := hcβ.comp_stronglyMeasurable hXmm
  -- integrability
  have hRL : MemLp R 2 P := memLp_sineCellRem D σ₀ h₀ k hτ i
  have hf₀i : Integrable f₀ P := (memLp_two_iff_integrable_sq_norm hRL.aestronglyMeasurable).1 hRL
  have hR2 : Integrable (fun ω => R ω ^ 2) P := by
    simpa only [sq, Pi.mul_def] using hRL.integrable_mul hRL
  have hf₁i : Integrable f₁ P := Complex.reCLM.integrable_comp hR2
  have hf₂i : Integrable f₂ P := Complex.imCLM.integrable_comp hR2
  have hαb : ∀ x, ‖α x‖ ≤ ‖Ψ'‖ ^ 2 := fun x => by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_pow, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hβb : ∀ x, ‖β x‖ ≤ ‖Ψ'‖ ^ 2 := fun x => by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_pow, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hαf : Integrable (fun ω => α (X ω) * f₁ ω) P :=
    hf₁i.bdd_mul (c := ‖Ψ'‖ ^ 2) (hαm.mono hmle).aestronglyMeasurable
      (ae_of_all _ fun ω => hαb _)
  have hβf : Integrable (fun ω => β (X ω) * f₂ ω) P :=
    hf₂i.bdd_mul (c := ‖Ψ'‖ ^ 2) (hβm.mono hmle).aestronglyMeasurable
      (ae_of_all _ fun ω => hβb _)
  -- the squared increment along the solution
  have hae : (fun ω => ((Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω) ^ 2)
      =ᵐ[P] fun ω => ε ^ 2 / 2 * (‖Ψ'‖ ^ 2 * f₀ ω - α (X ω) * f₁ ω + β (X ω) * f₂ ω) := by
    filter_upwards [dM_ae_eq_sineDMbar_of_sineCoeffs hS hF i] with ω hω
    rw [hω]
    exact sineDMbar_const_sq D σ₀ h₀ ε k T (X ω) i ω
  -- the frozen energy
  have hv : ∀ x, ∫ ω', sineDMbar D σ₀ h₀ ε k T (fun _ _ => x) i ω' ^ 2 ∂P
      = ε ^ 2 / 2 * (‖Ψ'‖ ^ 2 * ∫ ω, f₀ ω ∂P - α x * ∫ ω, f₁ ω ∂P + β x * ∫ ω, f₂ ω ∂P) := by
    intro x
    refine (integral_congr_ae (ae_of_all _ fun ω => sineDMbar_const_sq D σ₀ h₀ ε k T x i ω)).trans
      ?_
    change ∫ ω, ε ^ 2 / 2 * (‖Ψ'‖ ^ 2 * f₀ ω - α x * f₁ ω + β x * f₂ ω) ∂P = _
    rw [integral_const_mul, integral_add, integral_sub, integral_const_mul, integral_const_mul,
      integral_const_mul]
    · exact hf₀i.const_mul _
    · exact hf₁i.const_mul _
    · exact (hf₀i.const_mul _).sub (hf₁i.const_mul _)
    · exact hf₂i.const_mul _
  -- the conditional expectations
  have hc₀ : P[f₀ | MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)]
      =ᵐ[P] fun _ => ∫ ω, f₀ ω ∂P := condExp_indep_eq h𝒢le hmle hf₀m hind
  have hc₁ : P[fun ω => α (X ω) * f₁ ω |
      MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)]
      =ᵐ[P] fun ω => α (X ω) * ∫ ω, f₁ ω ∂P := by
    have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hαm hαf hf₁i
    filter_upwards [h, condExp_indep_eq h𝒢le hmle hf₁m hind] with ω hω hω'
    rw [show (fun ω => α (X ω) * f₁ ω) = (fun ω => α (X ω)) * f₁ from rfl, hω, Pi.mul_apply,
      hω']
  have hc₂ : P[fun ω => β (X ω) * f₂ ω |
      MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)]
      =ᵐ[P] fun ω => β (X ω) * ∫ ω, f₂ ω ∂P := by
    have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hβm hβf hf₂i
    filter_upwards [h, condExp_indep_eq h𝒢le hmle hf₂m hind] with ω hω hω'
    rw [show (fun ω => β (X ω) * f₂ ω) = (fun ω => β (X ω)) * f₂ from rfl, hω, Pi.mul_apply,
      hω']
  have hsum : (fun ω => ε ^ 2 / 2 * (‖Ψ'‖ ^ 2 * f₀ ω - α (X ω) * f₁ ω + β (X ω) * f₂ ω))
      = (ε ^ 2 / 2) • ((‖Ψ'‖ ^ 2) • f₀ - (fun ω => α (X ω) * f₁ ω)
        + fun ω => β (X ω) * f₂ ω) := by
    funext ω
    simp [smul_eq_mul]
  refine (condExp_congr_ae hae).trans ?_
  rw [hsum]
  refine (condExp_smul _ _ _).trans ?_
  have hlin := (condExp_add ((hf₀i.smul (‖Ψ'‖ ^ 2)).sub hαf) hβf
    (MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ))).trans
    (((condExp_sub (hf₀i.smul (‖Ψ'‖ ^ 2)) hαf
      (MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ))).trans
      (((condExp_smul (‖Ψ'‖ ^ 2) f₀
        (MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ))).trans
          (hc₀.fun_comp ((‖Ψ'‖ ^ 2) • ·))).sub hc₁)).add hc₂)
  filter_upwards [hlin] with ω hω
  simp only [Pi.smul_apply, smul_eq_mul] at hω ⊢
  rw [hω, hv]
  simp

end Dissertation.CoupledFBSDEJ.HVecTuple
