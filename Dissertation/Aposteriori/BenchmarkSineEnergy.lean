/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkSineMoments
import Dissertation.Aposteriori.BenchmarkSineIntegrand
import Dissertation.Aposteriori.HVecEnlExistence
import Mathlib.MeasureTheory.Function.L2Space
import LevyStochCalc.Brownian.AugmentedFiltration
import LevyStochCalc.Probability.IndepJoin
import LevyStochCalc.Driver.CellProfileStep
import LevyStochCalc.Poisson.CompensatedProfileMoments
import Mathlib
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import LevyStochCalc.Driver.GaussianInitial
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# The energy of the orthogonal martingale of the sine-terminal benchmark

For the sine-terminal benchmark of §8.1.3 on the grid drivers over the enlarged filtration, with
nodes `tᵢ = iτ`, `τ = T / N`, every exact solution has the martingale increments
`ΔM̄ᵢ = ε ℑ(Ψᵢ₊₁ e^{ikXᵢ} Rᵢ)`, with `Ψᵢ = φ(k)^{N − i}` and the one-step remainder `Rᵢ`. Since
`(ℑz)² = (|z|² − ℜ(z²)) / 2`, `|e^{ikXᵢ}| = 1`, the forward state `Xᵢ` is independent of the cell
σ-algebra, `E[Rᵢ²] = φ(k)² E₂(τS)`, `E|Rᵢ|² = |φ(k)|² E₂(τR)` and `Ψᵢ₊₁ φ(k) = Ψᵢ`,

`E[ΔM̄ᵢ²] = (ε²/2) (|Ψᵢ|² E₂(τR) − ℜ(Ψᵢ² E[e^{2ikXᵢ}] E₂(τS)))`,

with `E₂(z) = e^z − 1 − z`. The martingale increments are orthogonal and `M₀ = 0`, so
`E|M_N|² = ∑ᵢ E[ΔM̄ᵢ²]`.

The energy is positive under a nondegeneracy condition. Writing `E₂(z) = z² (3 + z) / 6 + E₄(z)`,
`|E₄(z)| ≤ E₄(|z|)` and `|z² (3 + z)| < x² (3 + x)` for `|z| ≤ x` and `z ≠ x` give
`|E₂(z)| < E₂(x)`. With `|S| ≤ R`, `|E[e^{2ikXᵢ}]| ≤ 1` and `Ψᵢ ≠ 0` this yields
`E[ΔM̄ᵢ²] ≥ (ε²/2) |Ψᵢ|² (E₂(τR) − |E₂(τS)|) > 0` for `ε ≠ 0` and `S ≠ R`. The second moments
coincide exactly when `k σ₀ = 0` and `sin(k h₀) = 0` `ν`-almost everywhere, so for `ε ≠ 0`, `k ≠ 0`
and either `σ₀ ≠ 0` or `sin(k h₀)` not `ν`-almost everywhere zero, every exact solution has
`E|M_N|² > 0`, for every number of steps and every initial value. This covers the pure-jump case
`σ₀ = 0` and a single step with a deterministic initial value.

## Main definitions

* `sineDMEnergy` — the closed form `(ε²/2) (|w|² E₂(τR) − ℜ(w² χ E₂(τS)))`.

## Main statements

* `norm_expRemainderC_two_lt` — `|E₂(z)| < E₂(x)` for `|z| ≤ x` and `z ≠ x`.
* `sineDMEnergy_ge`, `sineDMEnergy_pos` — the closed-form energy is at least
  `(ε²/2) |w|² (E₂(τR) − |E₂(τS)|)` for `|χ| ≤ 1`, and positive for `ε ≠ 0`, `w ≠ 0`, `|χ| ≤ 1`
  and `S ≠ R`.
* `HBackwardData.integral_M_last_sq_eq_sum` — `E|M_N|² = ∑ᵢ E[(Mᵢ₊₁ − Mᵢ)²]`.
* `HVecTuple.integral_dM_sq_of_sineCoeffs` — the energy of each martingale increment.
* `HVecTuple.integral_dM_sq_pos_of_sineCoeffs` — each increment has positive energy for `ε ≠ 0`
  and `S ≠ R`.
* `HVecTuple.integral_M_last_sq_pos_of_sineCoeffs_of_ne`,
  `HVecTuple.integral_M_last_sq_pos_of_sineCoeffs'` — `E|M_N|² > 0` under the nondegeneracy
  condition.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver
  Dissertation.OneStep Dissertation.WellPosedness.Enlarged
open Dissertation.Aposteriori (expRemainder expRemainderC expRemainder_succ
  expRemainderC_succ norm_expRemainderC_le_of_norm_le)

/-- The norm of `e^{ix}` is one. -/
private theorem norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ

/-! ### The exponential remainder of order two -/

/-- **Strict domination of the complex exponential remainder of order two.** For `|z| ≤ x` and
`z ≠ x`, `|E₂(z)| < E₂(x)`, with `E₂(z) = e^z − 1 − z`. -/
theorem norm_expRemainderC_two_lt {z : ℂ} {x : ℝ} (hzx : ‖z‖ ≤ x) (hne : z ≠ x) :
    ‖expRemainderC 2 z‖ < expRemainder 2 x := by
  have hx : 0 ≤ x := (norm_nonneg z).trans hzx
  have hC : expRemainderC 2 z = z ^ 2 * (3 + z) / 6 + expRemainderC 4 z := by
    rw [expRemainderC_succ 2, expRemainderC_succ 3]
    norm_num [Nat.factorial]
    ring
  have hR : expRemainder 2 x = x ^ 2 * (3 + x) / 6 + expRemainder 4 x := by
    rw [expRemainder_succ 2, expRemainder_succ 3]
    norm_num [Nat.factorial]
    ring
  have h4 : ‖expRemainderC 4 z‖ ≤ expRemainder 4 x := norm_expRemainderC_le_of_norm_le hzx 4
  have hn2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hm2 : ‖3 + z‖ ^ 2 = (3 + z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im]
    norm_num
    ring
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hm : ‖3 + z‖ ≤ 3 + ‖z‖ :=
    (norm_add_le _ _).trans (le_of_eq (by norm_num))
  have hcub : ‖z‖ ^ 2 * ‖3 + z‖ < x ^ 2 * (3 + x) := by
    rcases hzx.lt_or_eq with hlt | heq
    · have h1 : ‖z‖ ^ 2 < x ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg z) two_ne_zero
      calc ‖z‖ ^ 2 * ‖3 + z‖ ≤ ‖z‖ ^ 2 * (3 + x) := by gcongr; linarith
        _ < x ^ 2 * (3 + x) := mul_lt_mul_of_pos_right h1 (by linarith)
    · have hxpos : 0 < x := by
        rcases hx.lt_or_eq with h | h
        · exact h
        · exfalso
          apply hne
          rw [← h] at heq ⊢
          rw [norm_eq_zero.mp heq, Complex.ofReal_zero]
      have hre' : z.re < x := by
        rcases (hre.trans heq.le).lt_or_eq with h | h
        · exact h
        · exfalso
          apply hne
          have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
          exact Complex.ext (by simp [h]) (by simp [him])
      have hm' : ‖3 + z‖ < 3 + x := by
        have h3 : ‖3 + z‖ ^ 2 < (3 + x) ^ 2 := by
          rw [hm2]
          nlinarith
        nlinarith [norm_nonneg (3 + z)]
      rw [heq]
      exact mul_lt_mul_of_pos_left hm' (by positivity)
  have hnorm : ‖z ^ 2 * (3 + z) / 6‖ = ‖z‖ ^ 2 * ‖3 + z‖ / 6 := by
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hC, hR]
  calc ‖z ^ 2 * (3 + z) / 6 + expRemainderC 4 z‖
      ≤ ‖z ^ 2 * (3 + z) / 6‖ + ‖expRemainderC 4 z‖ := norm_add_le _ _
    _ < x ^ 2 * (3 + x) / 6 + expRemainder 4 x := by
      rw [hnorm]
      linarith

/-! ### The closed-form energy of a martingale increment -/

section Closed

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
  (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (ε k : ℝ)

/-- **The closed-form energy of a martingale increment of the sine-terminal benchmark**:
`(ε²/2) (|w|² E₂(τR) − ℜ(w² χ E₂(τS)))` for a rotation `w` and a second harmonic `χ`, with
`E₂(z) = e^z − 1 − z` and the second moments `R` and `S` of `(σ₀, h₀)` at frequency `k`. -/
noncomputable def sineDMEnergy (τ : ℝ) (w χ : ℂ) : ℝ :=
  ε ^ 2 / 2 * (‖w‖ ^ 2 * expRemainder 2 (τ * sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k)
    - (w ^ 2 * χ
      * expRemainderC 2 ((τ : ℂ) * sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k)).re)

/-- **A lower bound on the closed-form energy.** For `|χ| ≤ 1`,
`(ε²/2) |w|² (E₂(τR) − |E₂(τS)|)` is at most the energy. -/
theorem sineDMEnergy_ge (τ : ℝ) {w χ : ℂ} (hχ : ‖χ‖ ≤ 1) :
    ε ^ 2 / 2 * (‖w‖ ^ 2
        * (expRemainder 2 (τ * sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k)
          - ‖expRemainderC 2 ((τ : ℂ) * sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k)‖))
      ≤ sineDMEnergy ν σ₀ h₀ ε k τ w χ := by
  set Q := expRemainderC 2 ((τ : ℂ) * sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k)
    with hQ
  have hre : (w ^ 2 * χ * Q).re ≤ ‖w‖ ^ 2 * ‖Q‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have := norm_nonneg Q
    calc ‖w‖ ^ 2 * ‖χ‖ * ‖Q‖ ≤ ‖w‖ ^ 2 * 1 * ‖Q‖ := by gcongr
      _ = ‖w‖ ^ 2 * ‖Q‖ := by ring
  rw [sineDMEnergy, ← hQ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- **The closed-form energy is positive** for `τ > 0`, `ε ≠ 0`, `w ≠ 0`, `|χ| ≤ 1` and
`S ≠ R`. -/
theorem sineDMEnergy_pos {τ : ℝ} (hτ : 0 < τ) {w χ : ℂ} (hε : ε ≠ 0) (hw : w ≠ 0)
    (hχ : ‖χ‖ ≤ 1)
    (hSR : sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k
      ≠ (sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k : ℂ)) :
    0 < sineDMEnergy ν σ₀ h₀ ε k τ w χ := by
  set R := sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k with hR
  set S := sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k with hS
  have hSle : ‖S‖ ≤ R := norm_sineTailS_le_sineTailR _ _ _ _
  have hzx : ‖(τ : ℂ) * S‖ ≤ τ * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left hSle hτ.le
  have hne : (τ : ℂ) * S ≠ ((τ * R : ℝ) : ℂ) := by
    intro h
    apply hSR
    rw [Complex.ofReal_mul] at h
    exact mul_left_cancel₀ (by exact_mod_cast hτ.ne') h
  have hlt := norm_expRemainderC_two_lt hzx hne
  have hw2 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  refine lt_of_lt_of_le ?_ (sineDMEnergy_ge ν σ₀ h₀ ε k τ hχ)
  exact mul_pos hε2 (mul_pos hw2 (sub_pos.mpr hlt))

end Closed

end Dissertation.Aposteriori

/-! ### The energy of a martingale with orthogonal increments -/

namespace Dissertation.CoupledFBSDEJ.HBackwardData

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} {D : HGridDrivers μ N H}

/-- **The terminal energy of the martingale of a backward half** is the sum of the energies of
its increments: `E|M_N|² = ∑ᵢ E[(Mᵢ₊₁ − Mᵢ)²]`. -/
theorem integral_M_last_sq_eq_sum (B : HBackwardData D) :
    ∫ ω, B.M (Fin.last N) ω ^ 2 ∂μ
      = ∑ i : Fin N, ∫ ω, (B.M i.succ ω - B.M i.castSucc ω) ^ 2 ∂μ := by
  set Θ' := HGridTuple.ofHalves HForwardData.zero B with hΘ'
  have h := Θ'.isNodeMartingaleDifference_dMv.norm_cum_sq D.mono (Fin.last N)
  have hcum : cum Θ'.dMv (Fin.last N) = Θ'.Mv (Fin.last N) := by
    unfold HGridTuple.dMv
    rw [cum_telescope (fun k => Θ'.Mv k), Θ'.Mv_zero, sub_zero]
  rw [hcum, cum_last] at h
  have hM : ‖Θ'.Mv (Fin.last N)‖ ^ 2 = ∫ ω, B.M (Fin.last N) ω ^ 2 ∂μ := norm_toLp_sq _
  have hR : ∀ i, ‖Θ'.dMv i‖ ^ 2 = ∫ ω, (B.M i.succ ω - B.M i.castSucc ω) ^ 2 ∂μ := fun i => by
    unfold HGridTuple.dMv HGridTuple.Mv
    rw [← MemLp.toLp_sub, norm_toLp_sq]
    rfl
  rw [← hM, h]
  exact Finset.sum_congr rfl fun i _ => hR i

end Dissertation.CoupledFBSDEJ.HBackwardData

/-! ### The energy of the martingale of an exact solution -/

namespace Dissertation.CoupledFBSDEJ.HVecTuple

open Dissertation.Aposteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {T : ℝ} {N : ℕ} {β₂ a ε k : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {D : LevyDriver.{u, v, w} P 1 ν} {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
  {hτ : 0 < T / N} {Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1}

local notation "𝔇" => levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N

/-- **The energy of a martingale increment of the sine-terminal benchmark.** Every exact
solution following the benchmark on the grid drivers over the enlarged filtration, whatever its
initial value, has
`E[(Mᵢ₊₁ − Mᵢ)²] = (ε²/2) (|Ψᵢ|² E₂(τR) − ℜ(Ψᵢ² E[e^{2ikXᵢ}] E₂(τS)))`, with `τ = T / N`,
`Ψᵢ = φ(k)^{N − i}` and `E₂(z) = e^z − 1 − z`. -/
theorem integral_dM_sq_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (i : Fin N) :
    ∫ ω, ((Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω) ^ 2 ∂P
      = sineDMEnergy ν σ₀ h₀ ε k (T / N) (sineStepChar ν σ₀ h₀ (T / N) k ^ (N - (i : ℕ)))
        (∫ ω, Complex.exp (Complex.I * ((2 * k * (Θ.fwd 0).X i.castSucc ω : ℝ) : ℂ)) ∂P) := by
  have hle := (𝔇).le_ambient i.castSucc
  set φ := sineStepChar ν σ₀ h₀ (T / N) k with hφ
  set Ψ' : ℂ := φ ^ (N - ((i : ℕ) + 1)) with hΨ'
  set F : Ω → ℂ := fun ω => Complex.exp (Complex.I * ((k * (Θ.fwd 0).X i.castSucc ω : ℝ) : ℂ))
    with hF_def
  set R : Ω → ℂ := sineCellRem D σ₀ h₀ k (T / N) i with hR
  have hcexp : Continuous fun x : ℝ => Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) := by
    fun_prop
  have hF2m : StronglyMeasurable[(𝔇).ℱ i.castSucc] fun ω => F ω ^ 2 :=
    (hcexp.comp_stronglyMeasurable ((Θ.fwd 0).adapted_X i.castSucc)).pow 2
  have hR2m : StronglyMeasurable[(levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).𝒢 i]
      fun ω => R ω ^ 2 :=
    (stronglyMeasurable_sineCellRem D σ₀ h₀ k (T / N) i).pow 2
  have hRL : MemLp R 2 P := memLp_sineCellRem D σ₀ h₀ k hτ i
  have hF1 : ∀ ω, ‖F ω‖ = 1 := fun ω => norm_exp_I_mul_ofReal _
  -- the pointwise identity `(ε ℑz)² = (ε²/2) (|z|² − ℜ(z²))`
  have key : ∀ z : ℂ, (ε * z.im) ^ 2 = ε ^ 2 / 2 * (‖z‖ ^ 2 - (z ^ 2).re) := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply, sq z, Complex.mul_re]
    ring
  have hae : (fun ω => ((Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω) ^ 2)
      =ᵐ[P] fun ω => ε ^ 2 / 2 * (‖Ψ'‖ ^ 2 * ‖R ω‖ ^ 2 - (Ψ' ^ 2 * (F ω ^ 2 * R ω ^ 2)).re) := by
    filter_upwards [dM_ae_eq_sineDMbar_of_sineCoeffs hS hF i] with ω hω
    rw [hω]
    change (ε * (Ψ' * F ω * R ω).im) ^ 2 = _
    rw [key, norm_mul, norm_mul, hF1, mul_one, mul_pow]
    congr 3
    ring
  -- integrability
  have hRn : Integrable (fun ω => ‖R ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hRL.aestronglyMeasurable).1 hRL
  have hR2 : Integrable (fun ω => R ω ^ 2) P := by
    simpa only [sq, Pi.mul_def] using hRL.integrable_mul hRL
  have hFR : Integrable (fun ω => F ω ^ 2 * R ω ^ 2) P :=
    hR2.bdd_mul (c := 1) ((hF2m.mono hle).aestronglyMeasurable)
      (ae_of_all _ fun ω => by rw [norm_pow, hF1, one_pow])
  have hFRc : Integrable (fun ω => Ψ' ^ 2 * (F ω ^ 2 * R ω ^ 2)) P := hFR.const_mul _
  -- independence of the node and the cell
  have hind : IndepFun (fun ω => F ω ^ 2) (fun ω => R ω ^ 2) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right
      ((levyL2CellSigmaEnl D h𝒢₀ hind₀ hτ N).indep i).symm hR2m.measurable.comap_le)
      hF2m.measurable.comap_le
  have hFRint : ∫ ω, F ω ^ 2 * R ω ^ 2 ∂P = (∫ ω, F ω ^ 2 ∂P) * ∫ ω, R ω ^ 2 ∂P :=
    hind.integral_fun_mul_eq_mul_integral (hF2m.mono hle).aestronglyMeasurable
      hR2.aestronglyMeasurable
  have hF2 : ∫ ω, F ω ^ 2 ∂P
      = ∫ ω, Complex.exp (Complex.I * ((2 * k * (Θ.fwd 0).X i.castSucc ω : ℝ) : ℂ)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hF_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hre : ∫ ω, (Ψ' ^ 2 * (F ω ^ 2 * R ω ^ 2)).re ∂P
      = (Ψ' ^ 2 * ∫ ω, F ω ^ 2 * R ω ^ 2 ∂P).re := by
    rw [← integral_const_mul, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ hFRc]
    rfl
  have hFRre : Integrable (fun ω => (Ψ' ^ 2 * (F ω ^ 2 * R ω ^ 2)).re) P :=
    Complex.reCLM.integrable_comp hFRc
  rw [integral_congr_ae hae, integral_const_mul, integral_sub (hRn.const_mul _) hFRre,
    integral_const_mul,hre, hFRint, hF2, hR, integral_sineCellRem_sq D σ₀ h₀ k hτ i,
    integral_norm_sineCellRem_sq D σ₀ h₀ k hτ i, sineDMEnergy]
  have hpow : φ ^ (N - (i : ℕ)) = Ψ' * φ := by
    rw [hΨ', ← pow_succ]
    congr 1
    omega
  rw [hpow, norm_mul, mul_pow]
  congr 2
  · ring
  · congr 1
    ring

/-- The character of a real random variable has modulus at most one. -/
private theorem norm_integral_exp_le_one (X : Ω → ℝ) (l : ℝ) :
    ‖∫ ω, Complex.exp (Complex.I * ((l * X ω : ℝ) : ℂ)) ∂P‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun ω => (norm_exp_I_mul_ofReal _).le)).trans (by simp)

/-- **Each martingale increment of the sine-terminal benchmark has positive energy.** Every
exact solution following the benchmark, whatever its initial value, has `E[(Mᵢ₊₁ − Mᵢ)²] > 0`
at every node, for `ε ≠ 0` and `S ≠ R`. -/
theorem integral_dM_sq_pos_of_sineCoeffs (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (hε : ε ≠ 0)
    (hSR : sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k
      ≠ (sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k : ℂ)) (i : Fin N) :
    0 < ∫ ω, ((Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω) ^ 2 ∂P := by
  rw [integral_dM_sq_of_sineCoeffs hS hF i]
  exact sineDMEnergy_pos ν σ₀ h₀ ε k hτ hε (pow_ne_zero _ (Complex.exp_ne_zero _))
    (norm_integral_exp_le_one _ _) hSR

/-- **The orthogonal martingale of the sine-terminal benchmark has positive terminal energy**
for `ε ≠ 0` and `S ≠ R`: every exact solution following the benchmark on the grid drivers over
the enlarged filtration, for every number of steps and whatever its initial value, has
`E|M_N|² > 0`. -/
theorem integral_M_last_sq_pos_of_sineCoeffs_of_ne (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (hε : ε ≠ 0)
    (hSR : sineTailS ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k
      ≠ (sineTailR ν (lpCoord ν 0 h₀ : E → ℝ) (σ₀ (0, 0)) k : ℂ)) :
    0 < ∫ ω, (Θ.bwd 0).M (Fin.last N) ω ^ 2 ∂P := by
  have hN : N ≠ 0 := by
    rintro rfl
    simp at hτ
  rw [(Θ.bwd 0).integral_M_last_sq_eq_sum]
  exact Finset.sum_pos (fun i _ => integral_dM_sq_pos_of_sineCoeffs hS hF hε hSR i)
    ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩

/-- **The orthogonal martingale of the sine-terminal benchmark has positive terminal energy.**
For `ε ≠ 0`, `k ≠ 0` and either `σ₀(0, 0) ≠ 0` or `sin(k h₀)` not `ν`-almost everywhere zero,
every exact solution following the benchmark on the grid drivers over the enlarged filtration,
for every number of steps and whatever its initial value, has `E|M_N|² > 0`. -/
theorem integral_M_last_sq_pos_of_sineCoeffs' (hS : Θ.IsScheme)
    (hF : Θ.Follows (sineCoeffs ν β₂ a ε k σ₀ h₀) T) (hε : ε ≠ 0) (hk : k ≠ 0)
    (hnd : σ₀ (0, 0) ≠ 0 ∨ ¬ ∀ᵐ e ∂ν, Real.sin (k * (lpCoord ν 0 h₀ : E → ℝ) e) = 0) :
    0 < ∫ ω, (Θ.bwd 0).M (Fin.last N) ω ^ 2 ∂P :=
  integral_M_last_sq_pos_of_sineCoeffs_of_ne hS hF hε (sineTailS_ne_sineTailR h₀ _ k hk hnd)

end Dissertation.CoupledFBSDEJ.HVecTuple
