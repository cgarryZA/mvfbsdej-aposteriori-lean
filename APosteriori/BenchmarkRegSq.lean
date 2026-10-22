/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkInfActivity

/-!
# The integrand part of the path-regularity modulus of the linear benchmark is `O(τ²)`

For a process that agrees almost everywhere with a deterministic `K`-Lipschitz function `v` of
the time, the conditional cell average minimises the cell energy, so each cell defect is at most
`∫_{t_i}^{t_{i+1}} ‖v(s) − v(t_i)‖² ds ≤ (K τ)² τ`, and the `N = T / τ` cells sum to

`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ K² T τ²`.

The integrands of every solution of the linear benchmark of §8.1.1 of the a-posteriori paper in
the class `𝒮` are the deterministic feedbacks `Z_s = A(s) σ₀`, `U_s = A(s) h₀` with the gain
`A = (I + β₁ S)⁻¹ P` Lipschitz on `[0, T]`, so the integrand part of `Reg(τ)`,

`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²_{L²(ν)}) ds`,

is `O(τ²)` (Proposition 8.2 (i)). The jump channel is measured in `L²(ν)`, and `ν` is only
σ-finite.

## Main statements

* `cellDefect_le_of_lipschitzOnWith_sq` — the cell defect of a Lipschitz function of the time is
  at most `K² T τ²`.
* `SolutionS.regIntegrand_bench_le_sq`, `SolutionSEnl.regIntegrand_bench_le_sq` — the integrand
  part of `Reg(T / N)` of the linear benchmark is at most `C (T / N)²`.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.Enlarged

/-! ### The cell defect of a Lipschitz function of the time -/

section CellDefect

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {V : Ω → ℝ → H} {T : ℝ} {N : ℕ}

/-- **The cell defect of a Lipschitz feedback is `O(τ²)`**: for `T ≥ 0` and `V` jointly strongly
measurable of finite energy on `[0, T]` with `V_s(ω) = v(s)` for almost every
`(ω, s) ∈ Ω × [0, T]`, `v` being `K`-Lipschitz on `[0, T]`,
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ K² T τ²`, `τ = T / N`. -/
theorem cellDefect_le_of_lipschitzOnWith_sq (hT : 0 ≤ T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {v : ℝ → H} {K : ℝ≥0}
    (hv : LipschitzOnWith K v (Set.Icc 0 T))
    (hVv : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))), V p.1 p.2 = v p.2) :
    cellDefect ℱ P T N V ≤ (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal T * ENNReal.ofReal (T / N) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cellDefect]
  set τ := T / N with hτ_def
  have hae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), V ω s = v s :=
    Measure.ae_ae_of_ae_prod hVv
  have hcell : ∀ i ∈ Finset.range N,
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ((K : ℝ≥0∞) * ENNReal.ofReal τ) ^ 2 * ENNReal.ofReal τ := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hsub := Icc_gridPt_subset hT hi'
    have hti : gridPt T N i ∈ Set.Icc 0 T := ⟨gridPt_nonneg hT N i, gridPt_le hT hi'.le⟩
    refine (lintegral_cell_sq_le (ℱ := ℱ) hV ((lintegral_cell_le_horizon hT hi' V).trans_lt hq)
      (A := fun _ => v (gridPt T N i)) stronglyMeasurable_const.aestronglyMeasurable
      (memLp_const _)).trans ?_
    calc ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖V ω s - v (gridPt T N i)‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ _ω, ∫⁻ _s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ((K : ℝ≥0∞) * ENNReal.ofReal τ) ^ 2 ∂volume ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with ω hω
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hω,
            ae_restrict_mem measurableSet_Icc] with s hs hsc
          rw [hs, ← edist_eq_enorm_sub]
          refine pow_le_pow_left' ((hv (hsub hsc) hti).trans ?_) 2
          refine mul_le_mul' le_rfl ?_
          rw [edist_dist, Real.dist_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_of_nonneg (sub_nonneg.mpr hsc.1)]
          have := gridPt_succ_sub T N i
          linarith [hsc.2]
      _ = ((K : ℝ≥0∞) * ENNReal.ofReal τ) ^ 2 * ENNReal.ofReal τ := by
          rw [setLIntegral_const, volume_Icc_gridPt, lintegral_const, measure_univ, mul_one]
  have hNτ : (N : ℝ≥0∞) * ENNReal.ofReal τ = ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul N.cast_nonneg, hτ_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  calc cellDefect ℱ P T N V
      ≤ ∑ _i ∈ Finset.range N, ((K : ℝ≥0∞) * ENNReal.ofReal τ) ^ 2 * ENNReal.ofReal τ :=
        Finset.sum_le_sum hcell
    _ = (K : ℝ≥0∞) ^ 2 * ((N : ℝ≥0∞) * ENNReal.ofReal τ) * ENNReal.ofReal τ ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ = (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal T * ENNReal.ofReal (T / N) ^ 2 := by
        rw [hNτ]

end CellDefect

/-! ### The integrand part of the modulus of the linear benchmark -/

section Solution

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The integrand part of the path-regularity modulus of the linear benchmark is `O(τ²)`**
(Proposition 8.2 (i) of the a-posteriori paper). For `β₁, β₂ ≥ 0`, `T > 0`, a filtration with a
cross witness and a solution `(X, Y, Z, U)` of the benchmark in the class `𝒮`, there is `C < ∞`
with, for every `N`,
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²_{L²(ν)}) ds ≤ C (T / N)²`. -/
theorem SolutionS.regIntegrand_bench_le_sq (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hsol : SolutionS D ℱ hℱW hℱN T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U γ)
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ,
      regIntegrand ℱ P ν T N Z U ≤ C * ENNReal.ofReal (T / N) ^ 2 := by
  obtain ⟨KZ, hKZ⟩ := exists_lipschitzOnWith_GZ_benchGain (G := G) (T := T) hβ₁ hβ₂ σ₀
  obtain ⟨KU, hKU⟩ := exists_lipschitzOnWith_GU_benchGain (G := G) (T := T) hβ₁ hβ₂ h₀
  obtain ⟨hZ, hU⟩ := hsol.bench_feedback hβ₁ hβ₂ 𝒲 hT
  refine ⟨((KZ : ℝ≥0∞) ^ 2 + (KU : ℝ≥0∞) ^ 2) * ENNReal.ofReal T, by finiteness, fun N => ?_⟩
  have hIZ := cellDefect_le_of_lipschitzOnWith_sq (ℱ := ℱ) (N := N) hT.le
    (stronglyMeasurable_zMat_of_tuple hsol.toPaperWeakTuple)
    (zMat_energy_lt_top hsol.toPaperWeakTuple) hKZ hZ
  have hIU := cellDefect_le_of_lipschitzOnWith_sq (ℱ := ℱ) (N := N) hT.le
    (stronglyMeasurable_uFib_of_tuple hsol.toPaperWeakTuple)
    (uFib_energy_lt_top hsol.toPaperWeakTuple) hKU hU
  rw [regIntegrand_eq hsol.toPaperWeakTuple]
  refine (add_le_add hIZ hIU).trans (le_of_eq ?_)
  ring

/-- **The integrand part of the path-regularity modulus of the linear benchmark over the
initially enlarged filtration is `O(τ²)`**: for `β₁, β₂ ≥ 0`, `T > 0` and a solution in `𝒮` over
`enlJoint 𝒢₀ D h𝒢₀`, there is `C < ∞` with the integrand part of `Reg(T / N)` at most
`C (T / N)²` for every `N`. -/
theorem SolutionSEnl.regIntegrand_bench_le_sq {h𝒢₀ : 𝒢₀ ≤ mΩ}
    {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hsol : SolutionSEnl D h𝒢₀ hind₀ T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U γ)
    (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ,
      regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U ≤ C * ENNReal.ofReal (T / N) ^ 2 :=
  SolutionS.regIntegrand_bench_le_sq hβ₁ hβ₂ hsol (crossWitnessEnl D h𝒢₀ hind₀) hT

end Solution

end APosteriori
