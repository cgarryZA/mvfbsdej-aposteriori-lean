/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.SampledResidual
import Dissertation.Aposteriori.SampledChannels

/-!
# The residual paths of the grid sampling, coordinate by coordinate

Let `Θ̌` be the grid sampling of a solution `Θ` in `𝒮` over the enlarged filtration, at the grid
drivers `levyL2GridDriversEnl` with step `τ = T / N`. By the residual identities, the drift
defect and the cumulative martingale defect of the grid increments, each cumulative residual path
of `Θ̌` has, coordinatewise,

`𝔼|Cˣ_{i,a}|² ≤ 2 T ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |b_{a,s} − b̌_{a,j}|² ds
  + 4 ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |σ_{a·,s} − σ̌_{a·,j}|² ds
  + 4 ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} ‖γ_{a,s} − ȟ_{a,j}‖²_{L²(ν)} ds`,

`𝔼|Cʸ_{i,c}|² ≤ 2 T ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |f_{c,s} − f̌_{c,j}|² ds
  + 4 ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |Z_{c·,s} − Ž_{c·,j}|² ds
  + 4 ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} ‖U_{c,s} − Ǔ_{c,j}‖²_{L²(ν)} ds`,

with `ψ̌ⱼ = ψ(tⱼ, Θ̌ⱼ, Law Θ̌ⱼ)` the coefficients along `Θ̌` at its own laws, `b, σ, f` the
coefficient processes along `Θ` and `γ` its jump integrand.

## Main statements

* `lintegral_resX_sampledCand_le` — the forward residual path.
* `lintegral_resY_sampledCand_le` — the backward residual path.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Enlarged
  Dissertation.WellPosedness.Spec Dissertation.CoupledFBSDEJ LevyStochCalc LevyStochCalc.Driver
  LevyStochCalc.BSDEJ.Solves
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L : ℝ} {N : ℕ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N) (hJ : JointBorel T C)
  (hL : ∀ i < N, DiagonalLipschitzHAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt T N i) L C)

/-- A cumulative sum of measurable functions is measurable. -/
theorem measurable_cum {F : Fin N → Ω → ℝ} (hF : ∀ j, Measurable (F j)) (k : Fin (N + 1)) :
    Measurable fun ω => cum (fun j => F j ω) k := by
  unfold cum
  exact Finset.measurable_sum _ fun j _ => hF _

include hJ hL in
/-- **The forward residual path of the grid sampling, coordinatewise.** -/
theorem lintegral_resX_sampledCand_le (i : Fin N) (a : Fin n) :
    ∫⁻ ω, ‖(sampledCand h hτ).resX C T i a ω‖ₑ ^ 2 ∂P
      ≤ 2 * (ENNReal.ofReal T * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j)
          (gridPt T N (j + 1)), ‖driftProc P T C X Y Z U a ω s
            - (sampledCand h hτ).toTuple.evalB C T j a ω‖ₑ ^ 2 ∂volume ∂P)
        + 2 * (2 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
            ∑ l, ‖diffusionProc P T C X Y Z U a s ω l
              - ((sampledCand h hτ).toTuple.evalS C T j a ω).fst l‖ₑ ^ 2 ∂volume ∂P
          + 2 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)), ∫⁻ e,
            ‖jumpProc T γ a s ω e - ((sampledCand h hτ).toTuple.evalS C T j a ω).snd e‖ₑ ^ 2
              ∂ν ∂volume ∂P) := by
  have hw := h.toPaperWeakSolution
  have hT := pos_of_div_pos hτ
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ (N := N)
  set Θ := (sampledCand h hτ).toTuple with hΘ
  set A : Ω → ℝ := fun ω => (∫ s in Set.Icc 0 (gridPt T N (i + 1)), driftProc P T C X Y Z U a ω s)
    - cum (fun j => T / N * Θ.evalB C T j a ω) i.succ with hAdef
  set B : Ω → ℝ := fun ω => fwdMart hw a (gridPt T N (i + 1)) ω
    - cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (Θ.evalS C T j a) ω)
      i.succ with hBdef
  have hbm : ∀ j, Measurable (Θ.evalB C T j a) := fun j =>
    ((HVecTuple.adapted_evalB (Θ := Θ) hT.le hJ j a).mono
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _)).measurable
  have hAm : AEMeasurable (fun ω => 2 * ‖A ω‖ₑ ^ 2) P :=
    (((((h.b_meas a).stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Set.Icc 0 (gridPt T N (i + 1))))).measurable.sub
      (measurable_cum (fun j => (hbm j).const_mul (T / N)) i.succ)).enorm.pow_const 2
        ).const_mul 2).aemeasurable
  -- the drift defect
  have hA : ∫⁻ ω, ‖A ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal T * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc
      (gridPt T N j) (gridPt T N (j + 1)), ‖driftProc P T C X Y Z U a ω s
        - Θ.evalB C T j a ω‖ₑ ^ 2 ∂volume ∂P := by
    have hmeas : ∀ j : Fin N, Measurable fun ω => ∫⁻ s in Set.Icc (gridPt T N j)
        (gridPt T N (j + 1)), ‖driftProc P T C X Y Z U a ω s - Θ.evalB C T j a ω‖ₑ ^ 2 :=
      fun j => (((h.b_meas a).sub ((hbm j).comp measurable_fst)).enorm.pow_const 2
        ).lintegral_prod_right'
    rw [← lintegral_finsetSum _ fun j _ => hmeas j, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_integrablePaths (h.b_meas a) (h.b_sq a)] with ω hω
    exact enorm_integral_sub_cum_le hT.le hω (fun j => Θ.evalB C T j a ω) i.succ
  -- the martingale defect
  have hB := lintegral_sq_integrals_sub_cum_incr_le D h𝒢₀ hind₀ hτ
    (diffusionProc P T C X Y Z U a) (h.σ_meas a) (h.σ_prog a)
    (sq_int_global_of_vanishing (fun ω _ hs => diffusionProc_of_notMem hs a ω) (h.σ_sq a))
    (fun ω' s e => jumpProc T γ a s ω' e) (h.γ_meas a) (h.γ_prog a)
    (marked_sq_int_global_of_vanishing (fun ω _ e hs => jumpProc_of_notMem hs a ω e) (h.γ_sq a))
    (fun j => Θ.evalS C T j a) (fun j => HVecTuple.memLp_evalS (Θ := Θ) hT.le hJ hD hL j a)
    (fun j => HVecTuple.adapted_evalS (Θ := Θ) hT.le hJ j a) i.succ
  calc ∫⁻ ω, ‖(sampledCand h hτ).resX C T i a ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * ‖A ω‖ₑ ^ 2 + 2 * ‖B ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [resX_sampledCand_ae_eq h hτ i a] with ω hω
        rw [hω]
        exact enorm_add_sq_le _ _
    _ = 2 * ∫⁻ ω, ‖A ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖B ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left' hAm, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _ := by
        gcongr
        exact hB

include hJ in
/-- **The backward residual path of the grid sampling, coordinatewise.** -/
theorem lintegral_resY_sampledCand_le (i : Fin N) (c : Fin m) :
    ∫⁻ ω, ‖(sampledCand h hτ).resY C T i c ω‖ₑ ^ 2 ∂P
      ≤ 2 * (ENNReal.ofReal T * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j)
          (gridPt T N (j + 1)), ‖driverProc P T C X Y Z U c ω s
            - (sampledCand h hτ).toTuple.evalF C T j c ω‖ₑ ^ 2 ∂volume ∂P)
        + 2 * (2 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)),
            ∑ l, ‖Z c s ω l - ((sampledCand h hτ).Z c j ω).fst l‖ₑ ^ 2 ∂volume ∂P
          + 2 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N j) (gridPt T N (j + 1)), ∫⁻ e,
            ‖U c s ω e - ((sampledCand h hτ).Z c j ω).snd e‖ₑ ^ 2 ∂ν ∂volume ∂P) := by
  have hw := h.toPaperWeakSolution
  have hT := pos_of_div_pos hτ
  set Θ := (sampledCand h hτ).toTuple with hΘ
  set A : Ω → ℝ := fun ω => -((∫ s in Set.Icc 0 (gridPt T N (i + 1)),
    driverProc P T C X Y Z U c ω s) - cum (fun j => T / N * Θ.evalF C T j c ω) i.succ) with hAdef
  set B : Ω → ℝ := fun ω => bwdMart hw c (gridPt T N (i + 1)) ω
    - cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j
      ((sampledCand h hτ).Z c j) ω) i.succ with hBdef
  have hfm : ∀ j, Measurable (Θ.evalF C T j c) := fun j =>
    ((HVecTuple.adapted_evalF (Θ := Θ) hT.le hJ j c).mono
      ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _)).measurable
  have hAm : AEMeasurable (fun ω => 2 * ‖A ω‖ₑ ^ 2) P :=
    ((((((h.f_meas c).stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Set.Icc 0 (gridPt T N (i + 1))))).measurable.sub
      (measurable_cum (fun j => (hfm j).const_mul (T / N)) i.succ)).neg).enorm.pow_const 2
        ).const_mul 2).aemeasurable
  have hA : ∫⁻ ω, ‖A ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal T * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc
      (gridPt T N j) (gridPt T N (j + 1)), ‖driverProc P T C X Y Z U c ω s
        - Θ.evalF C T j c ω‖ₑ ^ 2 ∂volume ∂P := by
    have hmeas : ∀ j : Fin N, Measurable fun ω => ∫⁻ s in Set.Icc (gridPt T N j)
        (gridPt T N (j + 1)), ‖driverProc P T C X Y Z U c ω s - Θ.evalF C T j c ω‖ₑ ^ 2 :=
      fun j => (((h.f_meas c).sub ((hfm j).comp measurable_fst)).enorm.pow_const 2
        ).lintegral_prod_right'
    rw [← lintegral_finsetSum _ fun j _ => hmeas j, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_integrablePaths (h.f_meas c) (h.f_sq c)] with ω hω
    rw [hAdef]
    simp only [enorm_neg]
    exact enorm_integral_sub_cum_le hT.le hω (fun j => Θ.evalF C T j c ω) i.succ
  have hB := lintegral_sq_integrals_sub_cum_incr_le D h𝒢₀ hind₀ hτ (Z c)
    (fun j => Brownian.Ito.measurable_uncurry_of_predictable (h.Z_pred c j))
    (progressivelyMeasurable_of_predictable_of_vanish (h.Z_pred c) (h.Z_vanish c))
    (sq_int_global_of_vanishing (h.Z_vanish c) (h.Z_sq c)) (fun ω' s e => U c s ω' e)
    ((h.U_pred c).mono (Probability.markedPredictableSigma_le _ ν) le_rfl)
    (h.U_pred c).markedProgressivelyMeasurable
    (marked_sq_int_global_of_vanishing (h.U_vanish c) (h.U_sq c))
    (fun j => (sampledCand h hτ).Z c j) (fun j => (sampledCand h hτ).memLp_Z c j)
    (fun j => (sampledCand h hτ).adapted_Z c j) i.succ
  calc ∫⁻ ω, ‖(sampledCand h hτ).resY C T i c ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * ‖A ω‖ₑ ^ 2 + 2 * ‖B ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [resY_sampledCand_ae_eq h hτ i c] with ω hω
        rw [hω]
        exact enorm_add_sq_le _ _
    _ = 2 * ∫⁻ ω, ‖A ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖B ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left' hAm, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _ := by
        gcongr
        exact hB

end Dissertation.Aposteriori
