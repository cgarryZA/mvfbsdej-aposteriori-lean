/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SampledCand
import APosteriori.RegState

/-!
# The residuals of the grid sampling

Let `Θ = (X, Y, Z, U)` solve (1.1) and let `Θ̌` be its grid sampling. The identities of (1.1) give,
from time `0`,

`X_t − X_0 = ∫_0^t b_s ds + M^X_t`,   `M^X_t = ∫_0^t σ_s dW_s + ∫_0^t ∫_E γ_s(e) Ñ(ds, de)`,
`Y_t − Y_0 = −∫_0^t f_s ds + M^Y_t`,   `M^Y_t = ∫_0^t Z_s dW_s + ∫_0^t ∫_E U_s(e) Ñ(ds, de)`,

with `b, σ, f` the coefficient processes along `Θ` and `γ` the jump integrand, together with
`X_0 = ξ₀` and `Y_T = g(X_T, Law X_T)` almost surely. So the residuals of Definition 3.9 of `Θ̌`
are: `r₀ˣ = 0` for the initial datum `ξ₀` of the solution, `r_Tʸ = 0`, and the cumulative
residual paths are the cumulative drift defects plus the cumulative martingale defects,

`Cˣᵢ = (∫_0^{tᵢ₊₁} b_s ds − ∑_{j ≤ i} τ b(tⱼ, Θ̌ⱼ, Law Θ̌ⱼ))
  + (M^X_{tᵢ₊₁} − ∑_{j ≤ i} Iⱼ(σ, h)(tⱼ, Θ̌ⱼ, Law Θ̌ⱼ))`,

`Cʸᵢ = −(∫_0^{tᵢ₊₁} f_s ds − ∑_{j ≤ i} τ f(tⱼ, Θ̌ⱼ, Law Θ̌ⱼ))
  + (M^Y_{tᵢ₊₁} − ∑_{j ≤ i} Iⱼ(Žⱼ, Ǔⱼ))`,

each coordinate almost surely. The grid increments `Iⱼ` are the cell integrals of the frozen
node values (`levyL2GridDriversEnl_incr_ae_eq`), so the martingale defects are the continuous
cell integrals minus their frozen node forms.

## Main definitions

* `fwdMart`, `bwdMart` — the martingale parts `M^X`, `M^Y` of a solution.

## Main statements

* `X_sub_X_zero_ae`, `Y_sub_Y_zero_ae` — the increments
  from time `0`.
* `X_zero_ae`, `Y_horizon_ae` — the initial and terminal
  conditions.
* `sampledCand_X_zero_ae`, `sampledCand_Y_last_ae` — `r₀ˣ = 0` and `r_Tʸ = 0` for `Θ̌`.
* `resX_sampledCand_ae_eq`, `resY_sampledCand_ae_eq` — the cumulative residual paths of `Θ̌`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec APosteriori.CoupledFBSDEJ LevyStochCalc
                LevyStochCalc.Driver LevyStochCalc.BSDEJ.Solves
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

section Solution

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {C : Coeffs ν n m d}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}

/-- **The martingale part of the forward coordinate `a`** of a solution:
`M^X_t = ∫_0^t σ_{a·}(s, Θ_s, μ_s) · dW_s + ∫_0^t ∫_E γ_a(s, e) Ñ(ds, de)`. -/
noncomputable def fwdMart (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (a : Fin n)
    (t : ℝ) (ω : Ω) : ℝ :=
  Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW
      (diffusionProc P T C X Y Z U a) (h.σ_meas a) (h.σ_prog a)
      (sq_int_global_of_vanishing (fun ω _ hs => diffusionProc_of_notMem hs a ω) (h.σ_sq a)) t ω
    + Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => jumpProc T γ a s ω' e)
      (h.γ_meas a) (h.γ_prog a)
      (marked_sq_int_global_of_vanishing (fun ω _ e hs => jumpProc_of_notMem hs a ω e) (h.γ_sq a))
      t ω

/-- **The martingale part of the backward coordinate `c`** of a solution:
`M^Y_t = ∫_0^t Z_{c·, s} · dW_s + ∫_0^t ∫_E U_{c, s}(e) Ñ(ds, de)`. -/
noncomputable def bwdMart (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (c : Fin m)
    (t : ℝ) (ω : Ω) : ℝ :=
  Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW (Z c)
      (fun j => Brownian.Ito.measurable_uncurry_of_predictable (h.Z_pred c j))
      (progressivelyMeasurable_of_predictable_of_vanish (h.Z_pred c) (h.Z_vanish c))
      (sq_int_global_of_vanishing (h.Z_vanish c) (h.Z_sq c)) t ω
    + Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U c s ω' e)
      ((h.U_pred c).mono (Probability.markedPredictableSigma_le ℱ ν) le_rfl)
      (h.U_pred c).markedProgressivelyMeasurable
      (marked_sq_int_global_of_vanishing (h.U_vanish c) (h.U_sq c)) t ω

variable (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ)

/-- The martingale part of a forward coordinate vanishes at time `0`. -/
theorem fwdMart_zero_ae (a : Fin n) : fwdMart h a 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.2 fun j => Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos
      (D.W.W j) ℱ (hℱW j) (fun ω s => diffusionProc P T C X Y Z U a s ω j) (h.σ_meas a j)
      (h.σ_prog a j) _ (le_refl (0 : ℝ)),
    Poisson.Compensated.stochasticIntegral_ae_zero_of_nonpos D.N hℱN (h.γ_meas a) (h.γ_prog a)
      (marked_sq_int_global_of_vanishing (fun ω _ e hs => jumpProc_of_notMem hs a ω e)
        (h.γ_sq a)) (le_refl (0 : ℝ))] with ω h1 h2
  simp only [fwdMart, Pi.zero_apply] at h2 ⊢
  rw [h2, add_zero]
  exact Finset.sum_eq_zero fun j _ => h1 j

/-- The martingale part of a backward coordinate vanishes at time `0`. -/
theorem bwdMart_zero_ae (c : Fin m) : bwdMart h c 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.2 fun j => Brownian.Ito.stochasticIntegralBrownian_ae_zero_of_nonpos
      (D.W.W j) ℱ (hℱW j) (fun ω s => Z c s ω j)
      (Brownian.Ito.measurable_uncurry_of_predictable (h.Z_pred c j))
      (progressivelyMeasurable_of_predictable_of_vanish (h.Z_pred c) (h.Z_vanish c) j) _
      (le_refl (0 : ℝ)),
    Poisson.Compensated.stochasticIntegral_ae_zero_of_nonpos D.N hℱN
      ((h.U_pred c).mono (Probability.markedPredictableSigma_le ℱ ν) le_rfl)
      (h.U_pred c).markedProgressivelyMeasurable
      (marked_sq_int_global_of_vanishing (h.U_vanish c) (h.U_sq c)) (le_refl (0 : ℝ))]
    with ω h1 h2
  simp only [bwdMart, Pi.zero_apply] at h2 ⊢
  rw [h2, add_zero]
  exact Finset.sum_eq_zero fun j _ => h1 j

/-- **The forward increment from time `0`**: for `t ∈ [0, T]`, almost surely,
`X_{a,t} − X_{a,0} = ∫_0^t b_a(s, Θ_s, μ_s) ds + M^X_{a,t}`. -/
theorem X_sub_X_zero_ae (a : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (fun ω => X a t ω - X a 0 ω)
      =ᵐ[P] fun ω => (∫ s in Set.Icc 0 t, driftProc P T C X Y Z U a ω s) + fwdMart h a t ω := by
  obtain ⟨M, hMae, -, hid⟩ := h.fwd a
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  filter_upwards [hid, hMae t ht, hMae 0 h0, fwdMart_zero_ae h a] with ω hω hMt hM0 hz
  rw [hω t ht, hω 0 h0, hMt, hM0, Set.Icc_self, setIntegral_measure_zero _
    Real.volume_singleton]
  simp only [fwdMart, Pi.zero_apply] at hz ⊢
  linear_combination -hz

/-- **The backward increment from time `0`**: for `t ∈ [0, T]`, almost surely,
`Y_{c,t} − Y_{c,0} = −∫_0^t f_c(s, Θ_s, μ_s) ds + M^Y_{c,t}`. -/
theorem Y_sub_Y_zero_ae (c : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (fun ω => Y c t ω - Y c 0 ω)
      =ᵐ[P] fun ω => -(∫ s in Set.Icc 0 t, driverProc P T C X Y Z U c ω s) + bwdMart h c t ω := by
  obtain ⟨M, hMae, -, hid⟩ := h.bwd c
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  filter_upwards [hid, hMae t ht, hMae 0 h0, bwdMart_zero_ae h c,
    ae_mem_integrablePaths (h.f_meas c) (h.f_sq c)] with ω hω hMt hM0 hz hint
  have hsplit : ∫ s in Set.Icc 0 T, driverProc P T C X Y Z U c ω s
      = (∫ s in Set.Ico 0 t, driverProc P T C X Y Z U c ω s)
        + ∫ s in Set.Icc t T, driverProc P T C X Y Z U c ω s := by
    have hdisj : Disjoint (Set.Ico (0 : ℝ) t) (Set.Icc t T) :=
      (Set.Iio_disjoint_Ici le_rfl).mono Set.Ico_subset_Iio_self Set.Icc_subset_Ici_self
    rw [← Set.Ico_union_Icc_eq_Icc ht.1 ht.2, setIntegral_union hdisj measurableSet_Icc
      (hint.mono_set fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩)
      (hint.mono_set (Set.Icc_subset_Icc ht.1 le_rfl))]
  rw [hω t ht, hω 0 h0, hMt, hM0, hsplit, setIntegral_congr_set Ico_ae_eq_Icc]
  simp only [bwdMart, Pi.zero_apply] at hz ⊢
  linear_combination -hz

include h in
/-- **The initial condition**: `X_{a,0} = ξ₀_a` almost surely. -/
theorem X_zero_ae (a : Fin n) (hT : 0 ≤ T) : X a 0 =ᵐ[P] ξ₀ a := by
  obtain ⟨M, hMae, -, hid⟩ := h.fwd a
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  filter_upwards [hid, hMae 0 h0, fwdMart_zero_ae h a] with ω hω hM0 hz
  rw [hω 0 h0, hM0, Set.Icc_self, setIntegral_measure_zero _
    Real.volume_singleton]
  simp only [fwdMart, Pi.zero_apply] at hz ⊢
  linear_combination hz

include h in
/-- **The terminal condition**: `Y_{c,T} = g(X_T, Law X_T)_c` almost surely. -/
theorem Y_horizon_ae (c : Fin m) (hT : 0 ≤ T) :
    Y c T =ᵐ[P] terminalVal P T C X c := by
  obtain ⟨M, -, -, hid⟩ := h.bwd c
  have hT' : T ∈ Set.Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  filter_upwards [hid] with ω hω
  rw [hω T hT', Set.Icc_self, setIntegral_measure_zero _
    Real.volume_singleton]
  ring

end Solution

/-! ### The residuals of the grid sampling -/

section Sampled

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N)

/-- **`r₀ˣ = 0` for the grid sampling**: `X̌₀ = X_0 = ξ₀` almost surely. -/
theorem sampledCand_X_zero_ae (a : Fin n) : (sampledCand h hτ).X a 0 =ᵐ[P] ξ₀ a := by
  change X a (gridPt T N 0) =ᵐ[P] ξ₀ a
  rw [gridPt_zero]
  exact X_zero_ae h.toPaperWeakSolution a (pos_of_div_pos hτ).le

/-- **`r_Tʸ = 0` for the grid sampling**: `Y̌_N = Y_T = g(X_T, Law X_T)` almost surely, the
terminal value of `Θ̌` read at its own law. -/
theorem sampledCand_Y_last_ae (c : Fin m) :
    (sampledCand h hτ).Y c (Fin.last N) =ᵐ[P] (sampledCand h hτ).toTuple.evalG C c := by
  have hN : N ≠ 0 := by
    rintro rfl
    simp at hτ
  change Y c (gridPt T N (Fin.last N : ℕ)) =ᵐ[P] _
  rw [Fin.val_last, gridPt_self T hN, evalG_sampledCand]
  exact Y_horizon_ae h.toPaperWeakSolution c (pos_of_div_pos hτ).le

/-- **The forward residual path of the grid sampling**: almost surely,
`Cˣᵢ = (∫_0^{tᵢ₊₁} b_a ds − ∑_{j ≤ i} τ b(tⱼ, Θ̌ⱼ, Law Θ̌ⱼ)_a)
  + (M^X_{a, tᵢ₊₁} − ∑_{j ≤ i} Iⱼ (σ_{a·}, h_a)(tⱼ, Θ̌ⱼ, Law Θ̌ⱼ))`. -/
theorem resX_sampledCand_ae_eq (i : Fin N) (a : Fin n) :
    (sampledCand h hτ).resX C T i a =ᵐ[P] fun ω =>
      ((∫ s in Set.Icc 0 (gridPt T N (i + 1)), driftProc P T C X Y Z U a ω s)
        - cum (fun j => T / N * (sampledCand h hτ).toTuple.evalB C T j a ω) i.succ)
      + (fwdMart h.toPaperWeakSolution a (gridPt T N (i + 1)) ω
        - cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j
            ((sampledCand h hτ).toTuple.evalS C T j a) ω) i.succ) := by
  have ht := gridPt_mem_Icc_of_le hτ (Nat.succ_le_of_lt i.isLt)
  filter_upwards [X_sub_X_zero_ae h.toPaperWeakSolution a ht] with ω hω
  change X a (gridPt T N (i.succ : ℕ)) ω - X a (gridPt T N (0 : Fin (N + 1))) ω
    - cum (fun j => T / N * (sampledCand h hτ).toTuple.evalB C T j a ω
      + (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j
        ((sampledCand h hτ).toTuple.evalS C T j a) ω) i.succ = _
  rw [cum_add, Fin.val_succ, Fin.val_zero, gridPt_zero]
  linear_combination hω

/-- **The backward residual path of the grid sampling**: almost surely,
`Cʸᵢ = −(∫_0^{tᵢ₊₁} f_c ds − ∑_{j ≤ i} τ f(tⱼ, Θ̌ⱼ, Law Θ̌ⱼ)_c)
  + (M^Y_{c, tᵢ₊₁} − ∑_{j ≤ i} Iⱼ (Ž_{c·,j}, Ǔ_{c,j}))`. -/
theorem resY_sampledCand_ae_eq (i : Fin N) (c : Fin m) :
    (sampledCand h hτ).resY C T i c =ᵐ[P] fun ω =>
      -((∫ s in Set.Icc 0 (gridPt T N (i + 1)), driverProc P T C X Y Z U c ω s)
        - cum (fun j => T / N * (sampledCand h hτ).toTuple.evalF C T j c ω) i.succ)
      + (bwdMart h.toPaperWeakSolution c (gridPt T N (i + 1)) ω
        - cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j
            ((sampledCand h hτ).Z c j) ω) i.succ) := by
  have ht := gridPt_mem_Icc_of_le hτ (Nat.succ_le_of_lt i.isLt)
  filter_upwards [Y_sub_Y_zero_ae h.toPaperWeakSolution c ht] with ω hω
  change Y c (gridPt T N (i.succ : ℕ)) ω - Y c (gridPt T N (0 : Fin (N + 1))) ω
    + cum (fun j => T / N * (sampledCand h hτ).toTuple.evalF C T j c ω
      - (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j ((sampledCand h hτ).Z c j) ω) i.succ
    - 0 = _
  rw [cum_sub, Fin.val_succ, Fin.val_zero, gridPt_zero]
  linear_combination hω

end Sampled

end APosteriori
