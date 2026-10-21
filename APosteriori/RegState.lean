/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.LegIncrements
import APosteriori.Reg

/-!
# The state part of the path-regularity modulus vanishes

For a solution `Θ = (X, Y, Z, U)` of the system in `ℍ²_weak`, the identities of (1.1) give on
`[t_i, t]`

`X_t − X_{t_i} = ∫_{t_i}^t b_s ds + ∫_{t_i}^t σ_s dW_s + ∫_{t_i}^t ∫_E γ_s(e) Ñ(ds, de)`,
`Y_t − Y_{t_i} = −∫_{t_i}^t f_s ds + ∫_{t_i}^t Z_s dW_s + ∫_{t_i}^t ∫_E U_s(e) Ñ(ds, de)`,

with `b, σ, f` the coefficient processes along `Θ` and `γ` the jump integrand. By the
Cauchy–Schwarz inequality on the drifts and the isometries of the stochastic legs, coordinatewise,

`𝔼|X_{i,t} − X_{i,t_i}|² ≤ 3 [(t − t_i) 𝔼 ∫_{t_i}^t |b_i|² + d ∑_j 𝔼 ∫_{t_i}^t |σ_{ij}|²
  + 𝔼 ∫_{t_i}^t ∫_E |γ_i|² ν(de) ds]`,

and likewise for `Y` with `f, Z, U`. So the state part of `Reg` is at most a constant times the
largest integral over a cell of the energy density `g(s) = 𝔼[|b_s|² + |σ_s|²_F + ‖γ_s‖²_{L²(ν)} +
|f_s|² + |Z_s|²_F + ‖U_s‖²_{L²(ν)}]`, which lies in `L¹(0, T)` by the finite energies of the
coefficient processes along `Θ` and of the integrands. The cells have length `T / N → 0`, so by
the absolute continuity of the integral the state part vanishes.

The factor `d` comes from the Cauchy–Schwarz inequality over the `d` Brownian coordinates, which
bounds the Brownian leg by the one-dimensional isometries without the orthogonality of the
coordinate integrals.

## Main definitions

* `coeffDensity` — the pointwise energy density
  `|b|² + |σ|²_F + ‖γ‖²_{L²(ν)} + |f|² + |Z|²_F + ‖U‖²_{L²(ν)}` along a solution.

## Main statements

* `lintegral_X_sub_sq_le`, `lintegral_Y_sub_sq_le` — the increment bounds, coordinatewise.
* `lintegral_state_sub_sq_le` — the increment bound for the two states, by the energy density.
* `tendsto_regState` — the state part of the path-regularity modulus vanishes.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.BrownianPoisson
  LevyStochCalc LevyStochCalc.BSDEJ.Solves

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ} {C : Coeffs ν n m d} {X : Fin n → ℝ → Ω → ℝ}
  {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
  {γ : Fin n → ℝ → Ω → E → ℝ} {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- `𝔼[3 (x + y + z)] = 3 (𝔼 x + 𝔼 y + 𝔼 z)` for almost everywhere measurable `x, y`. -/
theorem lintegral_three_mul_add {x y z : Ω → ℝ≥0∞} (hx : AEMeasurable x P)
    (hy : AEMeasurable y P) :
    ∫⁻ ω, 3 * (x ω + y ω + z ω) ∂P = 3 * (∫⁻ ω, x ω ∂P + ∫⁻ ω, y ω ∂P + ∫⁻ ω, z ω ∂P) := by
  have hxy : AEMeasurable (fun ω => x ω + y ω) P := hx.add hy
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hxy, lintegral_add_left' hx]

/-- **The forward increment bound**: for a solution in `ℍ²_weak` and `0 ≤ a ≤ t ≤ T`,
`𝔼|X_{i,t} − X_{i,a}|² ≤ 3 [(t − a) 𝔼 ∫_a^t |b_i|² + d ∑_j 𝔼 ∫_a^t |σ_{ij}|² +
𝔼 ∫_a^t ∫_E |γ_i|² ν(de) ds]`. -/
theorem lintegral_X_sub_sq_le (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (i : Fin n)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T) :
    ∫⁻ ω, ‖X i t ω - X i a ω‖ₑ ^ 2 ∂P
      ≤ 3 * (ENNReal.ofReal (t - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a t,
            ‖driftProc P T C X Y Z U i ω s‖ₑ ^ 2 ∂volume ∂P
          + d * ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc a t,
            ‖diffusionProc P T C X Y Z U i s ω j‖ₑ ^ 2 ∂volume ∂P
          + ∫⁻ ω, ∫⁻ s in Set.Icc a t, ∫⁻ e, ‖jumpProc T γ i s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P) := by
  obtain ⟨M, hMae, -, hid⟩ := h.fwd i
  have hta : a ∈ Set.Icc (0 : ℝ) T := ⟨ha, hat.trans htT⟩
  have htt : t ∈ Set.Icc (0 : ℝ) T := ⟨ha.trans hat, htT⟩
  have hIσb := lintegral_multidim_sub_sq_le D.W ℱ hℱW (diffusionProc P T C X Y Z U i)
    (h.σ_meas i) (h.σ_prog i)
    (sq_int_global_of_vanishing (fun ω s hs => diffusionProc_of_notMem hs i ω) (h.σ_sq i)) ha hat
  have hJb := lintegral_compensated_sub_sq_le D.N ℱ hℱN (fun ω' s e => jumpProc T γ i s ω' e)
    (h.γ_meas i) (h.γ_prog i)
    (marked_sq_int_global_of_vanishing (fun ω s e hs => jumpProc_of_notMem hs i ω e) (h.γ_sq i))
    ha hat
  have hIm : AEMeasurable (fun ω => ‖Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral
      D.W ℱ hℱW (diffusionProc P T C X Y Z U i) (h.σ_meas i) (h.σ_prog i)
      (sq_int_global_of_vanishing (fun ω s hs => diffusionProc_of_notMem hs i ω) (h.σ_sq i)) t ω
      - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral
      D.W ℱ hℱW (diffusionProc P T C X Y Z U i) (h.σ_meas i) (h.σ_prog i)
      (sq_int_global_of_vanishing (fun ω s hs => diffusionProc_of_notMem hs i ω) (h.σ_sq i)) a ω‖ₑ
        ^ 2) P :=
    (((memLp_multidimStochasticIntegral _ _ _ _ t).sub
      (memLp_multidimStochasticIntegral _ _ _ _ a)).aestronglyMeasurable.enorm).pow_const 2
  generalize Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW
    (diffusionProc P T C X Y Z U i) (h.σ_meas i) (h.σ_prog i)
    (sq_int_global_of_vanishing (fun ω s hs => diffusionProc_of_notMem hs i ω) (h.σ_sq i))
    = Iσ at hMae hIσb hIm
  generalize Poisson.Compensated.stochasticIntegral D.N ℱ hℱN
    (fun ω' s e => jumpProc T γ i s ω' e) (h.γ_meas i) (h.γ_prog i)
    (marked_sq_int_global_of_vanishing (fun ω s e hs => jumpProc_of_notMem hs i ω e) (h.γ_sq i))
    = J at hid hJb
  have hbm := h.b_meas i
  have hbq := h.b_sq i
  generalize driftProc P T C X Y Z U i = b at hid hbm hbq ⊢
  have hae : ∀ᵐ ω ∂P, X i t ω - X i a ω
      = ((∫ s in Set.Icc 0 t, b ω s) - ∫ s in Set.Icc 0 a, b ω s) + (Iσ t ω - Iσ a ω)
        + (J t ω - J a ω) := by
    filter_upwards [hid, hMae t htt, hMae a hta] with ω hω hMt hMa
    rw [hω t htt, hω a hta, hMt, hMa]
    ring
  have hDm : AEMeasurable (fun ω => ‖(∫ s in Set.Icc 0 t, b ω s) - ∫ s in Set.Icc 0 a, b ω s‖ₑ ^ 2)
      P :=
    (((hbm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Icc 0 t))).sub
      (hbm.stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Icc 0 a)))).aestronglyMeasurable.enorm).pow_const 2
  calc ∫⁻ ω, ‖X i t ω - X i a ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, 3 * (‖(∫ s in Set.Icc 0 t, b ω s) - ∫ s in Set.Icc 0 a, b ω s‖ₑ ^ 2
          + ‖Iσ t ω - Iσ a ω‖ₑ ^ 2 + ‖J t ω - J a ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        rw [hω]
        exact enorm_add_add_sq_le _ _ _
    _ = 3 * (∫⁻ ω, ‖(∫ s in Set.Icc 0 t, b ω s) - ∫ s in Set.Icc 0 a, b ω s‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖Iσ t ω - Iσ a ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖J t ω - J a ω‖ₑ ^ 2 ∂P) :=
        lintegral_three_mul_add hDm hIm
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (add_le_add (add_le_add ?_ hIσb) hJb)
        calc ∫⁻ ω, ‖(∫ s in Set.Icc 0 t, b ω s) - ∫ s in Set.Icc 0 a, b ω s‖ₑ ^ 2 ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal (t - a) * ∫⁻ s in Set.Icc a t, ‖b ω s‖ₑ ^ 2 ∂volume ∂P := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_mem_integrablePaths hbm hbq] with ω hω
              exact enorm_setIntegral_Icc_sub_sq_le hω ha hat htT
          _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The backward increment bound**: for a solution in `ℍ²_weak` and `0 ≤ a ≤ t ≤ T`,
`𝔼|Y_{k,t} − Y_{k,a}|² ≤ 3 [(t − a) 𝔼 ∫_a^t |f_k|² + d ∑_j 𝔼 ∫_a^t |Z_{kj}|² +
𝔼 ∫_a^t ∫_E |U_k|² ν(de) ds]`. -/
theorem lintegral_Y_sub_sq_le (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (k : Fin m)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T) :
    ∫⁻ ω, ‖Y k t ω - Y k a ω‖ₑ ^ 2 ∂P
      ≤ 3 * (ENNReal.ofReal (t - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a t,
            ‖driverProc P T C X Y Z U k ω s‖ₑ ^ 2 ∂volume ∂P
          + d * ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc a t, ‖Z k s ω j‖ₑ ^ 2 ∂volume ∂P
          + ∫⁻ ω, ∫⁻ s in Set.Icc a t, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν ∂volume ∂P) := by
  obtain ⟨M, hMae, -, hid⟩ := h.bwd k
  have hta : a ∈ Set.Icc (0 : ℝ) T := ⟨ha, hat.trans htT⟩
  have htt : t ∈ Set.Icc (0 : ℝ) T := ⟨ha.trans hat, htT⟩
  have hIσb := lintegral_multidim_sub_sq_le D.W ℱ hℱW (Z k)
    (fun j => Brownian.Ito.measurable_uncurry_of_predictable (h.Z_pred k j))
    (progressivelyMeasurable_of_predictable_of_vanish (h.Z_pred k) (h.Z_vanish k))
    (sq_int_global_of_vanishing (h.Z_vanish k) (h.Z_sq k)) ha hat
  have hJb := lintegral_compensated_sub_sq_le D.N ℱ hℱN (fun ω' s e => U k s ω' e)
    ((h.U_pred k).mono (Probability.markedPredictableSigma_le ℱ ν) le_rfl)
    (h.U_pred k).markedProgressivelyMeasurable
    (marked_sq_int_global_of_vanishing (h.U_vanish k) (h.U_sq k)) ha hat
  have hIm : AEMeasurable (fun ω => ‖Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral
      D.W ℱ hℱW (Z k) (fun j => Brownian.Ito.measurable_uncurry_of_predictable (h.Z_pred k j))
      (progressivelyMeasurable_of_predictable_of_vanish (h.Z_pred k) (h.Z_vanish k))
      (sq_int_global_of_vanishing (h.Z_vanish k) (h.Z_sq k)) t ω
      - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral
      D.W ℱ hℱW (Z k) (fun j => Brownian.Ito.measurable_uncurry_of_predictable (h.Z_pred k j))
      (progressivelyMeasurable_of_predictable_of_vanish (h.Z_pred k) (h.Z_vanish k))
      (sq_int_global_of_vanishing (h.Z_vanish k) (h.Z_sq k)) a ω‖ₑ ^ 2) P :=
    (((memLp_multidimStochasticIntegral _ _ _ _ t).sub
      (memLp_multidimStochasticIntegral _ _ _ _ a)).aestronglyMeasurable.enorm).pow_const 2
  generalize Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW (Z k)
    (fun j => Brownian.Ito.measurable_uncurry_of_predictable (h.Z_pred k j))
    (progressivelyMeasurable_of_predictable_of_vanish (h.Z_pred k) (h.Z_vanish k))
    (sq_int_global_of_vanishing (h.Z_vanish k) (h.Z_sq k)) = Iσ at hMae hIσb hIm
  generalize Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U k s ω' e)
    ((h.U_pred k).mono (Probability.markedPredictableSigma_le ℱ ν) le_rfl)
    (h.U_pred k).markedProgressivelyMeasurable
    (marked_sq_int_global_of_vanishing (h.U_vanish k) (h.U_sq k)) = J at hid hJb
  have hfm := h.f_meas k
  have hfq := h.f_sq k
  generalize driverProc P T C X Y Z U k = f at hid hfm hfq ⊢
  have hae : ∀ᵐ ω ∂P, Y k t ω - Y k a ω
      = ((∫ s in Set.Icc t T, f ω s) - ∫ s in Set.Icc a T, f ω s) + (Iσ t ω - Iσ a ω)
        + (J t ω - J a ω) := by
    filter_upwards [hid, hMae t htt, hMae a hta] with ω hω hMt hMa
    rw [hω t htt, hω a hta, hMt, hMa]
    ring
  have hDm : AEMeasurable (fun ω => ‖(∫ s in Set.Icc t T, f ω s) - ∫ s in Set.Icc a T, f ω s‖ₑ ^ 2)
      P :=
    (((hfm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Icc t T))).sub
      (hfm.stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Icc a T)))).aestronglyMeasurable.enorm).pow_const 2
  calc ∫⁻ ω, ‖Y k t ω - Y k a ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, 3 * (‖(∫ s in Set.Icc t T, f ω s) - ∫ s in Set.Icc a T, f ω s‖ₑ ^ 2
          + ‖Iσ t ω - Iσ a ω‖ₑ ^ 2 + ‖J t ω - J a ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        rw [hω]
        exact enorm_add_add_sq_le _ _ _
    _ = 3 * (∫⁻ ω, ‖(∫ s in Set.Icc t T, f ω s) - ∫ s in Set.Icc a T, f ω s‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖Iσ t ω - Iσ a ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖J t ω - J a ω‖ₑ ^ 2 ∂P) :=
        lintegral_three_mul_add hDm hIm
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (add_le_add (add_le_add ?_ hIσb) hJb)
        calc ∫⁻ ω, ‖(∫ s in Set.Icc t T, f ω s) - ∫ s in Set.Icc a T, f ω s‖ₑ ^ 2 ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal (t - a) * ∫⁻ s in Set.Icc a t, ‖f ω s‖ₑ ^ 2 ∂volume ∂P := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_mem_integrablePaths hfm hfq] with ω hω
              exact enorm_setIntegral_horizon_sub_sq_le hω ha hat htT
          _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### The energy density -/

section Density

variable {F G : Ω → ℝ → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
/-- The expected time integral of a sum of two jointly measurable functions is finite when both
are. -/
theorem lintegral_iter_add_lt_top (hF : Measurable fun p : Ω × ℝ => F p.1 p.2) (S : Set ℝ)
    (h₁ : ∫⁻ ω, ∫⁻ s in S, F ω s ∂volume ∂P < ⊤) (h₂ : ∫⁻ ω, ∫⁻ s in S, G ω s ∂volume ∂P < ⊤) :
    ∫⁻ ω, ∫⁻ s in S, (F ω s + G ω s) ∂volume ∂P < ⊤ := by
  have hFs : ∀ ω, Measurable fun s => F ω s := fun ω => hF.comp measurable_prodMk_left
  have hFo : Measurable fun ω => ∫⁻ s in S, F ω s := hF.lintegral_prod_right'
  rw [lintegral_congr fun ω => lintegral_add_left (hFs ω) _, lintegral_add_left hFo]
  exact ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩

omit [IsProbabilityMeasure P] in
/-- The expected time integral of a finite sum of jointly measurable functions is finite when
each is. -/
theorem lintegral_iter_finsetSum_lt_top {ι : Type*} (t : Finset ι) {F : ι → Ω → ℝ → ℝ≥0∞}
    (hF : ∀ i, Measurable fun p : Ω × ℝ => F i p.1 p.2) (S : Set ℝ)
    (h : ∀ i, ∫⁻ ω, ∫⁻ s in S, F i ω s ∂volume ∂P < ⊤) :
    ∫⁻ ω, ∫⁻ s in S, ∑ i ∈ t, F i ω s ∂volume ∂P < ⊤ := by
  have hFs : ∀ i ω, Measurable fun s => F i ω s := fun i ω => (hF i).comp measurable_prodMk_left
  have hFo : ∀ i, Measurable fun ω => ∫⁻ s in S, F i ω s := fun i => (hF i).lintegral_prod_right'
  rw [lintegral_congr fun ω => lintegral_finsetSum _ fun i _ => hFs i ω,
    lintegral_finsetSum _ fun i _ => hFo i]
  exact ENNReal.sum_lt_top.mpr fun i _ => h i

variable (P ν T C X Y Z U γ) in
/-- **The energy density along a solution**: at `(ω, s)`, the sum of the squared norms
`|b_s|² + |σ_s|²_F + ‖γ_s‖²_{L²(ν)} + |f_s|² + |Z_s|²_F + ‖U_s‖²_{L²(ν)}` of the coefficient
processes, the jump integrand and the integrands. -/
noncomputable def coeffDensity (ω : Ω) (s : ℝ) : ℝ≥0∞ :=
  ∑ i, ‖driftProc P T C X Y Z U i ω s‖ₑ ^ 2
    + ∑ i, ∑ j, ‖diffusionProc P T C X Y Z U i s ω j‖ₑ ^ 2
    + ∑ i, ∫⁻ e, ‖jumpProc T γ i s ω e‖ₑ ^ 2 ∂ν
    + ∑ k, ‖driverProc P T C X Y Z U k ω s‖ₑ ^ 2
    + ∑ k, ∑ j, ‖Z k s ω j‖ₑ ^ 2
    + ∑ k, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν

theorem drift_le_coeffDensity (i : Fin n) (ω : Ω) (s : ℝ) :
    ‖driftProc P T C X Y Z U i ω s‖ₑ ^ 2 ≤ coeffDensity ν P T C X Y Z U γ ω s :=
  le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
    (Finset.single_le_sum (f := fun i => ‖driftProc P T C X Y Z U i ω s‖ₑ ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ i))))))

theorem diffusion_le_coeffDensity (i : Fin n) (j : Fin d) (ω : Ω) (s : ℝ) :
    ‖diffusionProc P T C X Y Z U i s ω j‖ₑ ^ 2 ≤ coeffDensity ν P T C X Y Z U γ ω s :=
  le_add_right (le_add_right (le_add_right (le_add_right (le_add_left
    ((Finset.single_le_sum (f := fun j => ‖diffusionProc P T C X Y Z U i s ω j‖ₑ ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖diffusionProc P T C X Y Z U i s ω j‖ₑ ^ 2)
        (fun _ _ => zero_le) (Finset.mem_univ i)))))))

theorem jump_le_coeffDensity (i : Fin n) (ω : Ω) (s : ℝ) :
    ∫⁻ e, ‖jumpProc T γ i s ω e‖ₑ ^ 2 ∂ν ≤ coeffDensity ν P T C X Y Z U γ ω s :=
  le_add_right (le_add_right (le_add_right (le_add_left
    (Finset.single_le_sum (f := fun i => ∫⁻ e, ‖jumpProc T γ i s ω e‖ₑ ^ 2 ∂ν)
      (fun _ _ => zero_le) (Finset.mem_univ i)))))

theorem driver_le_coeffDensity (k : Fin m) (ω : Ω) (s : ℝ) :
    ‖driverProc P T C X Y Z U k ω s‖ₑ ^ 2 ≤ coeffDensity ν P T C X Y Z U γ ω s :=
  le_add_right (le_add_right (le_add_left
    (Finset.single_le_sum (f := fun k => ‖driverProc P T C X Y Z U k ω s‖ₑ ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ k))))

theorem Z_le_coeffDensity (k : Fin m) (j : Fin d) (ω : Ω) (s : ℝ) :
    ‖Z k s ω j‖ₑ ^ 2 ≤ coeffDensity ν P T C X Y Z U γ ω s :=
  le_add_right (le_add_left
    ((Finset.single_le_sum (f := fun j => ‖Z k s ω j‖ₑ ^ 2) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ j, ‖Z k s ω j‖ₑ ^ 2) (fun _ _ => zero_le)
        (Finset.mem_univ k))))

theorem U_le_coeffDensity (k : Fin m) (ω : Ω) (s : ℝ) :
    ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν ≤ coeffDensity ν P T C X Y Z U γ ω s :=
  le_add_left (Finset.single_le_sum (f := fun k => ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν)
    (fun _ _ => zero_le) (Finset.mem_univ k))

/-- The energy density along a solution in `ℍ²_weak` is jointly measurable. -/
theorem measurable_coeffDensity (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) :
    Measurable fun p : Ω × ℝ => coeffDensity ν P T C X Y Z U γ p.1 p.2 := by
  have hA : Measurable fun p : Ω × ℝ => ∑ i, ‖driftProc P T C X Y Z U i p.1 p.2‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun i _ => (h.b_meas i).enorm.pow_const 2
  have hB : Measurable fun p : Ω × ℝ =>
      ∑ i, ∑ j, ‖diffusionProc P T C X Y Z U i p.2 p.1 j‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (h.σ_meas i j).enorm.pow_const 2
  have hC : Measurable fun p : Ω × ℝ => ∑ i, ∫⁻ e, ‖jumpProc T γ i p.2 p.1 e‖ₑ ^ 2 ∂ν :=
    Finset.measurable_sum _ fun i _ =>
      (((h.γ_meas i).enorm.pow_const 2).comp
        MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  have hF : Measurable fun p : Ω × ℝ => ∑ k, ‖driverProc P T C X Y Z U k p.1 p.2‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun k _ => (h.f_meas k).enorm.pow_const 2
  have hZ : Measurable fun p : Ω × ℝ => ∑ k, ∑ j, ‖Z k p.2 p.1 j‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ =>
      (measurable_Z_of_tuple h.toPaperWeakTuple k j).enorm.pow_const 2
  have hU : Measurable fun p : Ω × ℝ => ∑ k, ∫⁻ e, ‖U k p.2 p.1 e‖ₑ ^ 2 ∂ν :=
    Finset.measurable_sum _ fun k _ =>
      (((measurable_U_of_tuple h.toPaperWeakTuple k).enorm.pow_const 2).comp
        MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  exact ((((hA.add hB).add hC).add hF).add hZ).add hU

/-- **The energy density is integrable on the horizon**: for a solution in `ℍ²_weak`,
`𝔼 ∫_0^T (|b|² + |σ|²_F + ‖γ‖²_{L²(ν)} + |f|² + |Z|²_F + ‖U‖²_{L²(ν)}) ds < ∞`. -/
theorem lintegral_coeffDensity_lt_top (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, coeffDensity ν P T C X Y Z U γ ω s ∂volume ∂P < ⊤ := by
  have hbm : ∀ i, Measurable fun p : Ω × ℝ => ‖driftProc P T C X Y Z U i p.1 p.2‖ₑ ^ 2 :=
    fun i => (h.b_meas i).enorm.pow_const 2
  have hσm : ∀ i j, Measurable fun p : Ω × ℝ => ‖diffusionProc P T C X Y Z U i p.2 p.1 j‖ₑ ^ 2 :=
    fun i j => (h.σ_meas i j).enorm.pow_const 2
  have hγm : ∀ i, Measurable fun p : Ω × ℝ => ∫⁻ e, ‖jumpProc T γ i p.2 p.1 e‖ₑ ^ 2 ∂ν := fun i =>
    (((h.γ_meas i).enorm.pow_const 2).comp
      MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  have hfm : ∀ k, Measurable fun p : Ω × ℝ => ‖driverProc P T C X Y Z U k p.1 p.2‖ₑ ^ 2 :=
    fun k => (h.f_meas k).enorm.pow_const 2
  have hZm : ∀ k j, Measurable fun p : Ω × ℝ => ‖Z k p.2 p.1 j‖ₑ ^ 2 :=
    fun k j => (measurable_Z_of_tuple h.toPaperWeakTuple k j).enorm.pow_const 2
  have hUm : ∀ k, Measurable fun p : Ω × ℝ => ∫⁻ e, ‖U k p.2 p.1 e‖ₑ ^ 2 ∂ν := fun k =>
    (((measurable_U_of_tuple h.toPaperWeakTuple k).enorm.pow_const 2).comp
      MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  have hA := lintegral_iter_finsetSum_lt_top (P := P) Finset.univ hbm (Set.Icc 0 T) fun i => by
    have := h.b_sq i
    simp only [Brownian.Ito.energy, ← enorm_eq_nnnorm] at this
    exact this.lt_top
  have hB := lintegral_iter_finsetSum_lt_top (P := P) Finset.univ
    (fun i => Finset.measurable_sum _ fun j _ => hσm i j) (Set.Icc 0 T) fun i =>
      lintegral_iter_finsetSum_lt_top Finset.univ (hσm i) _ fun j => by
        have := h.σ_sq i j
        simp only [Brownian.Ito.energy, ← enorm_eq_nnnorm] at this
        exact this.lt_top
  have hC := lintegral_iter_finsetSum_lt_top (P := P) Finset.univ hγm (Set.Icc 0 T) fun i => by
    have := h.γ_sq i
    simp only [Poisson.Compensated.markedEnergy, ← enorm_eq_nnnorm] at this
    exact this.lt_top
  have hF := lintegral_iter_finsetSum_lt_top (P := P) Finset.univ hfm (Set.Icc 0 T) fun k => by
    have := h.f_sq k
    simp only [Brownian.Ito.energy, ← enorm_eq_nnnorm] at this
    exact this.lt_top
  have hZ := lintegral_iter_finsetSum_lt_top (P := P) Finset.univ
    (fun k => Finset.measurable_sum _ fun j _ => hZm k j) (Set.Icc 0 T) fun k =>
      lintegral_iter_finsetSum_lt_top Finset.univ (hZm k) _ fun j => by
        have := h.Z_sq k j
        simp only [Brownian.Ito.energy, ← enorm_eq_nnnorm] at this
        exact this.lt_top
  have hU := lintegral_iter_finsetSum_lt_top (P := P) Finset.univ hUm (Set.Icc 0 T) fun k => by
    have := h.U_sq k
    simp only [Poisson.Compensated.markedEnergy, ← enorm_eq_nnnorm] at this
    exact this.lt_top
  have mA := Finset.measurable_sum Finset.univ fun i _ => hbm i
  have mB := Finset.measurable_sum Finset.univ fun i _ =>
    Finset.measurable_sum Finset.univ fun j _ => hσm i j
  have mC := Finset.measurable_sum Finset.univ fun i _ => hγm i
  have mF := Finset.measurable_sum Finset.univ fun k _ => hfm k
  have mZ := Finset.measurable_sum Finset.univ fun k _ =>
    Finset.measurable_sum Finset.univ fun j _ => hZm k j
  unfold coeffDensity
  exact lintegral_iter_add_lt_top ((((mA.add mB).add mC).add mF).add mZ) _
    (lintegral_iter_add_lt_top (((mA.add mB).add mC).add mF) _
      (lintegral_iter_add_lt_top ((mA.add mB).add mC) _
        (lintegral_iter_add_lt_top (mA.add mB) _
          (lintegral_iter_add_lt_top mA _ hA hB) hC) hF) hZ) hU

end Density

/-! ### The state part -/

/-- **The increment bound for the two states by the energy density**: for a solution in
`ℍ²_weak` and `0 ≤ a ≤ t ≤ T`,
`𝔼|X_t − X_a|² + 𝔼|Y_t − Y_a|² ≤ 3 (n + m) (T + d² + 1) 𝔼 ∫_a^t g`, with `g` the energy
density. -/
theorem lintegral_state_sub_sq_le (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T) :
    ∫⁻ ω, ‖stateVec X t ω - stateVec X a ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y a ω‖ₑ ^ 2 ∂P
      ≤ ((n + m : ℕ) : ℝ≥0∞) * (3 * (ENNReal.ofReal T + d * d + 1))
        * ∫⁻ ω, ∫⁻ s in Set.Icc a t, coeffDensity ν P T C X Y Z U γ ω s ∂volume ∂P := by
  set I := ∫⁻ ω, ∫⁻ s in Set.Icc a t, coeffDensity ν P T C X Y Z U γ ω s ∂volume ∂P with hI
  set K : ℝ≥0∞ := 3 * (ENNReal.ofReal T + d * d + 1) with hK
  have hta : a ∈ Set.Icc (0 : ℝ) T := ⟨ha, hat.trans htT⟩
  have htt : t ∈ Set.Icc (0 : ℝ) T := ⟨ha.trans hat, htT⟩
  have hT' : ENNReal.ofReal (t - a) ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal (by linarith)
  have hsum : ∑ _j : Fin d, I = d * I := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hX1 : ∀ i, ∫⁻ ω, ‖X i t ω - X i a ω‖ₑ ^ 2 ∂P ≤ K * I := fun i => by
    refine (lintegral_X_sub_sq_le h i ha hat htT).trans ?_
    have e1 := lintegral_mono (μ := P) fun ω => lintegral_mono (μ := volume.restrict (Set.Icc a t))
      fun s => drift_le_coeffDensity (ν := ν) (γ := γ) (P := P) (T := T) (C := C) (X := X)
        (Y := Y) (Z := Z) (U := U) i ω s
    have e3 := lintegral_mono (μ := P) fun ω => lintegral_mono (μ := volume.restrict (Set.Icc a t))
      fun s => jump_le_coeffDensity (ν := ν) (γ := γ) (P := P) (T := T) (C := C) (X := X)
        (Y := Y) (Z := Z) (U := U) i ω s
    calc _ ≤ 3 * (ENNReal.ofReal T * I + d * ∑ _j : Fin d, I + I) := by
          refine mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' hT' e1)
            (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => ?_))) e3)
          exact lintegral_mono fun ω => lintegral_mono fun s =>
            diffusion_le_coeffDensity (ν := ν) (γ := γ) i j ω s
      _ = K * I := by rw [hsum, hK]; ring
  have hY1 : ∀ k, ∫⁻ ω, ‖Y k t ω - Y k a ω‖ₑ ^ 2 ∂P ≤ K * I := fun k => by
    refine (lintegral_Y_sub_sq_le h k ha hat htT).trans ?_
    have e1 := lintegral_mono (μ := P) fun ω => lintegral_mono (μ := volume.restrict (Set.Icc a t))
      fun s => driver_le_coeffDensity (ν := ν) (γ := γ) (P := P) (T := T) (C := C) (X := X)
        (Y := Y) (Z := Z) (U := U) k ω s
    have e3 := lintegral_mono (μ := P) fun ω => lintegral_mono (μ := volume.restrict (Set.Icc a t))
      fun s => U_le_coeffDensity (ν := ν) (γ := γ) (P := P) (T := T) (C := C) (X := X)
        (Y := Y) (Z := Z) (U := U) k ω s
    calc _ ≤ 3 * (ENNReal.ofReal T * I + d * ∑ _j : Fin d, I + I) := by
          refine mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' hT' e1)
            (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => ?_))) e3)
          exact lintegral_mono fun ω => lintegral_mono fun s =>
            Z_le_coeffDensity (ν := ν) (P := P) (T := T) (C := C) (X := X) (Y := Y) (γ := γ)
              k j ω s
      _ = K * I := by rw [hsum, hK]; ring
  have hXm : ∀ i, AEMeasurable (fun ω => ‖X i t ω - X i a ω‖ₑ ^ 2) P := fun i =>
    ((((h.X_adapted i t htt).mono (ℱ.le t) le_rfl).sub
      ((h.X_adapted i a hta).mono (ℱ.le a) le_rfl)).enorm.pow_const 2).aemeasurable
  have hYm : ∀ k, AEMeasurable (fun ω => ‖Y k t ω - Y k a ω‖ₑ ^ 2) P := fun k =>
    ((((h.Y_adapted k t htt).mono (ℱ.le t) le_rfl).sub
      ((h.Y_adapted k a hta).mono (ℱ.le a) le_rfl)).enorm.pow_const 2).aemeasurable
  simp_rw [enorm_stateVec_sub_sq]
  rw [lintegral_finsetSum' _ fun i _ => hXm i, lintegral_finsetSum' _ fun k _ => hYm k]
  calc ∑ i, ∫⁻ ω, ‖X i t ω - X i a ω‖ₑ ^ 2 ∂P + ∑ k, ∫⁻ ω, ‖Y k t ω - Y k a ω‖ₑ ^ 2 ∂P
      ≤ ∑ _i : Fin n, K * I + ∑ _k : Fin m, K * I :=
        add_le_add (Finset.sum_le_sum fun i _ => hX1 i) (Finset.sum_le_sum fun k _ => hY1 k)
    _ = ((n + m : ℕ) : ℝ≥0∞) * K * I := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The state part of the path-regularity modulus vanishes**: for a solution in `ℍ²_weak` and
`T > 0`, `max_{i < N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t − X_{t_i}|² + 𝔼|Y_t − Y_{t_i}|²) → 0` as
`N → ∞`. -/
theorem tendsto_regState (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T) :
    Tendsto (fun N => regState P T N X Y) atTop (𝓝 0) := by
  set K : ℝ≥0∞ := ((n + m : ℕ) : ℝ≥0∞) * (3 * (ENNReal.ofReal T + d * d + 1)) with hK
  have hKtop : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (ENNReal.natCast_ne_top d)⟩,
        ENNReal.one_ne_top⟩))
  have hGm := measurable_coeffDensity h
  have hswap : ∀ S : Set ℝ, ∫⁻ ω, ∫⁻ s in S, coeffDensity ν P T C X Y Z U γ ω s ∂volume ∂P
      = ∫⁻ s in S, ∫⁻ ω, coeffDensity ν P T C X Y Z U γ ω s ∂P := fun S =>
    lintegral_lintegral_swap hGm.aemeasurable
  have hgfin : ∫⁻ s, ∫⁻ ω, coeffDensity ν P T C X Y Z U γ ω s ∂P
      ∂(volume.restrict (Set.Icc 0 T)) ≠ ⊤ := by
    rw [← hswap]
    exact (lintegral_coeffDensity_lt_top h).ne
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hεK : ε / K ≠ 0 := (ENNReal.div_pos_iff.mpr ⟨hε.ne', hKtop⟩).ne'
  obtain ⟨δ, hδ, hδS⟩ := exists_pos_setLIntegral_lt_of_measure_lt hgfin hεK
  have hτ : Tendsto (fun N : ℕ => ENNReal.ofReal (T / N)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat T)
  filter_upwards [(tendsto_order.mp hτ).2 δ hδ] with N hN
  refine iSup₂_le fun i hi => iSup₂_le fun t ht => ?_
  have hi' := Finset.mem_range.mp hi
  have hcell := Icc_gridPt_subset hT.le hi'
  have ha := gridPt_nonneg hT.le N i
  have htT : t ≤ T := (hcell ht).2
  calc _ ≤ K * ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) t,
        coeffDensity ν P T C X Y Z U γ ω s ∂volume ∂P :=
        lintegral_state_sub_sq_le h ha ht.1 htT
    _ ≤ K * ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ∫⁻ ω, coeffDensity ν P T C X Y Z U γ ω s ∂P := by
        rw [hswap]
        exact mul_le_mul' le_rfl (lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht.2))
    _ ≤ K * (ε / K) := by
        refine mul_le_mul' le_rfl ?_
        have hvol : volume.restrict (Set.Icc 0 T)
            (Set.Icc (gridPt T N i) (gridPt T N (i + 1))) < δ := by
          rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hcell,
            volume_Icc_gridPt]
          exact hN
        have := hδS _ hvol
        rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hcell] at this
        exact this.le
    _ ≤ ε := ENNReal.mul_div_le

end APosteriori
