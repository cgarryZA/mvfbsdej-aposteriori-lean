/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkRegDensity
import APosteriori.NonlinearTerminalBrownian
import Mathlib.Tactic.Finiteness

/-!
# The path-regularity modulus of the scalar feedback system is `O(τ)`

For a solution `(X, Y, Z, U)` in the class `𝒮` of the scalar system `b = −κ y`, `σ = σ₀ − κ z`,
`h = h₀ − κ u`, `f = κ⁻¹ x`, `Y_T = g(X_T)`, with `κ > 0` and `g` continuous and nondecreasing,
on the uniform grid `τ = T / N`,

`Reg(τ) ≤ ((|σ₀|² + ‖h₀‖²) / (4 κ²) + 6 (T + d² + 1) M) τ`,
`M = (1 + κ⁻²) (|σ₀|² + ‖h₀‖²) + κ⁻² sup_{t ≤ T} 𝔼|X_t|² + κ² sup_{t ≤ T} 𝔼|Y_t|²`.

The intensity `ν` is only σ-finite, and `g` need not be differentiable.

The first summand of the constant bounds the integrand part. For the state part, with
`w = e^{−(T − s)} Z'` and `v = e^{−(T − s)} V` the weighted integrands of `X_T − κ Y_T`,
`Z = (σ₀ − w) / (2κ)` and `σ₀ − κ Z = (σ₀ + w) / 2`, and likewise for `U`. The energies of `w` and
`v` on a cell are at most `|σ₀|² τ` and `‖h₀‖² τ`.

## Main definitions

* `nlTermRegConst` — the constant.

## Main statements

* `SolutionS.lintegral_coeffDensity_nlTerm_le` — the energy density integrates to at most
  `M (b − a)` over `[a, b]`.
* `SolutionS.regState_nlTerm_le` — the state part.
* `SolutionS.reg_nlTerm_le`, `SolutionSEnl.reg_nlTerm_le` — the bound for `Reg(τ)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.Law
  LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
  MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-! ### The channel identity -/

section Norms

variable {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H']
  [NormedSpace ℝ H']

/-- `‖(x − y) / 2‖² ≤ (‖x‖² + ‖y‖²) / 2`. -/
theorem enorm_half_smul_sub_sq_le (x y : H) :
    ‖(1 / 2 : ℝ) • (x - y)‖ₑ ^ 2 ≤ 2⁻¹ * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  have h2 : ‖(1 / 2 : ℝ)‖ₑ = 2⁻¹ := by
    rw [one_div, enorm_inv two_ne_zero, Real.enorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat]
  have h3 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero (by finiteness)
  calc ‖(1 / 2 : ℝ) • (x - y)‖ₑ ^ 2 = 2⁻¹ * 2⁻¹ * ‖x - y‖ₑ ^ 2 := by
        rw [enorm_smul, h2]
        ring
    _ ≤ 2⁻¹ * 2⁻¹ * (2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2) := by
        gcongr
        exact enorm_sub_sq_le x y
    _ = 2⁻¹ * (2⁻¹ * 2) * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by ring
    _ = _ := by rw [h3, mul_one]

/-- If `2κ u = a − w` up to a linear isometry, then
`‖u‖² + ‖a − κ u‖² ≤ (1 + κ⁻²) (‖a‖² + ‖w‖²) / 2`. -/
theorem enorm_sq_add_enorm_sub_smul_sq_le (S : H →ₗᵢ[ℝ] H') {κ : ℝ} (hκ : κ ≠ 0) {a u : H}
    {w : H'} (h : (2 * κ) • S u = S a - w) :
    ‖u‖ₑ ^ 2 + ‖a - κ • u‖ₑ ^ 2
      ≤ (1 + ‖κ⁻¹‖ₑ ^ 2) * (2⁻¹ * (‖a‖ₑ ^ 2 + ‖w‖ₑ ^ 2)) := by
  have h1 : S u = κ⁻¹ • (1 / 2 : ℝ) • (S a - w) := by
    rw [← h, smul_smul, smul_smul]
    field_simp
    simp
  have h2 : S (a - κ • u) = (1 / 2 : ℝ) • (S a - -w) := by
    rw [map_sub, map_smul, h1, smul_inv_smul₀ hκ]
    module
  rw [← S.enorm_map u, ← S.enorm_map (a - κ • u), h1, h2, enorm_smul, mul_pow, add_mul, one_mul,
    add_comm]
  refine add_le_add ((enorm_half_smul_sub_sq_le _ _).trans_eq ?_)
    (mul_le_mul' le_rfl ((enorm_half_smul_sub_sq_le _ _).trans_eq ?_))
  · rw [enorm_neg, S.enorm_map]
  · rw [S.enorm_map]

end Norms

section Solution

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T κ : ℝ} {g : ℝ → ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {ξ₀ : Fin 1 → Ω → ℝ}
  {X : Fin 1 → ℝ → Ω → ℝ} {Y : Fin 1 → ℝ → Ω → ℝ} {Z : Fin 1 → ℝ → Ω → Fin d → ℝ}
  {U : Fin 1 → ℝ → Ω → E → ℝ} {γ : Fin 1 → ℝ → Ω → E → ℝ}

/-! ### The energy density -/

/-- **The energy density of the scalar feedback system, pointwise.** At `s ∈ [0, T]` and a sample
point at which the jump coefficient is `h₀ − κ U_s`, `U_s` is square integrable in the mark,
`2κ Z_s = σ₀ − w` and `2κ U_s = h₀ − v`, the density is at most
`|b_s|² + |f_s|² + (1 + κ⁻²) (|σ₀|² + |w|²) / 2 + (1 + κ⁻²) (‖h₀‖² + ‖v‖²) / 2`. -/
theorem coeffDensity_nlTerm_le (hκ : κ ≠ 0) {s : ℝ} {ω : Ω} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hrep : ∀ᵐ e ∂ν, jumpProc T γ 0 s ω e = h₀ e 0 - κ * U 0 s ω e)
    (hUm : ∀ k, MemLp (fun e => U k s ω e) 2 ν)
    {w : EuclideanSpace ℝ (Fin 1 × Fin d)} (hw : (2 * κ) • zMat Z ω s = σ₀ - w)
    {v : Lp ℝ 2 ν} (hv : (2 * κ) • coordLp ν (uFib ν U ω s) = coordLp ν h₀ - v) :
    coeffDensity ν P T (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U γ ω s
      ≤ ‖driftProc P T (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U 0 ω s‖ₑ ^ 2
        + ‖driverProc P T (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U 0 ω s‖ₑ ^ 2
        + ((1 + ‖κ⁻¹‖ₑ ^ 2) * (2⁻¹ * (‖σ₀‖ₑ ^ 2 + ‖w‖ₑ ^ 2))
          + (1 + ‖κ⁻¹‖ₑ ^ 2) * (2⁻¹ * (‖h₀‖ₑ ^ 2 + ‖v‖ₑ ^ 2))) := by
  have hZ := enorm_sq_add_enorm_sub_smul_sq_le
    (LinearIsometry.id (R := ℝ) (E := EuclideanSpace ℝ (Fin 1 × Fin d))) hκ
    (a := σ₀) (u := zMat Z ω s) (w := w) hw
  have hU := enorm_sq_add_enorm_sub_smul_sq_le (coordLp ν) hκ hv
  have h2 : ∑ i, ∑ j, ‖diffusionProc P T (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U i s ω j‖ₑ ^ 2
      = ‖σ₀ - κ • zMat Z ω s‖ₑ ^ 2 := by
    rw [enorm_euclidean_sq, Fintype.sum_prod_type]
    simp only [diffusionProc_of_mem hs]
    rfl
  have h3 : ∑ i, ∫⁻ e, ‖jumpProc T γ i s ω e‖ₑ ^ 2 ∂ν ≤ ‖h₀ - κ • uFib ν U ω s‖ₑ ^ 2 := by
    have e := sum_lintegral_le_enorm_sq (v := fun i e => jumpProc T γ i s ω e)
      (u := h₀ - κ • uFib ν U ω s) (by
        filter_upwards [hrep, coeFn_uLift (u := fun e k => U k s ω e) hUm,
          Lp.coeFn_sub h₀ (κ • uFib ν U ω s), Lp.coeFn_smul κ (uFib ν U ω s)] with e e1 e2 e3 e4
        refine PiLp.ext fun i => ?_
        rw [Subsingleton.elim i 0, e3, Pi.sub_apply, e4, Pi.smul_apply, uFib, e2]
        simpa using e1)
    simp only [← enorm_eq_nnnorm] at e
    exact e
  have h6 : ∑ k, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν ≤ ‖uFib ν U ω s‖ₑ ^ 2 := by
    have e := sum_lintegral_le_enorm_sq (coeFn_uLift (u := fun e k => U k s ω e) hUm).symm
    simp only [← enorm_eq_nnnorm] at e
    exact e
  unfold coeffDensity
  rw [h2, ← enorm_zMat_sq, Fin.sum_univ_one, Fin.sum_univ_one (fun k => ‖driverProc P T
    (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U k ω s‖ₑ ^ 2)]
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h3) le_rfl) le_rfl) h6).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (add_le_add hZ hU))
  ring

/-- The bound `(1 + κ⁻²) (|σ₀|² + ‖h₀‖²) + κ⁻² sup_{t ≤ T} 𝔼|X_t|² + κ² sup_{t ≤ T} 𝔼|Y_t|²` on
the mean energy density of the scalar feedback system. -/
noncomputable def nlTermDensityConst (P : Measure Ω) (T κ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
    (X Y : Fin 1 → ℝ → Ω → ℝ) : ℝ≥0∞ :=
  (1 + ‖κ⁻¹‖ₑ ^ 2) * (‖σ₀‖ₑ ^ 2 + ‖h₀‖ₑ ^ 2)
    + ‖κ⁻¹‖ₑ ^ 2 * (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P)
    + ‖κ‖ₑ ^ 2 * (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P)

/-- **The energy density of a solution of the scalar feedback system** integrates to at most
`M (b − a)` over `[a, b] ⊆ [0, T]`, with
`M = (1 + κ⁻²) (|σ₀|² + ‖h₀‖²) + κ⁻² sup_{t ≤ T} 𝔼|X_t|² + κ² sup_{t ≤ T} 𝔼|Y_t|²`. -/
theorem SolutionS.lintegral_coeffDensity_nlTerm_le (𝒲 : D.CrossWitness ℱ)
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : 0 < κ) (hgm : Monotone g) (hgc : Continuous g) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b,
        coeffDensity ν P T (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U γ ω s ∂volume ∂P
      ≤ nlTermDensityConst P T κ σ₀ h₀ X Y * ENNReal.ofReal (b - a) := by
  obtain ⟨Z', V, hZ, hU, hE, -⟩ := h.exists_nlTerm_integrands 𝒲 hT hκ hgm hgc
  obtain ⟨hEZ, hEV⟩ := hE a b ha hab hb
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hb
  set I := ENNReal.ofReal (b - a) with hI
  have hvol : volume (Set.Icc a b) = I := Real.volume_Icc
  have hcm : MonotoneOn (fun s => Real.exp (-(T - s))) (Set.Icc 0 T) := fun s _ t _ hst =>
    Real.exp_le_exp.mpr (by linarith)
  set w : Ω → ℝ → EuclideanSpace ℝ (Fin d) := fun ω s =>
    Real.exp (-(T - s)) • Brownian.Ito.HorizonIntegrand.euclidean Z' ω s with hw
  set v : Ω → ℝ → Lp ℝ 2 ν := fun ω s => Real.exp (-(T - s)) • V.fibre ω s with hv
  have hwm : Measurable fun p : Ω × ℝ => ‖w p.1 p.2‖ₑ ^ 2 :=
    (Brownian.Ito.HorizonIntegrand.stronglyMeasurable_smul_euclidean Z' hT.le hcm).enorm.pow_const 2
  have hvm : Measurable fun p : Ω × ℝ => ‖v p.1 p.2‖ₑ ^ 2 :=
    (V.stronglyMeasurable_smul_fibre hT.le hcm).enorm.pow_const 2
  set Lb : Ω → ℝ → ℝ≥0∞ := fun ω s =>
    ‖driftProc P T (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U 0 ω s‖ₑ ^ 2 with hLb
  set Lf : Ω → ℝ → ℝ≥0∞ := fun ω s =>
    ‖driverProc P T (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U 0 ω s‖ₑ ^ 2 with hLf
  have hbm : Measurable fun p : Ω × ℝ => Lb p.1 p.2 := (h.b_meas 0).enorm.pow_const 2
  have hfm : Measurable fun p : Ω × ℝ => Lf p.1 p.2 := (h.f_meas 0).enorm.pow_const 2
  set q : ℝ≥0∞ := 1 + ‖κ⁻¹‖ₑ ^ 2 with hq
  have hqt : q ≠ ⊤ := by rw [hq]; finiteness
  -- the drifts
  have hB : ∫⁻ ω, ∫⁻ s in Set.Icc a b, Lb ω s ∂volume ∂P
      ≤ ‖κ‖ₑ ^ 2 * (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P) * I := by
    rw [lintegral_lintegral_swap hbm.aemeasurable, ← hvol, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    have e : ∀ ω, Lb ω s = ‖κ‖ₑ ^ 2 * ‖stateVec Y s ω‖ₑ ^ 2 := fun ω => by
      simp only [hLb, driftProc_of_mem (hsub hs)]
      rw [enorm_stateVec_sq, Fin.sum_univ_one, ← mul_pow, ← enorm_mul, ← enorm_neg]
      simp [nlTermCoeffs, tupleAt]
    simp only [e]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    gcongr
    exact le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) =>
      ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P) s (hsub hs)
  have hF : ∫⁻ ω, ∫⁻ s in Set.Icc a b, Lf ω s ∂volume ∂P
      ≤ ‖κ⁻¹‖ₑ ^ 2 * (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P) * I := by
    rw [lintegral_lintegral_swap hfm.aemeasurable, ← hvol, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    have e : ∀ ω, Lf ω s = ‖κ⁻¹‖ₑ ^ 2 * ‖stateVec X s ω‖ₑ ^ 2 := fun ω => by
      simp only [hLf, driverProc_of_mem (hsub hs)]
      rw [enorm_stateVec_sq, Fin.sum_univ_one, ← mul_pow, ← enorm_mul]
      simp [nlTermCoeffs, tupleAt]
    simp only [e]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    gcongr
    exact le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) =>
      ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P) s (hsub hs)
  -- the two noise channels
  have hch : ∀ {G : Ω → ℝ → ℝ≥0∞} {A : ℝ≥0∞}, Measurable (fun p : Ω × ℝ => G p.1 p.2) →
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, G ω s ∂volume ∂P ≤ A * I →
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, q * (2⁻¹ * (A + G ω s)) ∂volume ∂P ≤ q * A * I := by
    intro G A hG hGA
    have e : ∀ ω, ∫⁻ s in Set.Icc a b, q * (2⁻¹ * (A + G ω s))
        = q * (2⁻¹ * (A * I + ∫⁻ s in Set.Icc a b, G ω s)) := fun ω => by
      rw [lintegral_const_mul' _ _ hqt, lintegral_const_mul' _ _ (by finiteness),
        lintegral_add_left measurable_const, setLIntegral_const, hvol]
    simp only [e]
    rw [lintegral_const_mul' _ _ hqt, lintegral_const_mul' _ _ (by finiteness),
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc 2⁻¹ * (A * I + ∫⁻ ω, ∫⁻ s in Set.Icc a b, G ω s ∂volume ∂P)
        ≤ 2⁻¹ * (A * I + A * I) := by gcongr
      _ = 2⁻¹ * 2 * (A * I) := by ring
      _ = A * I := by rw [ENNReal.inv_mul_cancel two_ne_zero (by finiteness), one_mul]
  have hsq : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal (r ^ 2 * (b - a)) = ENNReal.ofReal r ^ 2 * I :=
    fun r hr => by rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hr]
  rw [hsq _ (norm_nonneg _), ofReal_norm] at hEZ hEV
  have hCZ := hch hwm hEZ
  have hCU := hch hvm hEV
  -- the pointwise bound
  obtain ⟨X', Y', -, -, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  have hpt : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      coeffDensity ν P T (nlTermCoeffs ν κ g σ₀ h₀) X Y Z U γ ω s
        ≤ Lb ω s + Lf ω s + (q * (2⁻¹ * (‖σ₀‖ₑ ^ 2 + ‖w ω s‖ₑ ^ 2))
          + q * (2⁻¹ * (‖h₀‖ₑ ^ 2 + ‖v ω s‖ₑ ^ 2))) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_jumpProc_nlTerm_eq hs),
      h.ae_ae_memLp_jump_nlTerm hT, hU] with ω h1 h2 h3
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (Measure.ae_ae_of_ae_prod h1),
      ae_restrict_of_ae_restrict_of_subset hsub h2, ae_restrict_of_ae_restrict_of_subset hsub h3,
      ae_restrict_mem measurableSet_Icc] with s h4 h5 h6 hs'
    refine (coeffDensity_nlTerm_le hκ.ne' (hsub hs') h4 h5 (hZ ω s (hsub hs')) h6).trans_eq ?_
    rw [(rowIsometry d).enorm_map]
  have hbfm : Measurable fun p : Ω × ℝ => Lb p.1 p.2 + Lf p.1 p.2 := hbm.add hfm
  have hzm : Measurable fun p : Ω × ℝ => q * (2⁻¹ * (‖σ₀‖ₑ ^ 2 + ‖w p.1 p.2‖ₑ ^ 2)) :=
    ((hwm.const_add _).const_mul _).const_mul _
  -- additivity of the iterated integral
  have hadd : ∀ {F G : Ω → ℝ → ℝ≥0∞}, Measurable (fun p : Ω × ℝ => F p.1 p.2) →
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, (F ω s + G ω s) ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc a b, F ω s ∂volume ∂P
          + ∫⁻ ω, ∫⁻ s in Set.Icc a b, G ω s ∂volume ∂P := fun hF' => by
    rw [← lintegral_add_left hF'.lintegral_prod_right']
    exact lintegral_congr fun ω => lintegral_add_left (hF'.comp measurable_prodMk_left) _
  refine (lintegral_mono_ae (hpt.mono fun ω hω => lintegral_mono_ae hω)).trans ?_
  rw [hadd hbfm, hadd hbm, hadd hzm]
  refine (add_le_add (add_le_add hB hF) (add_le_add hCZ hCU)).trans (le_of_eq ?_)
  rw [nlTermDensityConst, ← hq]
  ring

/-! ### The path-regularity modulus -/

/-- **The state part for the scalar feedback system** is at most `6 (T + d² + 1) M τ`, with
`M = (1 + κ⁻²) (|σ₀|² + ‖h₀‖²) + κ⁻² sup_{t ≤ T} 𝔼|X_t|² + κ² sup_{t ≤ T} 𝔼|Y_t|²`. -/
theorem SolutionS.regState_nlTerm_le (𝒲 : D.CrossWitness ℱ)
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : 0 < κ) (hgm : Monotone g) (hgc : Continuous g) (N : ℕ) :
    regState P T N X Y ≤ 6 * (ENNReal.ofReal T + d * d + 1) * nlTermDensityConst P T κ σ₀ h₀ X Y
      * ENNReal.ofReal (T / N) := by
  refine iSup₂_le fun i hi => iSup₂_le fun t ht => ?_
  have hi' := Finset.mem_range.mp hi
  have htT : t ≤ T := (Icc_gridPt_subset hT.le hi' ht).2
  have ha := gridPt_nonneg hT.le N i
  refine (lintegral_state_sub_sq_le h.toPaperWeakSolution ha ht.1 htT).trans ?_
  have hτ : ENNReal.ofReal (t - gridPt T N i) ≤ ENNReal.ofReal (T / N) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have := gridPt_succ_sub T N i
    linarith [ht.2]
  refine (mul_le_mul' le_rfl ((h.lintegral_coeffDensity_nlTerm_le 𝒲 hT hκ hgm hgc ha ht.1
    htT).trans (mul_le_mul' le_rfl hτ))).trans (le_of_eq ?_)
  push_cast
  ring

/-- **The constant of the rate for the scalar feedback system**:
`(|σ₀|² + ‖h₀‖²) / (4 κ²) + 6 (T + d² + 1) M`, with
`M = (1 + κ⁻²) (|σ₀|² + ‖h₀‖²) + κ⁻² sup_{t ≤ T} 𝔼|X_t|² + κ² sup_{t ≤ T} 𝔼|Y_t|²`. -/
noncomputable def nlTermRegConst (P : Measure Ω) (T κ : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)
    (X Y : Fin 1 → ℝ → Ω → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖σ₀‖ ^ 2 + ‖h₀‖ ^ 2) / (4 * κ ^ 2))
    + 6 * (ENNReal.ofReal T + d * d + 1) * nlTermDensityConst P T κ σ₀ h₀ X Y

/-- The constant of the rate is finite along a solution in the class `𝒮`. -/
theorem SolutionS.nlTermRegConst_ne_top
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) :
    nlTermRegConst P T κ σ₀ h₀ X Y ≠ ⊤ := by
  have hX := h.X_supE.ne
  have hY := h.Y_supE.ne
  unfold nlTermRegConst nlTermDensityConst
  finiteness

/-- **The path-regularity modulus of the scalar feedback system is `O(τ)`.** For `κ > 0`, a
continuous nondecreasing `g`, every horizon `T > 0`, every solution in the class `𝒮` over a
filtration `ℱ` with a witness `𝒲` and every number `N` of steps,

`Reg(T / N) ≤ ((|σ₀|² + ‖h₀‖²) / (4 κ²) + 6 (T + d² + 1) M) T / N`,

with `M = (1 + κ⁻²) (|σ₀|² + ‖h₀‖²) + κ⁻² sup_{t ≤ T} 𝔼|X_t|² + κ² sup_{t ≤ T} 𝔼|Y_t|²`. -/
theorem SolutionS.reg_nlTerm_le (𝒲 : D.CrossWitness ℱ)
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : 0 < κ) (hgm : Monotone g) (hgc : Continuous g) (N : ℕ) :
    reg ℱ P ν T N X Y Z U ≤ nlTermRegConst P T κ σ₀ h₀ X Y * ENNReal.ofReal (T / N) := by
  have hτ : 0 ≤ T / N := div_nonneg hT.le N.cast_nonneg
  have hV := add_le_add (h.cellDefect_zMat_nlTerm_le 𝒲 hT hκ hgm hgc N)
    (h.cellDefect_uFib_nlTerm_le 𝒲 hT hκ hgm hgc N)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show ‖σ₀‖ ^ 2 * (T / N) / (4 * κ ^ 2) + ‖h₀‖ ^ 2 * (T / N) / (4 * κ ^ 2)
      = (‖σ₀‖ ^ 2 + ‖h₀‖ ^ 2) / (4 * κ ^ 2) * (T / N) by ring,
    ENNReal.ofReal_mul (by positivity)] at hV
  rw [reg, regIntegrand_eq h.toPaperWeakTuple]
  refine (add_le_add (h.regState_nlTerm_le 𝒲 hT hκ hgm hgc N) hV).trans (le_of_eq ?_)
  rw [nlTermRegConst]
  ring

end Solution

/-- **The path-regularity modulus of the scalar feedback system over the initially enlarged
filtration is `O(τ)`**, with the constant of `SolutionS.reg_nlTerm_le`. -/
theorem SolutionSEnl.reg_nlTerm_le {Ω : Type u} {𝒢₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν] {d : ℕ}
    {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
    {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T κ : ℝ} {g : ℝ → ℝ}
    {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
    {ξ₀ : Fin 1 → Ω → ℝ} {X : Fin 1 → ℝ → Ω → ℝ} {Y : Fin 1 → ℝ → Ω → ℝ}
    {Z : Fin 1 → ℝ → Ω → Fin d → ℝ} {U : Fin 1 → ℝ → Ω → E → ℝ} {γ : Fin 1 → ℝ → Ω → E → ℝ}
    (h : SolutionSEnl D h𝒢₀ hind₀ T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : 0 < κ) (hgm : Monotone g) (hgc : Continuous g) (N : ℕ) :
    reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
      ≤ nlTermRegConst P T κ σ₀ h₀ X Y * ENNReal.ofReal (T / N) :=
  SolutionS.reg_nlTerm_le (crossWitnessEnl D h𝒢₀ hind₀) h hT hκ hgm hgc N

end APosteriori
