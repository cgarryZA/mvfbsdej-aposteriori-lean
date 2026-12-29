/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearTerminalRate
import LevyStochCalc.BSDEJ.AddOnePointEnergy
import LevyStochCalc.BSDEJ.GaussianShiftRate

/-!
# The Brownian integrand of the scalar feedback system

For a solution `(X, Y, Z, U)` of the scalar system `b = −κ y`, `σ = σ₀ − κ z`, `h = h₀ − κ u`,
`f = κ⁻¹ x`, `Y_T = g(X_T)`, with `κ > 0` and `g` continuous and nondecreasing,

`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} |Z_t − Ž_i|² dt ≤ |σ₀|² (T / N) / (4 κ²)`,

with `Ž_i` the conditional cell average.

The variable `R_T = X_T − κ Y_T` is a `1`-Lipschitz function of `S_T = X_T + κ Y_T`, whose
Brownian part is the integral of `e^{−(T − s)} σ₀`. The integrands `Z', V` of `R_T` satisfy
`e^{−(T − s)} Z'_s = σ₀ − 2κ Z_s` and `e^{−(T − s)} V_s = h₀ − 2κ U_s`. The rate and the energy
bounds for the weighted integrands of a Lipschitz function of `S_T` apply to `Z'` and `V`.

## Main definitions

* `rowIsometry` — the vector space `ℝ^d` as the space of matrices with one row.

## Main statements

* `SolutionS.exists_nlTerm_integrands` — the integrands `Z', V` with their energy bounds.
* `SolutionS.cellDefect_zMat_nlTerm_le` — the bound on the cell defect of `Z`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.Law
  LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability

universe u v w

/-! ### Matrices with one row -/

/-- A vector of `ℝ^d` as a matrix with one row, a linear isometry for the Frobenius norm. -/
noncomputable def rowIsometry (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1 × Fin d) where
  toFun v := WithLp.toLp 2 fun p => v p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖(WithLp.toLp 2 fun p : Fin 1 × Fin d => v p.2 : EuclideanSpace ℝ (Fin 1 × Fin d))‖ = _
    simp [EuclideanSpace.norm_eq, Fintype.sum_prod_type]

@[simp] theorem rowIsometry_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (p : Fin 1 × Fin d) :
    rowIsometry d v p = v p.2 := rfl

/-- The row of a matrix with one row. -/
noncomputable def rowVec {d : ℕ} (σ : EuclideanSpace ℝ (Fin 1 × Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => σ (0, j)

@[simp] theorem rowVec_apply {d : ℕ} (σ : EuclideanSpace ℝ (Fin 1 × Fin d)) (j : Fin d) :
    rowVec σ j = σ (0, j) := rfl

/-- The row of a matrix with one row has its Frobenius norm. -/
theorem norm_rowVec {d : ℕ} (σ : EuclideanSpace ℝ (Fin 1 × Fin d)) : ‖rowVec σ‖ = ‖σ‖ := by
  rw [← (rowIsometry d).norm_map]
  refine congrArg _ (PiLp.ext fun p => ?_)
  obtain ⟨i, j⟩ := p
  rw [Subsingleton.elim i 0]
  rfl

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

/-- **`R_T = X_T − κ Y_T` as a stochastic integral, with both integrands.** For a solution of the
scalar feedback system on `[0, T]`, `R_T` is the sum of `e^T R₀` and the integrals of integrands
`Z', V` with `e^{−(T − s)} Z'_s = σ₀ − 2κ Z_s` and `e^{−(T − s)} V_s(e) = h₀(e) − 2κ U_s(e)`. -/
theorem SolutionS.exists_nlTerm_difference_representation
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : κ ≠ 0) :
    ∃ (Z' : ∀ _ : Fin d, Brownian.Ito.HorizonIntegrand P ℱ T)
      (V : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T),
      (∀ j ω, ∀ s ∈ Set.Icc 0 T,
          Real.exp (-(T - s)) * (Z' j).toFun ω s = σ₀ (0, j) - 2 * κ * Z 0 s ω j)
      ∧ (∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T),
          Real.exp (-(T - q.2.1)) * V.toFun q.1 q.2.1 q.2.2
            = h₀ q.2.2 0 - 2 * κ * U 0 q.2.1 q.1 q.2.2)
      ∧ (fun ω => X 0 T ω - κ * Y 0 T ω) =ᵐ[P] (fun ω =>
          Real.exp T * (X 0 0 ω - κ * Y 0 0 ω)
            + Driver.LevyDriver.jointIntegral hℱW hℱN Z' V ω) := by
  obtain ⟨X', Y', hX, hY, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hx := hs.linearFSDEJ 0
  have hy := (hs.linearBSDEJ 0).linearFSDEJ (EventuallyEq.refl _ _) hT.le
  have hb : ∀ ω, ∀ s ∈ Set.Icc 0 T,
      driftProc P T (nlTermCoeffs ν κ g σ₀ h₀) X' Y' Z U 0 ω s = -(κ * Y' 0 s ω) :=
    fun ω s hs' => by
      rw [driftProc_of_mem hs']
      simp [nlTermCoeffs, tupleAt]
  have hf : ∀ ω, ∀ s ∈ Set.Icc 0 T,
      driverProc P T (nlTermCoeffs ν κ g σ₀ h₀) X' Y' Z U 0 ω s = κ⁻¹ * X' 0 s ω :=
    fun ω s hs' => by
      rw [driverProc_of_mem hs']
      simp [nlTermCoeffs, tupleAt]
  have hσ : ∀ ω, ∀ s ∈ Set.Icc 0 T, ∀ j,
      diffusionProc P T (nlTermCoeffs ν κ g σ₀ h₀) X' Y' Z U 0 s ω j
        = σ₀ (0, j) - κ * Z 0 s ω j := fun ω s hs' j => by
    rw [diffusionProc_of_mem hs']
    simp [nlTermCoeffs, tupleAt]
  obtain ⟨Z', V, hZ, hV, hR⟩ := (hx.linComb hy 1 (-κ) hT.le).exists_terminal_representation hT.le
    (ρ := 1) (fun ω s hs' => by
      rw [hb ω s hs', hf ω s hs']
      field_simp
      ring)
  refine ⟨Z', V, fun j ω s hs' => ?_, ?_, ?_⟩
  · rw [hZ j ω s hs', hσ ω s hs' j, ← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  · filter_upwards [ae_jumpProc_nlTerm_eq hs,
      ae_time_mem_markedEnergyMeasure (P := P) (ν := ν) (T := T)] with q h1 h2
    rw [hV q.1 q.2.1 h2, h1, ← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  · filter_upwards [hR, hx.initial_ae_eq hT.le] with ω h1 h2
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h1
    rw [← hX 0 T hTT, ← hY 0 T hTT, ← hX 0 0 h0, ← hY 0 0 h0, h2]
    exact h1

/-- The jump integrand as an affine function of the weighted fibre of `V`: if
`e^{−(T − s)} V_s = h₀ − 2κ U_s` almost everywhere, the same holds in `L²(ν)`. -/
theorem SolutionS.ae_ae_smul_coordLp_uFib_nlTerm
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    {V : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T}
    (hV : ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T),
      Real.exp (-(T - q.2.1)) * V.toFun q.1 q.2.1 q.2.2
        = h₀ q.2.2 0 - 2 * κ * U 0 q.2.1 q.1 q.2.2) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      (2 * κ) • coordLp ν (uFib ν U ω s)
        = coordLp ν h₀ - Real.exp (-(T - s)) • V.fibre ω s := by
  filter_upwards [Measure.ae_ae_of_ae_prod hV, h.ae_ae_memLp_jump_nlTerm hT, V.ae_fibre_eq]
    with ω h1 h2 h3
  filter_upwards [Measure.ae_ae_of_ae_prod h1, h2, h3] with s h4 h5 h6
  refine Lp.ext ?_
  filter_upwards [h4, h6, coeFn_coordLp (uFib ν U ω s), coeFn_uLift h5, coeFn_coordLp h₀,
    Lp.coeFn_smul (2 * κ) (coordLp ν (uFib ν U ω s)),
    Lp.coeFn_sub (coordLp ν h₀) (Real.exp (-(T - s)) • V.fibre ω s),
    Lp.coeFn_smul (Real.exp (-(T - s))) (V.fibre ω s)] with e e1 e2 e3 e4 e5 e6 e7 e8
  rw [e6, e7, Pi.smul_apply, Pi.sub_apply, e8, Pi.smul_apply, e3, uFib, e4, e5, e2,
    smul_eq_mul, smul_eq_mul]
  simp only at e1 ⊢
  rw [e1]
  ring

/-- **The integrands of `X_T − κ Y_T`.** For `κ > 0`, a continuous nondecreasing `g` and a solution
in the class `𝒮` over a filtration with a witness `𝒲`, there are integrands `Z', V` with
`2κ Z_s = σ₀ − e^{−(T − s)} Z'_s` on the horizon and `2κ U_s = h₀ − e^{−(T − s)} V_s` almost
everywhere, such that on every `[a, b] ⊆ [0, T]` the energies of `e^{−(T − s)} Z'_s` and
`e^{−(T − s)} V_s` are at most `|σ₀|² (b − a)` and `‖h₀‖² (b − a)`. The cell defect of `Z` is at
most `|σ₀|² (T / N) / (4 κ²)`. -/
theorem SolutionS.exists_nlTerm_integrands (𝒲 : D.CrossWitness ℱ)
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : 0 < κ) (hgm : Monotone g) (hgc : Continuous g) :
    ∃ (Z' : ∀ _ : Fin d, Brownian.Ito.HorizonIntegrand P ℱ T)
      (V : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T),
      (∀ ω, ∀ s ∈ Set.Icc 0 T, (2 * κ) • zMat Z ω s = σ₀ - rowIsometry d
          (Real.exp (-(T - s)) • Brownian.Ito.HorizonIntegrand.euclidean Z' ω s))
      ∧ (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
          (2 * κ) • coordLp ν (uFib ν U ω s)
            = coordLp ν h₀ - Real.exp (-(T - s)) • V.fibre ω s)
      ∧ (∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
          ∫⁻ ω, ∫⁻ s in Set.Icc a b,
              ‖Real.exp (-(T - s)) • Brownian.Ito.HorizonIntegrand.euclidean Z' ω s‖ₑ ^ 2
              ∂volume ∂P ≤ ENNReal.ofReal (‖σ₀‖ ^ 2 * (b - a))
          ∧ ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖Real.exp (-(T - s)) • V.fibre ω s‖ₑ ^ 2 ∂volume ∂P
            ≤ ENNReal.ofReal (‖h₀‖ ^ 2 * (b - a)))
      ∧ ∀ N : ℕ, cellDefect ℱ P T N (zMat Z)
          ≤ ENNReal.ofReal (‖σ₀‖ ^ 2 * (T / N) / (4 * κ ^ 2)) := by
  obtain ⟨hX0, hY0, hX02, hY02⟩ := h.initial_nlTerm hT
  obtain ⟨I, -, J, -, hI, hJ, -, hS, -⟩ := h.exists_nlTerm_representation hT hκ.ne'
  obtain ⟨Z', V, hZ', hV, hR⟩ := h.exists_nlTerm_difference_representation hT hκ.ne'
  set c : ℝ → ℝ := fun s => Real.exp (-(T - s)) with hc
  have hcm : MonotoneOn c (Set.Icc 0 T) := fun s _ t _ hst =>
    Real.exp_le_exp.mpr (by linarith)
  have hcT : c T = 1 := by simp [hc]
  have hc0 : 0 ≤ c 0 := (Real.exp_pos _).le
  have hS0m : StronglyMeasurable[ℱ 0] fun ω => Real.exp (-T) * (X 0 0 ω + κ * Y 0 0 ω) :=
    ((hX0.add (hY0.const_mul κ)).const_mul (Real.exp (-T))).stronglyMeasurable
  have hS02 : MemLp (fun ω => Real.exp (-T) * (X 0 0 ω + κ * Y 0 0 ω)) 2 P :=
    (hX02.add (hY02.const_mul κ)).const_mul _
  have hR0m : StronglyMeasurable[ℱ 0] fun ω => Real.exp T * (X 0 0 ω - κ * Y 0 0 ω) :=
    ((hX0.sub (hY0.const_mul κ)).const_mul (Real.exp T)).stronglyMeasurable
  have hR02 : MemLp (fun ω => Real.exp T * (X 0 0 ω - κ * Y 0 0 ω)) 2 P :=
    (hX02.sub (hY02.const_mul κ)).const_mul _
  have hrep : (fun ω => reflectedMap κ g (X 0 T ω + κ * Y 0 T ω)) =ᵐ[P] fun ω =>
      Real.exp T * (X 0 0 ω - κ * Y 0 0 ω)
        + Driver.LevyDriver.jointIntegral hℱW hℱN Z' V ω :=
    (h.reflectedMap_terminal hT hκ.le hgm hgc).trans hR
  have hF := lipschitzWith_reflectedMap hκ.le hgm hgc
  have hIσ : ∀ j ω, ∀ s ∈ Set.Icc 0 T, (I j).toFun ω s = c s * rowVec σ₀ j := hI
  -- the splitting of `S_T` for the Brownian integrand
  obtain ⟨k, hJk⟩ : ∃ k : ℝ × E → ℝ, ∀ ω s e, J.toFun ω s e = k (s, e) := by
    refine ⟨fun z => (Set.Icc 0 T).indicator c z.1 * h₀ z.2 0, fun ω s e => ?_⟩
    by_cases hs : s ∈ Set.Icc 0 T
    · simp only [Set.indicator_of_mem hs, hJ ω s hs e, hc]
    · simp only [Set.indicator_of_notMem hs, J.vanishing ω s e hs, zero_mul]
  have hℓZ := BSDEJ.HilbertCell.aestronglyMeasurable_add_integral_deterministic hℱN 𝒲 hT J hJk
    hS0m.aestronglyMeasurable
  have hℓZ2 := hS02.add (Poisson.Compensated.MarkedHorizonIntegrand.memLp D.N hℱN J)
  have hLZ : (fun ω => X 0 T ω + κ * Y 0 T ω) =ᵐ[P] fun ω =>
      (Real.exp (-T) * (X 0 0 ω + κ * Y 0 0 ω) + J.integral D.N hℱN ω)
        + Brownian.Multidim.MultidimBrownianMotion.vectorIntegral D.W hℱW I ω :=
    hS.trans (Eventually.of_forall fun ω => by
      simp only [Driver.LevyDriver.jointIntegral]
      ring)
  -- the splitting of `S_T` for the jump integrand
  have hBm : AEStronglyMeasurable[𝒲.poissonLarger 0]
      (Brownian.Multidim.MultidimBrownianMotion.vectorIntegral D.W hℱW I) P := by
    refine Driver.LevyDriver.aestronglyMeasurable_vectorIntegral_deterministic 𝒲 hT hℱW I
      (h := fun j => (Set.Icc 0 T).indicator fun s => c s * σ₀ (0, j)) fun j ω s => ?_
    by_cases hs : s ∈ Set.Icc 0 T
    · rw [Set.indicator_of_mem hs, hI j ω s hs]
    · rw [Set.indicator_of_notMem hs, (I j).vanishing ω s hs]
  have hB2 : MemLp (Brownian.Multidim.MultidimBrownianMotion.vectorIntegral D.W hℱW I) 2 P :=
    Brownian.Multidim.MultidimBrownianMotion.memLp_vectorIntegral D.W hℱW I
  have hZid : ∀ ω, ∀ s ∈ Set.Icc 0 T, (2 * κ) • zMat Z ω s = σ₀ - rowIsometry d
      (c s • Brownian.Ito.HorizonIntegrand.euclidean Z' ω s) := fun ω s hs => by
    refine PiLp.ext fun p => ?_
    obtain ⟨i, j⟩ := p
    rw [Subsingleton.elim i 0]
    have := hZ' j ω s hs
    simp only [PiLp.smul_apply, PiLp.sub_apply, rowIsometry_apply, smul_eq_mul, zMat,
      Brownian.Ito.HorizonIntegrand.euclidean_apply, hc]
    rw [this]
    ring
  refine ⟨Z', V, hZid, h.ae_ae_smul_coordLp_uFib_nlTerm hT hV,
    fun a b ha hab hb => ⟨?_, ?_⟩, fun N => ?_⟩
  · refine (BSDEJ.HilbertCell.lintegral_smul_euclidean_sq_le hℱW hℱN 𝒲 hT hIσ hℓZ hℓZ2 hLZ hF
      hR0m.aestronglyMeasurable hR02 hrep hc0 hcm hc0 hcm ha hab hb).trans (le_of_eq ?_)
    rw [norm_rowVec, hcT, NNReal.coe_one]
    ring_nf
  · refine (BSDEJ.HilbertCell.lintegral_smul_fibre_sq_le hℱW hℱN 𝒲 hT (memLp_coord_floor h₀) hJ
      ((hS0m.mono (𝒲.poisson_le 0)).aestronglyMeasurable.add hBm) (hS02.add hB2)
      (hS.trans (Eventually.of_forall fun ω => (add_assoc _ _ _).symm)) hF
      hR0m.aestronglyMeasurable hR02 hrep hc0 hcm hc0 hcm ha hab hb).trans
      (le_of_eq (congrArg _ ?_))
    rw [norm_toLp_coord_floor, NNReal.coe_one]
    simp [hcT]
  · have hZr : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), zMat Z ω s
        = (-(1 / (2 * κ))) • rowIsometry d
            (c s • Brownian.Ito.HorizonIntegrand.euclidean Z' ω s) + (1 / (2 * κ)) • σ₀ := by
      refine Eventually.of_forall fun ω => ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [neg_smul, neg_add_eq_sub, ← smul_sub, ← hZid ω s hs, smul_smul,
        one_div_mul_cancel (by positivity), one_smul]
    refine (show _ ≤ _ from BSDEJ.HilbertCell.cellDefect_le_of_ae_eq_affine_euclidean hℱW hℱN 𝒲
      hT hIσ hℓZ hℓZ2 hLZ hF hR0m.aestronglyMeasurable hR02 hrep hc0 hcm hc0 hcm
      (rowIsometry d) hZr N).trans (le_of_eq (congrArg _ ?_))
    rw [norm_rowVec, hcT, NNReal.coe_one]
    field_simp
    ring

/-- **The cell defect of the Brownian integrand of the scalar feedback system** is at most
`|σ₀|² (T / N) / (4 κ²)`, for `κ > 0`, a continuous nondecreasing `g` and every horizon `T > 0`,
every solution in the class `𝒮` over a filtration `ℱ` with a witness `𝒲`, and every number `N`
of steps. The initial datum and the jump floor `h₀` are arbitrary. -/
theorem SolutionS.cellDefect_zMat_nlTerm_le (𝒲 : D.CrossWitness ℱ)
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : 0 < κ) (hgm : Monotone g) (hgc : Continuous g) (N : ℕ) :
    cellDefect ℱ P T N (zMat Z)
      ≤ ENNReal.ofReal (‖σ₀‖ ^ 2 * (T / N) / (4 * κ ^ 2)) := by
  obtain ⟨-, -, -, -, -, hdef⟩ := h.exists_nlTerm_integrands 𝒲 hT hκ hgm hgc
  exact hdef N

end APosteriori
