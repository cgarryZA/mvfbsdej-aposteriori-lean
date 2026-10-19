/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkFeedback
import Dissertation.Aposteriori.BenchmarkMonotone
import Dissertation.Aposteriori.RegState

/-!
# Bounds for the path-regularity modulus of the linear benchmark

Ingredients of the bound `Reg(τ) = O(τ)` of the linear benchmark of §8.1.1 of the a-posteriori
paper (first clause of Proposition 8.2). With `P` the solution of the matrix Riccati equation,
`S = P Gᵀ` and the feedback gain `A = (I + β₁ S)⁻¹ P`, the integrands of every solution in `𝒮`
are the deterministic feedbacks `Z_s = A(s) σ₀`, `U_s = A(s) h₀` (`SolutionS.bench_feedback`).

* **The integrand part.** The conditional cell average minimises the cell energy, so each cell
  defect is at most `𝔼 ∫_{t_i}^{t_{i+1}} ‖z*(s) − z*(t_i)‖² ds` for the deterministic feedback
  `z* = A σ₀` (resp. `A h₀`). The gain is Lipschitz on `[0, T]`, and so is its action on `σ₀`
  and on `h₀ ∈ L²(ν; ℝⁿ)`: the cell defects sum to at most `(L T)² τ`.
* **The state part.** The increments of the two states on a cell are bounded by the expected
  time integral of the energy density `g` (`lintegral_state_sub_sq_le`), so the state part is at
  most `3 (n + m) (T + d² + 1) M τ` when `𝔼 g(s) ≤ M` on the horizon. For the benchmark the
  coefficients are affine: `|b|² ≤ 2 ā² |m|² + 2 β₁² ‖Gᵀ‖² |Y|²`,
  `|f|² ≤ 2 β₂² ‖G‖² |X|² + 2 c̄² ‖G‖² |m|²`, `|σ|² ≤ 2 |σ₀|² + 2 β₁² ‖Gᵀ‖² |Z|²` and
  `‖h‖² ≤ 2 ‖h₀‖² + 2 β₁² ‖Gᵀ‖² ‖U‖²`, with `m` the state mean and `|m|² ≤ 𝔼|X|²`. The jump
  channel is measured in `L²(ν)`, as in the compensated isometry, so no finiteness of `ν` enters.

## Main definitions

* `benchGain` — the feedback gain `A(s) = (I + β₁ S(s))⁻¹ P(s)`.

## Main statements

* `exists_lipschitzOnWith_benchGain`, `exists_lipschitzOnWith_GZ_benchGain`,
  `exists_lipschitzOnWith_GU_benchGain` — the gain and the feedbacks are Lipschitz on `[0, T]`.
* `cellDefect_le_of_lipschitzOnWith` — the cell defect of a process that is a Lipschitz function
  of the time is `O(τ)`.
* `regState_le_of_ae_lintegral_coeffDensity_le` — the state part is `O(τ)` when the expected
  energy density is bounded.
* `enorm_tupleMean_fst_sq_le` — `|m_X(Law Θ_s)|² ≤ 𝔼|X_s|²`.
* `coeffDensity_bench_le` — the energy density of the benchmark, pointwise.
-/

open MeasureTheory Filter Matrix ProbabilityTheory Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

/-! ### The feedback gain -/

section Gain

variable {n m d : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ T : ℝ}

/-- The feedback gain `A(s) = (I + β₁ S(s))⁻¹ P(s)` of the linear benchmark, with `P` the
solution of the matrix Riccati equation and `S = P Gᵀ`. -/
noncomputable def benchGain (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ T s : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (1 + β₁ • benchS G β₁ β₂ T s)⁻¹ * benchP G β₁ β₂ T s

open scoped Matrix.Norms.Elementwise in
/-- A linear image of a matrix-valued map that is Lipschitz for the entrywise sup norm is
Lipschitz. -/
theorem exists_lipschitzOnWith_linearMap_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Ψ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] F) {f : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {K : ℝ≥0} {S : Set ℝ} (hf : LipschitzOnWith K f S) :
    ∃ K', LipschitzOnWith K' (fun s => Ψ (f s)) S :=
  ⟨_, (LinearMap.toContinuousLinearMap Ψ).lipschitz.comp_lipschitzOnWith hf⟩

open scoped Matrix.Norms.Elementwise in
/-- The feedback gain is Lipschitz on `[0, T]` for the entrywise sup norm. -/
theorem exists_lipschitzOnWith_benchGain (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    ∃ K, LipschitzOnWith K (benchGain G β₁ β₂ T) (Set.Icc 0 T) :=
  exists_lipschitzOnWith_of_contDiffAt (convex_Icc 0 T) isCompact_Icc fun _ ht =>
    contDiffAt_matrix_mul (contDiffAt_inv_one_add_benchS hβ₁ hβ₂ ht.2) (contDiffAt_benchP hβ₁ ht.2)

/-- The action of a matrix column by column on `σ ∈ ℝ^{n×d}` is additive in the matrix. -/
theorem GZ_add_apply (A B : Matrix (Fin m) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n × Fin d)) :
    GZ (A + B) σ = GZ A σ + GZ B σ := by
  rw [← WithLp.toLp_ofLp 2 σ]
  refine PiLp.ext fun q => ?_
  obtain ⟨k, j⟩ := q
  simp only [PiLp.add_apply, GZ_toLp_apply, Matrix.add_mulVec, Pi.add_apply]

/-- The action of a matrix column by column on `σ ∈ ℝ^{n×d}` is homogeneous in the matrix. -/
theorem GZ_smul_apply (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n × Fin d)) : GZ (c • A) σ = c • GZ A σ := by
  rw [← WithLp.toLp_ofLp 2 σ]
  refine PiLp.ext fun q => ?_
  obtain ⟨k, j⟩ := q
  simp only [PiLp.smul_apply, GZ_toLp_apply, Matrix.smul_mulVec, Pi.smul_apply]

variable {E : Type*} [MeasurableSpace E] (ν : Measure E)

/-- The action of a matrix mark by mark on `h ∈ L²(ν; ℝⁿ)` is additive in the matrix. -/
theorem GU_add_apply (A B : Matrix (Fin m) (Fin n) ℝ) (h : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) :
    GU (A + B) ν h = GU A ν h + GU B ν h := by
  simp only [GU, GX, map_add, ContinuousLinearMap.add_compLpL, _root_.add_apply]

/-- The action of a matrix mark by mark on `h ∈ L²(ν; ℝⁿ)` is homogeneous in the matrix. -/
theorem GU_smul_apply (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (h : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) : GU (c • A) ν h = c • GU A ν h := by
  simp only [GU, GX, map_smul, ContinuousLinearMap.smul_compLpL, _root_.smul_apply]

variable {ν}

/-- The Brownian feedback `s ↦ A(s) σ₀` is Lipschitz on `[0, T]`. -/
theorem exists_lipschitzOnWith_GZ_benchGain (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∃ K, LipschitzOnWith K (fun s => GZ (benchGain G β₁ β₂ T s) σ₀) (Set.Icc 0 T) := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_benchGain (G := G) (T := T) hβ₁ hβ₂
  open scoped Matrix.Norms.Elementwise in
  exact exists_lipschitzOnWith_linearMap_comp
    { toFun := fun A => GZ A σ₀
      map_add' := fun A B => GZ_add_apply A B σ₀
      map_smul' := fun c A => GZ_smul_apply c A σ₀ } hK

/-- The jump feedback `s ↦ A(s) h₀` is Lipschitz on `[0, T]` into `L²(ν; ℝᵐ)`. -/
theorem exists_lipschitzOnWith_GU_benchGain (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) :
    ∃ K, LipschitzOnWith K (fun s => GU (benchGain G β₁ β₂ T s) ν h₀) (Set.Icc 0 T) := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_benchGain (G := G) (T := T) hβ₁ hβ₂
  open scoped Matrix.Norms.Elementwise in
  exact exists_lipschitzOnWith_linearMap_comp
    { toFun := fun A => GU A ν h₀
      map_add' := fun A B => GU_add_apply ν A B h₀
      map_smul' := fun c A => GU_smul_apply ν c A h₀ } hK

/-- A map that is Lipschitz on `[0, T]` is bounded there, in `[0, ∞]`. -/
theorem exists_enorm_le_of_lipschitzOnWith {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    {K : ℝ≥0} (hf : LipschitzOnWith K f (Set.Icc 0 T)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ s ∈ Set.Icc 0 T, ‖f s‖ₑ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun s hs => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB s hs)⟩

end Gain

/-! ### The integrand part -/

section CellDefect

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {V : Ω → ℝ → H} {T : ℝ} {N : ℕ}

/-- **The cell defect of a Lipschitz feedback is `O(τ)`**: for `T ≥ 0` and `V` jointly strongly
measurable of finite energy on `[0, T]` with `V_s(ω) = v(s)` for almost every
`(ω, s) ∈ Ω × [0, T]`, `v` being `K`-Lipschitz on `[0, T]`,
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ (K T)² τ`, `τ = T / N`. -/
theorem cellDefect_le_of_lipschitzOnWith (hT : 0 ≤ T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {v : ℝ → H} {K : ℝ≥0}
    (hv : LipschitzOnWith K v (Set.Icc 0 T))
    (hVv : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc 0 T))), V p.1 p.2 = v p.2) :
    cellDefect ℱ P T N V ≤ ((K : ℝ≥0∞) * ENNReal.ofReal T) ^ 2 * ENNReal.ofReal (T / N) := by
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
  have hτT : ENNReal.ofReal τ ≤ ENNReal.ofReal T := by
    rw [← hNτ]
    exact le_mul_of_one_le_left zero_le (Nat.one_le_cast.mpr hN)
  calc cellDefect ℱ P T N V
      ≤ ∑ _i ∈ Finset.range N, ((K : ℝ≥0∞) * ENNReal.ofReal τ) ^ 2 * ENNReal.ofReal τ :=
        Finset.sum_le_sum hcell
    _ = (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal τ
          * (ENNReal.ofReal τ * ((N : ℝ≥0∞) * ENNReal.ofReal τ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal τ * (ENNReal.ofReal T * ENNReal.ofReal T) := by
        rw [hNτ]
        gcongr
    _ = ((K : ℝ≥0∞) * ENNReal.ofReal T) ^ 2 * ENNReal.ofReal (T / N) := by
        rw [← hτ_def]
        ring

end CellDefect

/-! ### The state part -/

section State

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ} {C : Coeffs ν n m d} {X : Fin n → ℝ → Ω → ℝ}
  {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
  {γ : Fin n → ℝ → Ω → E → ℝ} {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}

/-- **The state part is `O(τ)` when the expected energy density is bounded**: for a solution in
`ℍ²_weak`, `T ≥ 0` and `𝔼 g(s) ≤ M` at almost every `s ∈ [0, T]`, with `g` the energy density,
`max_{i < N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t − X_{t_i}|² + 𝔼|Y_t − Y_{t_i}|²)
  ≤ 3 (n + m) (T + d² + 1) M τ`, `τ = T / N`. -/
theorem regState_le_of_ae_lintegral_coeffDensity_le
    (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 ≤ T) {M : ℝ≥0∞}
    (hM : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∫⁻ ω, coeffDensity ν P T C X Y Z U γ ω s ∂P ≤ M) (N : ℕ) :
    regState P T N X Y ≤ ((n + m : ℕ) : ℝ≥0∞) * (3 * (ENNReal.ofReal T + d * d + 1)) * M
      * ENNReal.ofReal (T / N) := by
  have hGm := measurable_coeffDensity h
  refine iSup₂_le fun i hi => iSup₂_le fun t ht => ?_
  have hi' := Finset.mem_range.mp hi
  have hcell := Icc_gridPt_subset hT hi'
  have htT : t ≤ T := (hcell ht).2
  have hsub : Set.Icc (gridPt T N i) t ⊆ Set.Icc 0 T :=
    (Set.Icc_subset_Icc le_rfl ht.2).trans hcell
  refine (lintegral_state_sub_sq_le h (gridPt_nonneg hT N i) ht.1 htT).trans ?_
  rw [mul_assoc _ M]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_lintegral_swap hGm.aemeasurable]
  calc ∫⁻ s in Set.Icc (gridPt T N i) t, ∫⁻ ω, coeffDensity ν P T C X Y Z U γ ω s ∂P
      ≤ ∫⁻ _s in Set.Icc (gridPt T N i) t, M :=
        lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset hsub hM)
    _ = M * ENNReal.ofReal (t - gridPt T N i) := by rw [setLIntegral_const, Real.volume_Icc]
    _ ≤ M * ENNReal.ofReal (T / N) := by
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
        have := gridPt_succ_sub T N i
        linarith [ht.2]

/-- **The state mean is dominated by the second moment**: `|m_X(Law Θ_s)|² ≤ 𝔼|X_s|²` for the
tuple `Θ_s` of the coordinate processes at time `s`. -/
theorem enorm_tupleMean_fst_sq_le (s : ℝ) :
    ‖(tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1‖ₑ ^ 2
      ≤ ∫⁻ ω, ‖stateVec X s ω‖ₑ ^ 2 ∂P := by
  by_cases hΘ : MemLp (tupleAt ν X Y Z U s) 2 P
  · have hX : MemLp (stateVec X s) 2 P := hΘ.fst
    rw [tupleMean_lawP2 hΘ, fst_integral (hΘ.integrable one_le_two)]
    change ‖∫ ω, stateVec X s ω ∂P‖ₑ ^ 2 ≤ _
    rw [lintegral_enorm_sq_eq_ofReal hX, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sq_norm_integral_le hX)
  · rw [lawP2_of_not_memLp hΘ, tupleMean_dirac]
    simp

end State

/-! ### The energy density of the benchmark -/

section Norms

/-- The squared Euclidean norm is the sum of the squared coordinates, in `[0, ∞]`. -/
theorem enorm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ₑ ^ 2 = ∑ i, ‖x i‖ₑ ^ 2 := by
  have h := enorm_toLp_sq (ι := ι) x.ofLp
  rw [WithLp.toLp_ofLp] at h
  rw [h]
  simp only [enorm_eq_nnnorm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `‖a x − b y‖² ≤ 2 |a|² ‖x‖² + 2 |b|² ‖y‖²`. -/
theorem enorm_smul_sub_smul_sq_le (a b : ℝ) (x y : V) :
    ‖a • x - b • y‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 * ‖x‖ₑ ^ 2) + 2 * (‖b‖ₑ ^ 2 * ‖y‖ₑ ^ 2) := by
  refine (enorm_sub_sq_le _ _).trans (le_of_eq ?_)
  rw [enorm_smul, enorm_smul, mul_pow, mul_pow]

/-- `‖a x + b y‖² ≤ 2 |a|² ‖x‖² + 2 |b|² ‖y‖²`. -/
theorem enorm_smul_add_smul_sq_le (a b : ℝ) (x y : V) :
    ‖a • x + b • y‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 * ‖x‖ₑ ^ 2) + 2 * (‖b‖ₑ ^ 2 * ‖y‖ₑ ^ 2) := by
  refine (enorm_add_sq_le _ _).trans (le_of_eq ?_)
  rw [enorm_smul, enorm_smul, mul_pow, mul_pow]

/-- `‖x − b y‖² ≤ 2 ‖x‖² + 2 |b|² ‖y‖²`. -/
theorem enorm_sub_smul_sq_le (b : ℝ) (x y : V) :
    ‖x - b • y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * (‖b‖ₑ ^ 2 * ‖y‖ₑ ^ 2) := by
  refine (enorm_sub_sq_le _ _).trans (le_of_eq ?_)
  rw [enorm_smul, mul_pow]

end Norms

section Density

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The energy density of the benchmark, pointwise.** At `s ∈ [0, T]` and a sample point `ω`
at which `γ` represents the jump coefficient and `U_s(ω)` is square integrable, with bounds
`|Z_s(ω)|_F ≤ B_Z` and `‖U_s(ω)‖_{L²(ν)} ≤ B_U` and `m` the state mean,
`g(s, ω) ≤ 2 β₂² ‖G‖² |X_s|² + 2 β₁² ‖Gᵀ‖² |Y_s|² + 2 (ā² + c̄² ‖G‖²) |m|²
  + 2 |σ₀|² + 2 ‖h₀‖² + (2 β₁² ‖G_Zᵀ‖² + 1) B_Z² + (2 β₁² ‖G_Uᵀ‖² + 1) B_U²`. -/
theorem coeffDensity_bench_le {s : ℝ} {ω : Ω} {BZ BU : ℝ≥0∞} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hrep : (fun e => (WithLp.toLp 2 fun i => γ i s ω e : EuclideanSpace ℝ (Fin n)))
      =ᵐ[ν] (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h s
        (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s ω)
        (lawP2 P (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s)))
    (hUm : ∀ k, MemLp (fun e => U k s ω e) 2 ν) (hZB : ‖zMat Z ω s‖ₑ ≤ BZ)
    (hUB : ‖uFib ν U ω s‖ₑ ≤ BU) :
    coeffDensity ν P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U γ ω s
      ≤ 2 * ‖β₂‖ₑ ^ 2 * ‖GX G‖ₑ ^ 2 * ‖stateVec X s ω‖ₑ ^ 2
        + 2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GX G)‖ₑ ^ 2 * ‖stateVec Y s ω‖ₑ ^ 2
        + 2 * (‖abar‖ₑ ^ 2 + ‖cbar‖ₑ ^ 2 * ‖GX G‖ₑ ^ 2)
          * ‖(tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1‖ₑ ^ 2
        + (2 * ‖σ₀‖ₑ ^ 2 + 2 * ‖h₀‖ₑ ^ 2
          + (2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GZ (d := d) G)‖ₑ ^ 2 + 1) * BZ ^ 2
          + (2 * ‖β₁‖ₑ ^ 2 * ‖ContinuousLinearMap.adjoint (GU G ν)‖ₑ ^ 2 + 1) * BU ^ 2) := by
  set mX := (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1 with hmX
  set AX := ContinuousLinearMap.adjoint (GX G)
  set AZ := ContinuousLinearMap.adjoint (GZ (d := d) G)
  set AU := ContinuousLinearMap.adjoint (GU G ν)
  have h1 : ∑ i, ‖driftProc P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U i ω s‖ₑ ^ 2
      ≤ 2 * (‖abar‖ₑ ^ 2 * ‖mX‖ₑ ^ 2) + 2 * (‖β₁‖ₑ ^ 2 * (‖AX‖ₑ * ‖stateVec Y s ω‖ₑ) ^ 2) := by
    have e : ∑ i,
          ‖driftProc P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U i ω s‖ₑ ^ 2
        = ‖abar • kerPerpProj G mX - β₁ • AX (stateVec Y s ω)‖ₑ ^ 2 := by
      rw [enorm_sq_eq_sum]
      simp only [driftProc_of_mem hs]
      rfl
    rw [e]
    refine (enorm_smul_sub_smul_sq_le _ _ _ _).trans ?_
    gcongr
    · rw [enorm_le_iff_norm_le]
      exact norm_kerPerpProj_le G mX
    · exact ContinuousLinearMap.le_opENorm _ _
  have h2 : ∑ i, ∑ j,
        ‖diffusionProc P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U i s ω j‖ₑ ^ 2
      ≤ 2 * ‖σ₀‖ₑ ^ 2 + 2 * (‖β₁‖ₑ ^ 2 * (‖AZ‖ₑ * ‖zMat Z ω s‖ₑ) ^ 2) := by
    have e : ∑ i, ∑ j,
          ‖diffusionProc P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U i s ω j‖ₑ ^ 2
        = ‖σ₀ - β₁ • AZ (zMat Z ω s)‖ₑ ^ 2 := by
      rw [enorm_sq_eq_sum, Fintype.sum_prod_type]
      simp only [diffusionProc_of_mem hs]
      rfl
    rw [e]
    refine (enorm_sub_smul_sq_le _ _ _).trans ?_
    gcongr
    exact ContinuousLinearMap.le_opENorm _ _
  have h3 : ∑ i, ∫⁻ e, ‖jumpProc T γ i s ω e‖ₑ ^ 2 ∂ν
      ≤ 2 * ‖h₀‖ₑ ^ 2 + 2 * (‖β₁‖ₑ ^ 2 * (‖AU‖ₑ * ‖uFib ν U ω s‖ₑ) ^ 2) := by
    have e := sum_lintegral_le_enorm_sq hrep
    simp only [← enorm_eq_nnnorm] at e
    simp only [jumpProc_of_mem hs]
    refine e.trans ?_
    change ‖h₀ - β₁ • AU (uFib ν U ω s)‖ₑ ^ 2 ≤ _
    refine (enorm_sub_smul_sq_le _ _ _).trans ?_
    gcongr
    exact ContinuousLinearMap.le_opENorm _ _
  have h4 : ∑ k,
        ‖driverProc P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U k ω s‖ₑ ^ 2
      ≤ 2 * (‖β₂‖ₑ ^ 2 * (‖GX G‖ₑ * ‖stateVec X s ω‖ₑ) ^ 2)
          + 2 * (‖cbar‖ₑ ^ 2 * (‖GX G‖ₑ * ‖mX‖ₑ) ^ 2) := by
    have e : ∑ k,
          ‖driverProc P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U k ω s‖ₑ ^ 2
        = ‖β₂ • GX G (stateVec X s ω) + cbar • GX G mX‖ₑ ^ 2 := by
      rw [enorm_sq_eq_sum]
      simp only [driverProc_of_mem hs]
      rfl
    rw [e]
    refine (enorm_smul_add_smul_sq_le _ _ _ _).trans ?_
    gcongr <;> exact ContinuousLinearMap.le_opENorm _ _
  have h5 : ∑ k, ∑ j, ‖Z k s ω j‖ₑ ^ 2 ≤ ‖zMat Z ω s‖ₑ ^ 2 := (enorm_zMat_sq Z ω s).ge
  have h6 : ∑ k, ∫⁻ e, ‖U k s ω e‖ₑ ^ 2 ∂ν ≤ ‖uFib ν U ω s‖ₑ ^ 2 := by
    have e := sum_lintegral_le_enorm_sq (coeFn_uLift (u := fun e k => U k s ω e) hUm).symm
    simp only [← enorm_eq_nnnorm] at e
    exact e
  calc coeffDensity ν P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) X Y Z U γ ω s
      ≤ 2 * (‖abar‖ₑ ^ 2 * ‖mX‖ₑ ^ 2) + 2 * (‖β₁‖ₑ ^ 2 * (‖AX‖ₑ * ‖stateVec Y s ω‖ₑ) ^ 2)
        + (2 * ‖σ₀‖ₑ ^ 2 + 2 * (‖β₁‖ₑ ^ 2 * (‖AZ‖ₑ * ‖zMat Z ω s‖ₑ) ^ 2))
        + (2 * ‖h₀‖ₑ ^ 2 + 2 * (‖β₁‖ₑ ^ 2 * (‖AU‖ₑ * ‖uFib ν U ω s‖ₑ) ^ 2))
        + (2 * (‖β₂‖ₑ ^ 2 * (‖GX G‖ₑ * ‖stateVec X s ω‖ₑ) ^ 2)
          + 2 * (‖cbar‖ₑ ^ 2 * (‖GX G‖ₑ * ‖mX‖ₑ) ^ 2))
        + ‖zMat Z ω s‖ₑ ^ 2 + ‖uFib ν U ω s‖ₑ ^ 2 :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6
    _ ≤ 2 * (‖abar‖ₑ ^ 2 * ‖mX‖ₑ ^ 2) + 2 * (‖β₁‖ₑ ^ 2 * (‖AX‖ₑ * ‖stateVec Y s ω‖ₑ) ^ 2)
        + (2 * ‖σ₀‖ₑ ^ 2 + 2 * (‖β₁‖ₑ ^ 2 * (‖AZ‖ₑ * BZ) ^ 2))
        + (2 * ‖h₀‖ₑ ^ 2 + 2 * (‖β₁‖ₑ ^ 2 * (‖AU‖ₑ * BU) ^ 2))
        + (2 * (‖β₂‖ₑ ^ 2 * (‖GX G‖ₑ * ‖stateVec X s ω‖ₑ) ^ 2)
          + 2 * (‖cbar‖ₑ ^ 2 * (‖GX G‖ₑ * ‖mX‖ₑ) ^ 2))
        + BZ ^ 2 + BU ^ 2 := by
        gcongr
    _ = _ := by ring

end Density

end Dissertation.Aposteriori
