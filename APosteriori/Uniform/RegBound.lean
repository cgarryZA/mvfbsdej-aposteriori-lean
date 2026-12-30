/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Uniform.HeldDistance
import APosteriori.Uniform.StateIncrement

/-!
# Path regularity with constants depending on the data only

Let the dimensions, the horizon `T`, the structural constants `L, α, β₁, β₂, G`, a bound `B` of the
squared values of the coefficients at the origin and a bound `Mξ` of `𝔼|ξ₀|²` be given. The
constants below depend on these alone: they serve every probability space, every driver, every mark
space with a σ-finite mark measure, all coefficients under the assumptions with these constants,
every solution and every grid.

## Main statements

* `solSize`, `SolutionSEnl.supSize_le_solSize` — the size of the solutions.
* `exists_state_increment_le_uniform` — the first-order increments of the state.
* `exists_reg_le_of_martingale_energy_le_uniform` — first-order path regularity from a first-order
  bound of the orthogonal martingale of the scheme.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.Law MVFBSDEJ.WellPosedness

universe u v w

section Size

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L α β₁ β₂ : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ} {B Mξ : ℝ≥0∞}

/-- The bound of the size of a solution by the structural constants, the bound `B` of the squared
origin values and the bound `Mξ` of the second moment of the initial value. -/
noncomputable def solSize (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ) (B Mξ : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ (sMin G ^ 2)⁻¹
    α β₁ β₂ 1) * (Mξ + B + 2 * (ENNReal.ofReal T * B))

/-- The bound of the size of a solution is finite. -/
theorem solSize_ne_top (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ) (hB : B ≠ ⊤)
    (hMξ : Mξ ≠ ⊤) : solSize G L T α β₁ β₂ B Mξ ≠ ⊤ := by
  unfold solSize
  finiteness

/-- **The size of a solution is bounded by the data.** -/
theorem SolutionSEnl.supSize_le_solSize (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) (hBg : ‖C.g 0 (P2.dirac 0)‖ₑ ^ 2 ≤ B)
    (hξ : ∫⁻ ω, esq (fun i => ξ₀ i ω) ∂P ≤ Mξ) :
    supSize P ν T X Y Z U ≤ solSize G L T α β₁ β₂ B Mξ := by
  refine (h.supSize_le_data hT hJ horig h23 hG h25).trans ?_
  unfold solSize
  gcongr
  calc _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) T, B := setLIntegral_mono measurable_const hB
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

end Size

variable {n m d : ℕ} {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {B Mξ : ℝ≥0∞}

/-- **The increments of the state are of first order with a constant depending on the data only.**
Given the horizon, the structural constants, a bound `B` of the squared origin values and a bound
`Mξ` of `𝔼|ξ₀|²`, there is `K < ∞` with `𝔼|X_t − X_s|² + 𝔼|Y_t − Y_s|² ≤ K (t − s)` for
`0 ≤ s ≤ t ≤ T` and `sup_i sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t − X_{t_i}|² + 𝔼|Y_t − Y_{t_i}|²) ≤ K τ`
on every uniform grid, for every solution of every system with these data. -/
theorem exists_state_increment_le_uniform (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (hT : 0 < T)
    (hG : G.rank = min m n) (hBt : B ≠ ⊤) (hMξ : Mξ ≠ ⊤) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
      {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
      [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
      {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
      {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ}
      {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
      {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ},
      SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ → JointBorel T C → OriginValues T C →
      Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
      (∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) → ‖C.g 0 (P2.dirac 0)‖ₑ ^ 2 ≤ B →
      ∫⁻ ω, esq (fun i => ξ₀ i ω) ∂P ≤ Mξ →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫⁻ ω, ‖stateVec X t ω - stateVec X s ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y s ω‖ₑ ^ 2 ∂P ≤ K * ENNReal.ofReal (t - s))
        ∧ ∀ N : ℕ, regState P T N X Y ≤ K * ENNReal.ofReal (T / N) := by
  obtain ⟨A, hA0, hA⟩ := exists_aprioriConst_le T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖
    (sMin G ^ 2)⁻¹ α β₁ β₂ 1
  have hMt := solSize_ne_top (n := n) (m := m) G L T α β₁ β₂ hBt hMξ
  refine ⟨stateIncrConst A L B (solSize G L T α β₁ β₂ B Mξ),
    stateIncrConst_ne_top hA0 L hBt hMt, ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ C ξ₀ X Y Z U γ h hJ horig h23 h25 hB hBg hξ
  have hM := sup_lintegral_le_supSize.trans (h.supSize_le_solSize hT hJ horig h23 hG h25 hB hBg hξ)
  exact ⟨fun s t hs hst ht => h.state_increment_le hn hm hd hT hJ horig h23 hG h25 hA0 hA hBt hB
      hMt hM hs hst ht,
    fun N => h.regState_le hn hm hd hT hJ horig h23 hG h25 hA0 hA hBt hB hMt hM N⟩

/-- **First-order path regularity from the scheme, with a constant depending on the data only.**
Given the horizon, the structural constants, a bound `B` of the squared origin values, a bound `Mξ`
of `𝔼|ξ₀|²` and constants `C₁`, `τ₁ > 0`, there is `K < ∞` with `Reg(τ) ≤ K (τ + ω(τ)²)` on every
uniform grid, for every solution of every system with these data for which `𝔼|Mπ_N|² ≤ C₁ τ` for the
exact solutions of the scheme on the uniform grids with step at most `τ₁`. -/
theorem exists_reg_le_of_martingale_energy_le_uniform (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hG : G.rank = min m n) (hBt : B ≠ ⊤) (hMξ : Mξ ≠ ⊤)
    (C₁ : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
      {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
      [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
      {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
      {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ}
      {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
      {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ},
      SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ → JointBorel T C → OriginValues T C →
      Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
      (∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) → ‖C.g 0 (P2.dirac 0)‖ₑ ^ 2 ≤ B →
      ∫⁻ ω, esq (fun i => ξ₀ i ω) ∂P ≤ Mξ →
      (∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₁ →
        ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
          Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
          ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P ≤ C₁ * (T / N)) →
      ∀ N : ℕ, 0 < N → reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
        ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2) := by
  by_cases hc : Constants n m α β₁ β₂
  swap
  · exact ⟨0, ENNReal.zero_ne_top, fun _ _ _ _ h25 => absurd h25.constants hc⟩
  obtain ⟨Kx, hKx, hx⟩ := exists_state_increment_le_uniform.{u, v, w} (L := L) (α := α) (β₁ := β₁)
    (β₂ := β₂) hn hm hd hT hG hBt hMξ
  have hMt := solSize_ne_top (n := n) (m := m) G L T α β₁ β₂ hBt hMξ
  set M := solSize G L T α β₁ β₂ B Mξ with hMdef
  set A := aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ 1
    with hA
  set Kz := heldConst A L T d B M + 4 * heldWeight A L T d * M with hKz
  have hKzt : Kz ≠ ⊤ := ENNReal.add_ne_top.2 ⟨heldConst_ne_top A L T d hBt hMt,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (heldWeight_ne_top A L T d)) hMt⟩
  set τ₂ := min (wpMesh G L T α β₁ β₂) τ₁
  have h2w : τ₂ ≤ wpMesh G L T α β₁ β₂ := min_le_left _ _
  have h21 : τ₂ ≤ τ₁ := min_le_right _ _
  have hτ₂ : 0 < τ₂ := lt_min (wpMesh_pos hG hm.ne' hn.ne' hT.le hc) hτ₁
  have hτ₂' : ENNReal.ofReal τ₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hτ₂).ne'
  refine ⟨Kx + (Kz * (1 + ENNReal.ofReal |C₁|) + M / ENNReal.ofReal τ₂),
    ENNReal.add_ne_top.mpr ⟨hKx, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hKzt (by finiteness),
      ENNReal.div_ne_top hMt hτ₂'⟩⟩, ?_⟩
  clear_value τ₂
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ C ξ₀ X Y Z U γ h hJ horig h23 h25 hreg hB hBg hξ hE N hN
  have ht := h.toPaperWeakTuple
  have hsize := h.supSize_le_solSize hT hJ horig h23 hG h25 hB hBg hξ
  have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.2 hN)
  rw [reg, add_mul]
  refine add_le_add (((hx h hJ horig h23 h25 hB hBg hξ).2 N).trans
    (mul_le_mul_right le_self_add _)) ?_
  have hLH := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  rcases le_or_gt (T / N) τ₂ with hle | hlt
  · obtain ⟨X₁, Y₁, -, -, hs₁⟩ := h.toPaperWeakSolution.exists_solves hT
    have hX₁ : ∀ a, X₁ a 0 =ᵐ[P] ξ₀ a := fun a => (hs₁.linearFSDEJ a).initial_ae_eq hT.le
    have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨Θπ, hs, hf, h0⟩ := HVecTuple.exists_isScheme_follows_levyL2GridDriversEnl 𝒢₀ D h𝒢₀
      hind₀ hτ hG hm.ne' hn.ne' h25.constants
      (nodeHyps_of_coeffTimeRegular hT (jointBorel_iff.mp hJ).1 hreg hLH
        (lipTerminal_iff_terminalLipschitz.mp h23.terminal) h25.diagonalMonotone
        h25.terminalMonotone N) hJ (hle.trans h2w)
      (fun a => (hs₁.linearFSDEJ a).memLp ⟨le_rfl, hT.le⟩)
      (fun a => ((hs₁.linearFSDEJ a).X_adapted 0).stronglyMeasurable)
    have hξ' : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a := fun a => (h0 a).eventuallyEq.trans (hX₁ a)
    refine ((h.regIntegrand_le_martingale hT hJ horig h23 hG h25 hreg hA hB hsize hτ Θπ hs hf
      hξ').trans ?_).trans (mul_le_mul_left le_self_add _)
    rw [mul_assoc Kz]
    refine mul_le_mul_right ?_ _
    have hM' : ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ofReal_integral_eq_lintegral_ofReal ((Θπ.bwd c).memLp_M _).integrable_sq
        (ae_of_all _ fun ω => sq_nonneg _)]
      refine lintegral_congr fun ω => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    have h3 := (hE N hτ (hle.trans h21) Θπ hs hf hξ').trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) hτ.le)
    rw [hM', add_mul, one_mul]
    refine add_le_add_right ((ENNReal.ofReal_le_ofReal h3).trans ?_) _
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right le_self_add _
  · refine le_trans ?_ (mul_le_mul_left le_add_self _)
    calc _ ≤ M := (regIntegrand_le_supSize ht hT.le).trans hsize
      _ = M / ENNReal.ofReal τ₂ * ENNReal.ofReal τ₂ :=
          (ENNReal.div_mul_cancel hτ₂' ENNReal.ofReal_ne_top).symm
      _ ≤ _ := mul_le_mul_right ((ENNReal.ofReal_le_ofReal hlt.le).trans le_self_add) _

end APosteriori
