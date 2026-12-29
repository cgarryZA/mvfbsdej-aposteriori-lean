/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellAverage
import APosteriori.FreezingStep
import APosteriori.RegState
import APosteriori.RestartedSolution
import APosteriori.WellPosedness.System.HeldComparison
import MVFBSDEJ.WellPosedness.Spec.Thm31
import MVFBSDEJ.WellPosedness.Spec.Thm35

/-!
# First-order increments of the state

Under Assumptions 2.2, 2.3, 2.4, 2.5 and 5.4 the state of a solution `(X, Y, Z, U)` in `𝒮`
satisfies `𝔼|X_t − X_s|² + 𝔼|Y_t − Y_s|² ≤ C (t − s)` for `0 ≤ s ≤ t ≤ T`, so the state part of the
path-regularity modulus is of first order in the mesh. The mark measure is σ-finite.

For `s < t < T`, let `Θ⁰` be the solution on `[t, T]` started from `X_s` and driven by the noise
after `t`, and hold it at `(X_s, V, 0, 0)`, `V = Y⁰_t`, on `[s, t)`. The stability estimate bounds
`Θ − Θ⁰` by the coefficients along the held value over `[s, t)`, hence by
`C (t − s) (1 + 𝔼|X_s|² + 𝔼|V|²)`. As `|V|² ≤ 2|V − Y_s|² + 2|Y_s|²`, the term in `V` is absorbed
when `t − s` is small. The increments up to `t = T` follow in the limit.

## Main statements

* `CoeffTimeRegular.exists_originSq_le` — the origin values are bounded under Assumption 5.4.
* `SolutionSEnl.state_sub_initial_le` — the increment from the initial time.
* `SolutionSEnl.exists_state_increment_le` — the increments of the state.
* `SolutionSEnl.exists_regState_le` — the state part of the path-regularity modulus.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
open APosteriori.WellPosedness.System
open MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.Law
open LevyStochCalc LevyStochCalc.Driver.LevyDriver LevyStochCalc.Probability

universe u v w

section Constants

/-- The stability constant is bounded on a bounded range of horizons. -/
theorem exists_aprioriConst_le (T K KT gG cG α β₁ β₂ lamLow : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, aprioriConst t K KT gG cG α β₁ β₂ lamLow ≤ A := by
  have hc : Continuous fun t : ℝ => aprioriConst t K KT gG cG α β₁ β₂ lamLow := by
    unfold aprioriConst supConst closureConst absorbConst forwardConst backwardConst
    fun_prop
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (0 : ℝ) T))
  exact ⟨max A 0, le_max_right _ _, fun t ht =>
    ((le_abs_self _).trans (hA t ht)).trans (le_max_left _ _)⟩

/-- A finite `S ≤ a + S / 2` in `[0, ∞]` satisfies `S ≤ 2 a`. -/
theorem le_two_mul_of_le_add_half {S a : ℝ≥0∞} (hS : S ≠ ⊤) (h : S ≤ a + S / 2) : S ≤ 2 * a := by
  have h2 : S / 2 ≠ ⊤ := (ENNReal.div_lt_top hS (by norm_num)).ne
  have h1 : S / 2 ≤ a := by
    rw [← ENNReal.add_le_add_iff_right h2, ENNReal.add_halves]
    exact h
  calc S = S / 2 + S / 2 := (ENNReal.add_halves S).symm
    _ ≤ a + a := add_le_add h1 h1
    _ = 2 * a := (two_mul a).symm

end Constants

section Origin

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {T : ℝ} {C : Coeffs ν n m d}

/-- **Under Assumption 5.4 the origin values of the coefficients are bounded** on `[0, T]`. -/
theorem CoeffTimeRegular.exists_originSq_le (h : CoeffTimeRegular T C) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B := by
  have key : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      dist t s < δ →
        dist (C.b t 0 (P2.dirac 0)) (C.b s 0 (P2.dirac 0)) < ε
        ∧ dist (C.σ t 0 (P2.dirac 0)) (C.σ s 0 (P2.dirac 0)) < ε
        ∧ dist (C.h t 0 (P2.dirac 0)) (C.h s 0 (P2.dirac 0)) < ε
        ∧ dist (C.f t 0 (P2.dirac 0)) (C.f s 0 (P2.dirac 0)) < ε := by
    intro ε hε
    set w := growthWeight (0 : TupleH ν n m d) (P2.dirac 0)
    have hw : 0 < w := growthWeight_pos _ _
    have hη : 0 < ε / (2 * w) := by positivity
    obtain ⟨δ, hδ, hω⟩ := h.exists_timeModulus_le hη
    refine ⟨δ / 2, half_pos hδ, fun t ht s hs hts => ?_⟩
    have h0 := norm_sub_le_of_timeModulus_le hη.le (hω (δ / 2) (half_pos hδ) (half_lt_self hδ)) ht
      hs (Real.dist_eq t s ▸ hts.le) (0 : TupleH ν n m d) (P2.dirac 0)
    have h1 : ε / (2 * w) * w < ε := by
      have : ε / (2 * w) * w = ε / 2 := by field_simp
      linarith
    simp only [dist_eq_norm]
    exact ⟨h0.1.trans_lt h1, h0.2.1.trans_lt h1, h0.2.2.1.trans_lt h1, h0.2.2.2.trans_lt h1⟩
  have hb : ContinuousOn (fun t => C.b t 0 (P2.dirac 0)) (Set.Icc 0 T) :=
    Metric.continuousOn_iff.2 fun s hs ε hε => (key ε hε).imp fun δ hδ =>
      ⟨hδ.1, fun t ht hts => (hδ.2 t ht s hs hts).1⟩
  have hσ : ContinuousOn (fun t => C.σ t 0 (P2.dirac 0)) (Set.Icc 0 T) :=
    Metric.continuousOn_iff.2 fun s hs ε hε => (key ε hε).imp fun δ hδ =>
      ⟨hδ.1, fun t ht hts => (hδ.2 t ht s hs hts).2.1⟩
  have hh : ContinuousOn (fun t => C.h t 0 (P2.dirac 0)) (Set.Icc 0 T) :=
    Metric.continuousOn_iff.2 fun s hs ε hε => (key ε hε).imp fun δ hδ =>
      ⟨hδ.1, fun t ht hts => (hδ.2 t ht s hs hts).2.2.1⟩
  have hf : ContinuousOn (fun t => C.f t 0 (P2.dirac 0)) (Set.Icc 0 T) :=
    Metric.continuousOn_iff.2 fun s hs ε hε => (key ε hε).imp fun δ hδ =>
      ⟨hδ.1, fun t ht hts => (hδ.2 t ht s hs hts).2.2.2⟩
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨σ, hσ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  obtain ⟨η, hh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨f, hf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨ENNReal.ofReal b ^ 2 + ENNReal.ofReal σ ^ 2 + ENNReal.ofReal η ^ 2
    + ENNReal.ofReal f ^ 2, by finiteness, fun t ht => ?_⟩
  unfold originSq
  gcongr
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb t ht)
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hσ t ht)
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hh t ht)
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf t ht)

end Origin

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [IsProbabilityMeasure P]
  [MeasurableSpace E] in
/-- `𝔼|p − r|² ≤ 2 𝔼|p − q|² + 2 𝔼|q − r|²`. -/
theorem lintegral_enorm_sub_sq_le {V : Type*} [NormedAddCommGroup V] {p q r : Ω → V}
    (hpq : AEStronglyMeasurable (fun ω => p ω - q ω) P) :
    ∫⁻ ω, ‖p ω - r ω‖ₑ ^ 2 ∂P
      ≤ 2 * ∫⁻ ω, ‖p ω - q ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖q ω - r ω‖ₑ ^ 2 ∂P := by
  rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_left' ((hpq.enorm.pow_const 2).const_mul 2)]
  exact lintegral_mono fun ω => enorm_sub_sq_le_two_mul_add _ _ _

/-- **The increment of the state from the initial time.** Let `(X, Y, Z, U)` be a solution in `𝒮` on
`[0, T]` under Assumptions 2.2–2.5, let `A` bound the stability constant, `B` the squared origin
values of the coefficients on `[0, T]`, and `M` both `𝔼|X_0|²` and `𝔼|Y_0|²`, and put
`κ = 20 (2 L)²`. For `0 < δ < T` with `A κ δ ≤ 1/4`,
`𝔼|X_δ − X_0|² + 𝔼|Y_δ − Y_0|² ≤ 8 A (3 κ M + 2 B) δ`. -/
theorem SolutionSEnl.state_sub_initial_le (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ)
    (hn : 0 < n) (hm : 0 < m) (hd : 0 < d) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : aprioriConst T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ 1 ≤ A)
    {B M : ℝ≥0∞} (hBt : B ≠ ⊤) (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) (hMt : M ≠ ⊤)
    (hX : ∫⁻ ω, ‖stateVec X 0 ω‖ₑ ^ 2 ∂P ≤ M) (hY : ∫⁻ ω, ‖stateVec Y 0 ω‖ₑ ^ 2 ∂P ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hsmall : A * (20 * (2 * L) ^ 2) * δ ≤ 1 / 4) :
    ∫⁻ ω, ‖stateVec X δ ω - stateVec X 0 ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖stateVec Y δ ω - stateVec Y 0 ω‖ₑ ^ 2 ∂P
      ≤ 8 * (ENNReal.ofReal A * (3 * ENNReal.ofReal (20 * (2 * L) ^ 2) * M + 2 * B))
        * ENNReal.ofReal δ := by
  have hT : 0 < T := hδ.trans hδT
  have hTδ : 0 < T - δ := sub_pos.2 hδT
  have h0T : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hδI : δ ∈ Set.Icc (0 : ℝ) T := ⟨hδ.le, hδT.le⟩
  have h0δ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (T - δ) := ⟨le_rfl, hTδ.le⟩
  have hind := indep_iSup_shift hind₀ hδ.le
  have hle := enlJoint_shift_le h𝒢₀ hind₀ hδ.le
  have hle' : ∀ t, 0 ≤ t → enlJoint 𝒢₀ (D.shift δ hδ.le) h𝒢₀ t ≤ enlJoint 𝒢₀ D h𝒢₀ (δ + t) :=
    fun t ht => (hle t).trans (by rw [shiftFiltration_apply, max_eq_left ht])
  have h0le : ∀ t, enlJoint 𝒢₀ (D.shift δ hδ.le) h𝒢₀ 0 ≤ enlJoint 𝒢₀ D h𝒢₀ t := fun t => by
    rw [enlJoint_of_nonpos h𝒢₀ hind le_rfl]
    rcases le_total t 0 with ht | ht
    · rw [enlJoint_of_nonpos h𝒢₀ hind₀ ht]
    · rw [← enlJoint_of_nonpos h𝒢₀ hind₀ le_rfl]
      exact (enlJoint 𝒢₀ D h𝒢₀).mono ht
  obtain ⟨X₁, Y₁, hX₁, hY₁, h₁⟩ := h.toPaperWeakSolution.exists_solves hT
  -- the solution started at `δ` from `X_0`
  have h22 : Assumption22 (enlJoint 𝒢₀ (D.shift δ hδ.le) h𝒢₀) P (T - δ) (C.shift δ)
      (stateVec X₁ 0) := by
    refine ⟨stronglyMeasurable_stateVec (ℱ := enlJoint 𝒢₀ (D.shift δ hδ.le) h𝒢₀) fun i => ?_,
      memLp_iff_forall_coord.2 fun i => (h₁.linearFSDEJ i).memLp h0T, horig.shift hδ.le⟩
    rw [enlJoint_of_nonpos h𝒢₀ hind le_rfl, ← enlJoint_of_nonpos h𝒢₀ hind₀ le_rfl]
    exact (h₁.linearFSDEJ i).X_adapted 0
  obtain ⟨X₂, Y₂, Z₂, U₂, γ₂, h₂, -⟩ := exists_paperSolutionEnl_unique_of_assumptions
    (D.shift δ hδ.le) h𝒢₀ hind hn hm hd hTδ (hJ.shift hδ.le) h22 (h23.shift hδ.le hδT.le hle') hG
    (h25.shift hδ.le hδT.le hle')
  obtain ⟨X₃, Y₃, -, -, h₃⟩ := h₂.toWeak.exists_solves hTδ
  have hX₃0 : ∀ i, X₃ i 0 =ᵐ[P] X₁ i 0 := fun i => (h₃.linearFSDEJ i).initial_ae_eq hTδ.le
  have hmX : ∀ i t, Measurable (X₁ i t) := fun i t =>
    ((h₁.linearFSDEJ i).X_adapted t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t) le_rfl
  have hmY : ∀ k t, Measurable (Y₁ k t) := fun k t =>
    ((h₁.linearBSDEJ k).Y_adapted t).mono ((enlJoint 𝒢₀ D h𝒢₀).le t) le_rfl
  have hmV : ∀ k, Measurable (Y₃ k 0) := fun k =>
    ((h₃.linearBSDEJ k).Y_adapted 0).mono ((enlJoint 𝒢₀ (D.shift δ hδ.le) h𝒢₀).le 0) le_rfl
  have hsv : ∀ {k : ℕ} {V : Fin k → ℝ → Ω → ℝ} {t : ℝ}, (∀ i, Measurable (V i t)) →
      StronglyMeasurable (stateVec V t) := fun hV =>
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hV)).stronglyMeasurable
  have hcmp := h₁.supSize_sub_hold_le hδT.le h₃ hle
    (fun i t => ((h₃.linearFSDEJ i).X_adapted 0).mono (h0le t) le_rfl)
    (fun k t => ((h₃.linearBSDEJ k).Y_adapted 0).mono (h0le t) le_rfl)
    (jointBorel_iff.mp hJ).1.toCoeffBorel hJ.measurable_g_section (crossWitnessEnl D h𝒢₀ hind₀)
    (hF0_enlJoint D h𝒢₀) (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT
    h23.interior.diagonalLipschitz_two_mul
    (lipTerminal_iff_terminalLipschitz.mp h23.terminal).two_mul
    (inv_nonneg.mpr (sq_nonneg (sMin G))) (gCoerciveForward_of_rank hG)
    (gCoerciveBackward_of_rank hG) h25.constants h25.diagonalMonotone h25.terminalMonotone hB
  set S := supSize P ν T (fun i t ω => X₁ i t ω - holdState δ X₃ i t ω)
        (fun k t ω => Y₁ k t ω - holdState δ Y₃ k t ω)
        (fun k t ω j => Z k t ω j - holdMart δ Z₂ k t ω j)
        (fun k t ω e => U k t ω e - holdMark δ U₂ k t ω e) with hS
  set κ := ENNReal.ofReal (20 * (2 * L) ^ 2)
  set a := ENNReal.ofReal A
  set e := ENNReal.ofReal δ
  set v := ∫⁻ ω, ‖stateVec Y₃ 0 ω‖ₑ ^ 2 ∂P
  have hesq : ∀ {k : ℕ} (V : Fin k → ℝ → Ω → ℝ) (t : ℝ),
      ∫⁻ ω, esq (fun i => V i t ω) ∂P = ∫⁻ ω, ‖stateVec V t ω‖ₑ ^ 2 ∂P := fun V t =>
    lintegral_congr fun ω => (enorm_stateVec_sq V t ω).symm
  -- the state differences are at most the size
  have hdiff : ∀ {k : ℕ} (V W : Fin k → ℝ → Ω → ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ,
      ∫⁻ ω, ‖stateVec V t ω - stateVec W 0 ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq fun i => V i t ω - holdState δ W i t ω) ∂P := by
    intro k V W t ht
    refine lintegral_mono fun ω => le_trans (le_of_eq ?_)
      (le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) =>
        esq fun i => V i t ω - holdState δ W i t ω) t ⟨ht.1, ht.2.trans hδT.le⟩)
    simp only [holdState_of_ge W ht.2, esq]
    rw [stateVec, stateVec, ← WithLp.toLp_sub, enorm_toLp_sq]
    simp
  set SX := ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq fun i => X₁ i t ω - holdState δ X₃ i t ω) ∂P
  set SY := ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq fun k => Y₁ k t ω - holdState δ Y₃ k t ω) ∂P
  have hSXY : SX + SY ≤ S := by
    rw [hS, supSize, add_assoc]
    exact le_self_add
  have hδδ : δ ∈ Set.Icc (0 : ℝ) δ := ⟨hδ.le, le_rfl⟩
  have h0δ' : (0 : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨le_rfl, hδ.le⟩
  have hX₁0 : stateVec X₁ 0 = stateVec X 0 := funext fun ω => by simp only [stateVec, hX₁ _ 0 h0T]
  have hX₁δ : stateVec X₁ δ = stateVec X δ := funext fun ω => by simp only [stateVec, hX₁ _ δ hδI]
  have hY₁0 : stateVec Y₁ 0 = stateVec Y 0 := funext fun ω => by simp only [stateVec, hY₁ _ 0 h0T]
  have hY₁δ : stateVec Y₁ δ = stateVec Y δ := funext fun ω => by simp only [stateVec, hY₁ _ δ hδI]
  have hX₃v : stateVec X₃ 0 =ᵐ[P] stateVec X₁ 0 := by
    filter_upwards [ae_all_iff.2 hX₃0] with ω hω
    simp only [stateVec, hω]
  have hx0 : ∫⁻ ω, ‖stateVec X₃ 0 ω‖ₑ ^ 2 ∂P ≤ M := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hX
    filter_upwards [hX₃v] with ω hω
    rw [hω, hX₁0]
  have hv : v ≤ 2 * SY + 2 * M := by
    have h1 := lintegral_enorm_sub_sq_le (P := P) (r := fun _ => 0)
      ((hsv hmV).sub (hsv fun k => hmY k 0)).aestronglyMeasurable
    simp only [sub_zero] at h1
    refine h1.trans (add_le_add (mul_le_mul_right ?_ 2) (mul_le_mul_right (hY₁0 ▸ hY) 2))
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hdiff Y₁ Y₃ 0 h0δ')
    rw [enorm_sub_rev]
  have hvt : v ≠ ⊤ := (lintegral_enorm_sq_lt_top (memLp_iff_forall_coord.2 fun k =>
    (h₃.linearBSDEJ k).memLp_initial hTδ.le)).ne
  have hSle : S ≤ a * (e * (κ * (M + v) + 2 * B)) := by
    refine hcmp.trans ?_
    rw [hesq X₃ 0, hesq Y₃ 0]
    gcongr
    exact ENNReal.ofReal_le_ofReal hA
  have hSt : S ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hSle
  have hhalf : a * e * κ * 2 ≤ 1 / 2 := by
    have : a * e * κ * 2 = ENNReal.ofReal (A * (20 * (2 * L) ^ 2) * δ * 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hA0, ENNReal.ofReal_ofNat]
      ring
    rw [this]
    calc _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hSfin : S ≤ 2 * (a * (3 * κ * M + 2 * B) * e) := by
    refine le_two_mul_of_le_add_half hSt ?_
    calc S ≤ a * (e * (κ * (M + (2 * S + 2 * M)) + 2 * B)) := by
          refine hSle.trans ?_
          gcongr
          refine hv.trans ?_
          gcongr
          exact (le_add_left le_rfl).trans hSXY
      _ = a * (3 * κ * M + 2 * B) * e + a * e * κ * 2 * S := by ring
      _ ≤ a * (3 * κ * M + 2 * B) * e + 1 / 2 * S := by gcongr
      _ = _ := by rw [one_div, mul_comm (2 : ℝ≥0∞)⁻¹ S, ← div_eq_mul_inv]
  have hXinc : ∫⁻ ω, ‖stateVec X δ ω - stateVec X 0 ω‖ₑ ^ 2 ∂P ≤ SX := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hdiff X₁ X₃ δ hδδ)
    filter_upwards [hX₃v] with ω hω
    rw [hω, hX₁0, hX₁δ]
  have hYinc : ∫⁻ ω, ‖stateVec Y δ ω - stateVec Y 0 ω‖ₑ ^ 2 ∂P ≤ 4 * SY := by
    rw [← hY₁0, ← hY₁δ]
    refine (lintegral_enorm_sub_sq_le (q := stateVec Y₃ 0)
      ((hsv fun k => hmY k δ).sub (hsv hmV)).aestronglyMeasurable).trans ?_
    calc _ ≤ 2 * SY + 2 * SY := by
          refine add_le_add (mul_le_mul_right (hdiff Y₁ Y₃ δ hδδ) 2) (mul_le_mul_right ?_ 2)
          refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hdiff Y₁ Y₃ 0 h0δ')
          rw [enorm_sub_rev]
      _ = 4 * SY := by ring
  calc _ ≤ SX + 4 * SY := add_le_add hXinc hYinc
    _ ≤ 4 * (SX + SY) := by
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left zero_le (by norm_num)) le_rfl
    _ ≤ 4 * (2 * (a * (3 * κ * M + 2 * B) * e)) := by gcongr; exact hSXY.trans hSfin
    _ = _ := by ring

/-- **The increments of the state are of first order**: for a solution `(X, Y, Z, U)` in `𝒮` under
Assumptions 2.2–2.5 and 5.4, there is `K < ∞` such that
`𝔼|X_t − X_s|² + 𝔼|Y_t − Y_s|² ≤ K (t − s)` for all `0 ≤ s ≤ t ≤ T`. -/
theorem SolutionSEnl.exists_state_increment_le
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖stateVec X t ω - stateVec X s ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y s ω‖ₑ ^ 2 ∂P ≤ K * ENNReal.ofReal (t - s) := by
  obtain ⟨A, hA0, hA⟩ := exists_aprioriConst_le T (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖
    (sMin G ^ 2)⁻¹ α β₁ β₂ 1
  obtain ⟨B, hBt, hB⟩ := hreg.exists_originSq_le
  set M := (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P)
    + ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨h.X_supE.ne, h.Y_supE.ne⟩
  have hXM : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P ≤ M := fun t ht =>
    (le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P) t
      ht).trans le_self_add
  have hYM : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P ≤ M := fun t ht =>
    (le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P) t
      ht).trans le_add_self
  have hXm : ∀ t ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (stateVec X t) P := fun t ht =>
    ((stronglyMeasurable_stateVec fun k => h.X_adapted k t ht).mono
      ((enlJoint 𝒢₀ D h𝒢₀).le t)).aestronglyMeasurable
  have hYm : ∀ t ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (stateVec Y t) P := fun t ht =>
    ((stronglyMeasurable_stateVec fun k => h.Y_adapted k t ht).mono
      ((enlJoint 𝒢₀ D h𝒢₀).le t)).aestronglyMeasurable
  set c : ℝ := A * (20 * (2 * L) ^ 2)
  have hc : 0 ≤ c := by positivity
  set δ₀ : ℝ := 1 / (4 * (c + 1))
  have hδ₀ : 0 < δ₀ := by positivity
  have hcδ₀ : c * δ₀ ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set K₁ := 8 * (ENNReal.ofReal A * (3 * ENNReal.ofReal (20 * (2 * L) ^ 2) * M + 2 * B))
  have hK₁ : K₁ ≠ ⊤ := by finiteness
  have hδ₀' : ENNReal.ofReal δ₀ ≠ 0 := (ENNReal.ofReal_pos.2 hδ₀).ne'
  set K₂ := K₁ + 8 * M / ENNReal.ofReal δ₀
  have hK₂ : K₂ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hK₁, ENNReal.div_ne_top (by finiteness) hδ₀'⟩
  -- the increments strictly inside the horizon
  have hmain : ∀ s t : ℝ, 0 ≤ s → s < t → t < T →
      ∫⁻ ω, ‖stateVec X t ω - stateVec X s ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y s ω‖ₑ ^ 2 ∂P ≤ K₂ * ENNReal.ofReal (t - s) := by
    intro s t hs hst htT
    have hsT := hst.trans htT
    have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨hs, hsT.le⟩
    have htI : t ∈ Set.Icc (0 : ℝ) T := ⟨hs.trans hst.le, htT.le⟩
    rcases le_or_gt (t - s) δ₀ with hδ | hδ
    · obtain ⟨X', Y', Z', U', γ', h', hX', hY', -, -⟩ := h.restart hJ hs hsT
      have hle : ∀ r, 0 ≤ r → enlJoint (enlJoint 𝒢₀ D h𝒢₀ s) (D.shift s hs)
          ((enlJoint 𝒢₀ D h𝒢₀).le s) r ≤ enlJoint 𝒢₀ D h𝒢₀ (s + r) := fun r hr => by
        rw [← shiftFiltration_enlJoint h𝒢₀ hind₀ hs, shiftFiltration_apply, max_eq_left hr]
      have hX'v : ∀ r ∈ Set.Icc (0 : ℝ) (T - s), stateVec X' r = stateVec X (s + r) :=
        fun r hr => funext fun ω => by simp only [stateVec, hX' _ r hr]
      have hY'v : ∀ r ∈ Set.Icc (0 : ℝ) (T - s), stateVec Y' r = stateVec Y (s + r) :=
        fun r hr => funext fun ω => by simp only [stateVec, hY' _ r hr]
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (T - s) := ⟨le_rfl, by linarith⟩
      have hts : t - s ∈ Set.Icc (0 : ℝ) (T - s) := ⟨by linarith, by linarith⟩
      have key := h'.state_sub_initial_le hn hm hd (hJ.shift hs) (horig.shift hs)
        (h23.shift hs hsT.le hle) hG (h25.shift hs hsT.le hle) hA0
        (hA (T - s) ⟨by linarith, by linarith⟩) hBt
        (fun r hr => hB (s + r) ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩) hMt
        (by rw [hX'v 0 h0, add_zero]; exact hXM s hsI)
        (by rw [hY'v 0 h0, add_zero]; exact hYM s hsI) (sub_pos.2 hst) (by linarith)
        ((mul_le_mul_of_nonneg_left hδ hc).trans hcδ₀)
      rw [hX'v 0 h0, hY'v 0 h0, hX'v _ hts, hY'v _ hts, add_zero, add_sub_cancel] at key
      exact key.trans (mul_le_mul_left le_self_add _)
    · have htriv : ∀ {k : ℕ} (V : Fin k → ℝ → Ω → ℝ), AEStronglyMeasurable (stateVec V t) P →
          ∫⁻ ω, ‖stateVec V t ω‖ₑ ^ 2 ∂P ≤ M → ∫⁻ ω, ‖stateVec V s ω‖ₑ ^ 2 ∂P ≤ M →
          ∫⁻ ω, ‖stateVec V t ω - stateVec V s ω‖ₑ ^ 2 ∂P ≤ 4 * M := by
        intro k V hVm ht hs
        have h1 := lintegral_enorm_sub_sq_le (P := P) (p := stateVec V t) (q := fun _ => 0)
          (r := stateVec V s) (by simpa using hVm)
        simp only [sub_zero, zero_sub, enorm_neg] at h1
        calc _ ≤ 2 * M + 2 * M := h1.trans (by gcongr)
          _ = 4 * M := by ring
      calc _ ≤ 4 * M + 4 * M := add_le_add (htriv X (hXm t htI) (hXM t htI) (hXM s hsI))
            (htriv Y (hYm t htI) (hYM t htI) (hYM s hsI))
        _ = 8 * M / ENNReal.ofReal δ₀ * ENNReal.ofReal δ₀ := by
            rw [ENNReal.div_mul_cancel hδ₀' ENNReal.ofReal_ne_top]
            ring
        _ ≤ K₂ * ENNReal.ofReal (t - s) := by
            gcongr
            exact le_add_self
  refine ⟨2 * K₂, by finiteness, fun s t hs hst htT => ?_⟩
  rcases hst.eq_or_lt with rfl | hst
  · simp
  rcases htT.eq_or_lt with rfl | htT
  swap
  · exact (hmain s t hs hst htT).trans
      (mul_le_mul_left (le_mul_of_one_le_left zero_le (by norm_num)) _)
  -- the increments up to the horizon
  have hsI : s ∈ Set.Icc (0 : ℝ) t := ⟨hs, hst.le⟩
  have htI : t ∈ Set.Icc (0 : ℝ) t := ⟨hT.le, le_rfl⟩
  have hlim : Tendsto (fun N => 2 * regState P t N X Y + 2 * K₂ * ENNReal.ofReal (t - s)) atTop
      (𝓝 (2 * 0 + 2 * K₂ * ENNReal.ofReal (t - s))) :=
    (ENNReal.Tendsto.const_mul (tendsto_regState h.toPaperWeakSolution hT)
      (Or.inr (by norm_num))).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hlim
  refine ge_of_tendsto hlim ?_
  have hdiv : Tendsto (fun N : ℕ => t / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
  filter_upwards [hdiv.eventually (gt_mem_nhds (sub_pos.2 hst)), eventually_gt_atTop 0]
    with N hN hN0
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN0
  have hr : gridPt t N (N - 1) + t / N = t := by
    rw [← gridPt_succ, hN1, gridPt_self t hN0.ne']
  have hNp : 0 < t / N := div_pos hT (Nat.cast_pos.2 hN0)
  set r := gridPt t N (N - 1) with hrdef
  have hsr : s < r := by linarith
  have hrt : r < t := by linarith
  have hrI : r ∈ Set.Icc (0 : ℝ) t := ⟨hs.trans hsr.le, hrt.le⟩
  have h1 : ∫⁻ ω, ‖stateVec X t ω - stateVec X r ω‖ₑ ^ 2 ∂P
      + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y r ω‖ₑ ^ 2 ∂P ≤ regState P t N X Y := by
    refine le_iSup₂_of_le (N - 1) (Finset.mem_range.2 (by omega)) (le_iSup₂_of_le t ?_ le_rfl)
    rw [hN1, gridPt_self t hN0.ne']
    exact ⟨hrt.le, le_rfl⟩
  calc _ ≤ (2 * ∫⁻ ω, ‖stateVec X t ω - stateVec X r ω‖ₑ ^ 2 ∂P
          + 2 * ∫⁻ ω, ‖stateVec X r ω - stateVec X s ω‖ₑ ^ 2 ∂P)
        + (2 * ∫⁻ ω, ‖stateVec Y t ω - stateVec Y r ω‖ₑ ^ 2 ∂P
          + 2 * ∫⁻ ω, ‖stateVec Y r ω - stateVec Y s ω‖ₑ ^ 2 ∂P) :=
        add_le_add (lintegral_enorm_sub_sq_le ((hXm t htI).sub (hXm r hrI)))
          (lintegral_enorm_sub_sq_le ((hYm t htI).sub (hYm r hrI)))
    _ = 2 * (∫⁻ ω, ‖stateVec X t ω - stateVec X r ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y r ω‖ₑ ^ 2 ∂P)
        + 2 * (∫⁻ ω, ‖stateVec X r ω - stateVec X s ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖stateVec Y r ω - stateVec Y s ω‖ₑ ^ 2 ∂P) := by ring
    _ ≤ 2 * regState P t N X Y + 2 * (K₂ * ENNReal.ofReal (r - s)) := by
        gcongr
        exact hmain s r hs hsr hrt
    _ ≤ 2 * regState P t N X Y + 2 * K₂ * ENNReal.ofReal (t - s) := by
        rw [← mul_assoc]
        gcongr

/-- **The state part of the path-regularity modulus is of first order in the mesh**: under
Assumptions 2.2–2.5 and 5.4 there is `K < ∞` with
`max_{i < N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t − X_{t_i}|² + 𝔼|Y_t − Y_{t_i}|²) ≤ K T / N` for every
`N ≥ 1`. -/
theorem SolutionSEnl.exists_regState_le
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ N : ℕ, 0 < N → regState P T N X Y ≤ K * ENNReal.ofReal (T / N) := by
  obtain ⟨K, hK, hinc⟩ := h.exists_state_increment_le hn hm hd hT hJ horig h23 hG h25 hreg
  refine ⟨K, hK, fun N _ => iSup₂_le fun i hi => iSup₂_le fun t ht => ?_⟩
  refine (hinc _ t (gridPt_nonneg hT.le N i) ht.1
    (ht.2.trans (gridPt_le hT.le (Finset.mem_range.1 hi)))).trans ?_
  gcongr
  rw [← gridPt_succ_sub T N i]
  linarith [ht.2]

end APosteriori
