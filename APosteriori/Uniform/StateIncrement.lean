/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Uniform.AprioriBound

/-!
# First-order increments of the state with an explicit constant

The constant of the first-order bound `𝔼|X_t − X_s|² + 𝔼|Y_t − Y_s|² ≤ K (t − s)` is an explicit
function of a bound `A` of the stability constant on the horizons in `[0, T]`, the Lipschitz
constant `L`, a bound `B` of the squared origin values and a bound `M` of the second moments.

## Main statements

* `stateIncrConst` — the constant.
* `SolutionSEnl.state_increment_le` — the increments of the state.
* `SolutionSEnl.regState_le` — the state part of the path-regularity modulus.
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

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- The constant of the first-order bound of the increments of the state, as a function of the
stability constant `A`, the Lipschitz constant `L`, the bound `B` of the squared origin values and
the bound `M` of the second moments. -/
noncomputable def stateIncrConst (A L : ℝ) (B M : ℝ≥0∞) : ℝ≥0∞ :=
  2 * (8 * (ENNReal.ofReal A * (3 * ENNReal.ofReal (20 * (2 * L) ^ 2) * M + 2 * B))
    + 8 * M / ENNReal.ofReal (1 / (4 * (A * (20 * (2 * L) ^ 2) + 1))))

/-- The constant of the increments of the state is finite. -/
theorem stateIncrConst_ne_top {A : ℝ} (hA : 0 ≤ A) (L : ℝ) {B M : ℝ≥0∞} (hB : B ≠ ⊤)
    (hM : M ≠ ⊤) : stateIncrConst A L B M ≠ ⊤ := by
  have h0 : (0 : ℝ) < 1 / (4 * (A * (20 * (2 * L) ^ 2) + 1)) := by positivity
  have h1 := ENNReal.div_ne_top (show 8 * M ≠ ⊤ by finiteness) (ENNReal.ofReal_pos.2 h0).ne'
  unfold stateIncrConst
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨by finiteness, h1⟩)

/-- **The increments of the state are of first order**: for a solution `(X, Y, Z, U)` in `𝒮` under
Assumptions 2.2–2.5, with squared origin values at most `B` on `[0, T]`, second moments at most `M`
and stability constants at most `A`,
`𝔼|X_t − X_s|² + 𝔼|Y_t − Y_s|² ≤ K (t − s)` for `0 ≤ s ≤ t ≤ T` with `K = stateIncrConst A L B M`.
-/
theorem SolutionSEnl.state_increment_le
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) T, aprioriConst t (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖
      (sMin G ^ 2)⁻¹ α β₁ β₂ 1 ≤ A)
    {B M : ℝ≥0∞} (hBt : B ≠ ⊤) (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) (hMt : M ≠ ⊤)
    (hM : (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P)
      + ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∫⁻ ω, ‖stateVec X t ω - stateVec X s ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y s ω‖ₑ ^ 2 ∂P
      ≤ stateIncrConst A L B M * ENNReal.ofReal (t - s) := by
  have hXM : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P ≤ M := fun t ht =>
    (le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P) t
      ht).trans (le_self_add.trans hM)
  have hYM : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P ≤ M := fun t ht =>
    (le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P) t
      ht).trans (le_add_self.trans hM)
  have hXm : ∀ t ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (stateVec X t) P := fun t ht =>
    ((stronglyMeasurable_stateVec fun k => h.X_adapted k t ht).mono
      ((enlJoint 𝒢₀ D h𝒢₀).le t)).aestronglyMeasurable
  have hYm : ∀ t ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (stateVec Y t) P := fun t ht =>
    ((stronglyMeasurable_stateVec fun k => h.Y_adapted k t ht).mono
      ((enlJoint 𝒢₀ D h𝒢₀).le t)).aestronglyMeasurable
  set c : ℝ := A * (20 * (2 * L) ^ 2)
  have hc : 0 ≤ c := by positivity
  set δ₀ : ℝ := 1 / (4 * (c + 1)) with hδ₀def
  have hδ₀ : 0 < δ₀ := by positivity
  have hcδ₀ : c * δ₀ ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set K₁ := 8 * (ENNReal.ofReal A * (3 * ENNReal.ofReal (20 * (2 * L) ^ 2) * M + 2 * B))
  have hδ₀' : ENNReal.ofReal δ₀ ≠ 0 := (ENNReal.ofReal_pos.2 hδ₀).ne'
  set K₂ := K₁ + 8 * M / ENNReal.ofReal δ₀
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
  have hKe : stateIncrConst A L B M = 2 * K₂ := rfl
  rw [hKe]
  clear_value K₂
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

/-- **The state part of the path-regularity modulus is of first order in the mesh**, with the
constant `stateIncrConst A L B M` of the increments of the state. -/
theorem SolutionSEnl.regState_le
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) T, aprioriConst t (10 * (2 * L) ^ 2) (4 * (2 * L) ^ 2) ‖GX G‖
      (sMin G ^ 2)⁻¹ α β₁ β₂ 1 ≤ A)
    {B M : ℝ≥0∞} (hBt : B ≠ ⊤) (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) (hMt : M ≠ ⊤)
    (hM : (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P)
      + ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P ≤ M) (N : ℕ) :
    regState P T N X Y ≤ stateIncrConst A L B M * ENNReal.ofReal (T / N) := by
  refine iSup₂_le fun i hi => iSup₂_le fun t ht => ?_
  refine (h.state_increment_le hn hm hd hT hJ horig h23 hG h25 hA0 hA hBt hB hMt hM
    (gridPt_nonneg hT.le N i) ht.1
    (ht.2.trans (gridPt_le hT.le (Finset.mem_range.1 hi)))).trans ?_
  gcongr
  rw [← gridPt_succ_sub T N i]
  linarith [ht.2]

end APosteriori
