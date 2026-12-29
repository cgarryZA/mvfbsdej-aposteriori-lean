/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellApproximation
import APosteriori.Matching.ShiftEnergy

/-!
# The cell defect of the Brownian integrand

Along a solution of the system of matching data the cell defect of each coordinate `Z^{kj}` on the
uniform grid of step `τ` is of order `τ`: on a cell of length `δ` the conditional mean of `Z^{kj}`
is close to `η⁻¹ (v_p(S_p + η σ_j) - v_p(S_p))_k` for `η² = δ^{3/2}`.

## Main statements

* `MatchingData.IsFlow.brownian_cell_le` — the estimate of one cell.
* `MatchingData.IsFlow.exists_cellDefect_brownian_le` — the rate.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc Topology
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

/-- A function known at a time is at least as close to the conditional mean of `g` as to `g`. -/
theorem lintegral_sub_condExp_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ mΩ) {c g : Ω → H}
    (hc : StronglyMeasurable[m₀] c) (hc2 : MemLp c 2 P) (hg : MemLp g 2 P) :
    ∫⁻ ω, ‖c ω - (P[g | m₀]) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖c ω - g ω‖ₑ ^ 2 ∂P := by
  rw [lintegral_enorm_sub_sq_condExp hm hc.aestronglyMeasurable hc2 hg]
  exact le_self_add

namespace MatchingData

namespace IsFlow

variable {K : ℝ≥0} {u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ} {p q : ℝ}

theorem memLp_shiftDiff (h : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (a : EuclideanSpace ℝ (Fin n)) (r : ℝ≥0∞) :
    MemLp (M.shiftDiff v X Y a t) r P :=
  MemLp.of_bound ((h.stronglyMeasurable_shiftDiff hsol ht a).mono
    ((enlJoint 𝒢₀ D h𝒢₀).le t)).aestronglyMeasurable _
    (Eventually.of_forall (h.norm_shiftDiff_le ht a))

theorem memLp_frozen_shift (h : M.IsFlow D T K u v)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hT : 0 ≤ T) (hq : q ∈ Set.Icc 0 T)
    (a : EuclideanSpace ℝ (Fin n)) (k : Fin m) (r : ℝ≥0∞) :
    MemLp (fun ω => v q (M.frozenState T X Y p q ω + a) k - v q (M.frozenState T X Y p q ω) k)
      r P := by
  have hF := h.lipschitzWith_apply hq k
  have hL := (stronglyMeasurable_frozenState hsol hT p q).mono ((enlJoint 𝒢₀ D h𝒢₀).le q)
  refine MemLp.of_bound ((hF.continuous.comp_stronglyMeasurable
    (hL.add_const a)).sub (hF.continuous.comp_stronglyMeasurable hL)).aestronglyMeasurable
    (K * ‖a‖) (Eventually.of_forall fun ω => ?_)
  simpa using hF.norm_sub_le (M.frozenState T X Y p q ω + a) (M.frozenState T X Y p q ω)

/-- **The Brownian integrand on one cell** against the difference quotient of `v_p` at `S_p`. -/
theorem brownian_cell_le (h : M.IsFlow D T K u v) (hd : 0 < d)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T)
    (k : Fin m) (j : Fin d) {η : ℝ} (hη0 : 0 < η) (hη : η ^ 2 ≤ q - p) :
    ENNReal.ofReal (q - p) * ∫⁻ ω, ‖η⁻¹ • M.shiftDiff v X Y (η • M.noiseCol j) p ω k
        - cellAvg (enlJoint 𝒢₀ D h𝒢₀) P (fun ω s => Z k s ω j) p q ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal ((q - p) / η ^ 2)
          * (4 * ∫⁻ ω, ‖M.shiftDiff v X Y (η • M.noiseCol j) q ω
              - M.shiftDiff v X Y (η • M.noiseCol j) p ω‖ₑ ^ 2 ∂P
            + 16 * K ^ 2 * ∫⁻ ω, ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 ∂P)
        + 4 * M.cellErr P T K X Y Z U p q
        + ENNReal.ofReal (4 * (K ^ 2 * ∑ j, ‖M.noiseCol j‖ ^ 2) * η ^ 2) := by
  have hT : 0 ≤ T := hp.trans (hpq.le.trans hq)
  have hpT : p ∈ Set.Icc 0 T := ⟨hp, hpq.le.trans hq⟩
  have hqT : q ∈ Set.Icc 0 T := ⟨hp.trans hpq.le, hq⟩
  have hδ : 0 < q - p := sub_pos.2 hpq
  set a := η • M.noiseCol j
  set V := M.shiftDiff v X Y a
  set g : Ω → ℝ := fun ω => v q (M.frozenState T X Y p q ω + a) k
    - v q (M.frozenState T X Y p q ω) k
  set ℱ := enlJoint 𝒢₀ D h𝒢₀
  set IZ : Ω → ℝ := fun ω => ∫ s in Set.Icc p q, Z k s ω j
  have key := h.lintegral_condExp_brownian_cell_le hd hsol hp hpq hq k j hη0 hη
  have hVpk : StronglyMeasurable[ℱ p] fun ω => V p ω k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
      (h.stronglyMeasurable_shiftDiff hsol hpT a)
  have hVpk2 : MemLp (fun ω => V p ω k) 2 P := (h.memLp_shiftDiff hsol hpT a 2).eval_piLp k
  have hg2 : MemLp g 2 P := h.memLp_frozen_shift hsol hT hqT a k 2
  have hVm : ∀ t ∈ Set.Icc 0 T, Measurable (V t) := fun t ht =>
    ((h.stronglyMeasurable_shiftDiff hsol ht a).mono (ℱ.le t)).measurable
  have hIBm : Measurable fun ω => ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 :=
    ((stronglyMeasurable_cellVec (fun i => (linearFSDEJ_stateS hsol hT i).b_prog) p q).mono
      (ℱ.le q)).enorm.pow_const 2
  -- the first part: the conditional mean of the difference quotient at the frozen state
  have h1 : ∫⁻ ω, ‖V p ω k - (P[g | ℱ p]) ω‖ₑ ^ 2 ∂P
      ≤ 2 * ∫⁻ ω, ‖V q ω - V p ω‖ₑ ^ 2 ∂P
        + 8 * K ^ 2 * ∫⁻ ω, ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 ∂P := by
    refine (lintegral_sub_condExp_sq_le (ℱ.le p) hVpk hVpk2 hg2).trans ?_
    rw [← lintegral_const_mul _ hIBm, ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_add_right _ (hIBm.const_mul _)]
    refine lintegral_mono fun ω => ?_
    have e : V p ω k - g ω = -((V q ω - V p ω) k) + (V q ω k - g ω) := by
      rw [PiLp.sub_apply]; ring
    rw [e]
    refine (enorm_add_sq_le _ _).trans ?_
    rw [enorm_neg]
    calc _ ≤ 2 * ‖V q ω - V p ω‖ₑ ^ 2
          + 2 * (2 * K * ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ) ^ 2 := by
          gcongr
          · exact PiLp.enorm_apply_le (V q ω - V p ω) k
          · exact (h.enorm_shiftDiff_sub_frozen_le hqT a k ω).trans
              (mul_le_mul_right (min_le_left _ _) _)
      _ = _ := by ring
  have hpt : ∀ ω, ‖η⁻¹ • V p ω k - cellAvg ℱ P (fun ω s => Z k s ω j) p q ω‖ₑ ^ 2
      ≤ 2 * (ENNReal.ofReal (η ^ 2)⁻¹ * ‖V p ω k - (P[g | ℱ p]) ω‖ₑ ^ 2)
        + 2 * (ENNReal.ofReal ((q - p) ^ 2)⁻¹
          * ‖(P[IZ | ℱ p]) ω - (q - p) / η * (P[g | ℱ p]) ω‖ₑ ^ 2) := by
    intro ω
    have hsm : ∀ (c x : ℝ), 0 < c → ‖c⁻¹ * x‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2)⁻¹ * ‖x‖ₑ ^ 2 := by
      intro c x hc
      rw [enorm_mul, mul_pow, Real.enorm_of_nonneg (inv_pos.2 hc).le,
        ← ENNReal.ofReal_pow (inv_pos.2 hc).le, inv_pow]
    have e : η⁻¹ • V p ω k - cellAvg ℱ P (fun ω s => Z k s ω j) p q ω
        = η⁻¹ * (V p ω k - (P[g | ℱ p]) ω)
          - (q - p)⁻¹ * ((P[IZ | ℱ p]) ω - (q - p) / η * (P[g | ℱ p]) ω) := by
      change η⁻¹ * V p ω k - (q - p)⁻¹ * (P[IZ | ℱ p]) ω = _
      field_simp
      ring
    rw [e, ← hsm η _ hη0, ← hsm (q - p) _ hδ]
    exact enorm_sub_sq_le _ _
  have hm1 : Measurable fun ω => ‖V p ω k - (P[g | ℱ p]) ω‖ₑ ^ 2 :=
    ((hVpk.sub stronglyMeasurable_condExp).mono (ℱ.le p)).enorm.pow_const 2
  have hS : 0 ≤ ∑ j, ‖M.noiseCol j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have e1 : ENNReal.ofReal (q - p) * ENNReal.ofReal (η ^ 2)⁻¹
      = ENNReal.ofReal ((q - p) / η ^ 2) := by
    rw [← ENNReal.ofReal_mul hδ.le, div_eq_mul_inv]
  have e2 : ENNReal.ofReal (q - p)
      * (ENNReal.ofReal ((q - p) ^ 2)⁻¹ * ENNReal.ofReal (q - p)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_one]
    congr 1
    field_simp
  have e3 : ENNReal.ofReal (q - p) * (ENNReal.ofReal ((q - p) ^ 2)⁻¹
        * ENNReal.ofReal ((η * (K * √((q - p) * ∑ j, ‖M.noiseCol j‖ ^ 2))) ^ 2))
      = ENNReal.ofReal ((K ^ 2 * ∑ j, ‖M.noiseCol j‖ ^ 2) * η ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ.le, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
  calc _ ≤ ENNReal.ofReal (q - p) * (2 * (ENNReal.ofReal (η ^ 2)⁻¹
            * ∫⁻ ω, ‖V p ω k - (P[g | ℱ p]) ω‖ₑ ^ 2 ∂P)
          + 2 * (ENNReal.ofReal ((q - p) ^ 2)⁻¹
            * ∫⁻ ω, ‖(P[IZ | ℱ p]) ω - (q - p) / η * (P[g | ℱ p]) ω‖ₑ ^ 2 ∂P)) := by
        gcongr
        refine (lintegral_mono hpt).trans (le_of_eq ?_)
        rw [lintegral_add_left ((hm1.const_mul _).const_mul _),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (q - p) * (2 * (ENNReal.ofReal (η ^ 2)⁻¹
            * (2 * ∫⁻ ω, ‖V q ω - V p ω‖ₑ ^ 2 ∂P
              + 8 * K ^ 2 * ∫⁻ ω, ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 ∂P))
          + 2 * (ENNReal.ofReal ((q - p) ^ 2)⁻¹
            * (2 * (ENNReal.ofReal (q - p) * M.cellErr P T K X Y Z U p q)
              + 2 * ENNReal.ofReal ((η * (K * √((q - p) * ∑ j, ‖M.noiseCol j‖ ^ 2))) ^ 2)))) := by
        gcongr
    _ = (ENNReal.ofReal (q - p) * ENNReal.ofReal (η ^ 2)⁻¹)
          * (4 * ∫⁻ ω, ‖V q ω - V p ω‖ₑ ^ 2 ∂P
            + 16 * K ^ 2 * ∫⁻ ω, ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 ∂P)
        + 4 * (ENNReal.ofReal (q - p) * (ENNReal.ofReal ((q - p) ^ 2)⁻¹ * ENNReal.ofReal (q - p)))
          * M.cellErr P T K X Y Z U p q
        + 4 * (ENNReal.ofReal (q - p) * (ENNReal.ofReal ((q - p) ^ 2)⁻¹
          * ENNReal.ofReal ((η * (K * √((q - p) * ∑ j, ‖M.noiseCol j‖ ^ 2))) ^ 2))) := by ring
    _ = _ := by
        rw [e1, e2, e3, mul_one, mul_assoc 4 (_ : ℝ) (_ : ℝ),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]

/-- **The cell defect of a coordinate of the Brownian integrand is of first order in the step, and
so is its energy on each cell.** -/
theorem exists_cellDefect_brownian_le (h : M.Admissible T L α β₁ β₂) (hT : 0 < T)
    (hflow : M.IsFlow D T K u v) (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (k : Fin m)
    (j : Fin d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ,
      cellDefect (enlJoint 𝒢₀ D h𝒢₀) P T N (fun ω s => Z k s ω j) ≤ C * ENNReal.ofReal (T / N)
      ∧ ∀ i < N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖Z k s ω j‖ₑ ^ 2
        ∂volume ∂P ≤ C * ENNReal.ofReal (T / N) := by
  obtain ⟨A, -, hA⟩ := Admissible.exists_stabConst_le M T L α β₁ β₂
  set ℱ := enlJoint 𝒢₀ D h𝒢₀
  set σ := M.noiseCol j
  set Cs := M.shiftConst L A K
  have hCs : 0 ≤ Cs := h.shiftConst_nonneg A K
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (K ^ 2 + 2 * Cs * T) * ‖σ‖ₑ ^ 2
  have hC₀ : C₀ ≠ ⊤ := by simp only [C₀]; finiteness
  let η : ℕ → ℝ := fun N => √(T / N * √(T / N))
  have hδ : ∀ N : ℕ, N ≠ 0 → 0 < T / N := fun N hN => by positivity
  have hη0 : ∀ N : ℕ, N ≠ 0 → 0 < η N := fun N hN => by
    have := hδ N hN
    simp only [η]
    positivity
  have hη2 : ∀ N : ℕ, η N ^ 2 = T / N * √(T / N) := fun N => Real.sq_sqrt (by positivity)
  have hsm : ∀ (c : ℝ), 0 < c → ∀ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (c ^ 2)⁻¹ * ‖c • x‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
    intro c hc x
    rw [enorm_smul, mul_pow, Real.enorm_of_nonneg hc.le, ← ENNReal.ofReal_pow hc.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one,
      one_mul]
  have hmem : ∀ N i : ℕ, i ≤ N → gridPt T N i ∈ Set.Icc 0 T := fun N i hi =>
    ⟨gridPt_nonneg hT.le N i, gridPt_le hT.le hi⟩
  set GB : ℝ≥0∞ := ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P
  have hGB : GB ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => (linearFSDEJ_stateS hsol hT.le i).b_sq
  set G := M.driftEnergy P T K X Y Z U
  have hG : G ≠ ⊤ := driftEnergy_ne_top hsol hT.le K
  set Sg : ℝ := K ^ 2 * ∑ j, ‖M.noiseCol j‖ ^ 2
  have hSg : 0 ≤ Sg := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hZ := hsol.linearBSDEJ k
  set A : ℕ → ℕ → Ω → ℝ := fun N i ω =>
    (η N)⁻¹ • M.shiftDiff v X Y (η N • σ) (gridPt T N i) ω k
  have hAm : ∀ N, N ≠ 0 → ∀ i ≤ N, StronglyMeasurable[ℱ (gridPt T N i)] (A N i) := by
    intro N _ i hi
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
      (hflow.stronglyMeasurable_shiftDiff hsol (hmem N i hi) (η N • σ))
    exact h1.const_smul (η N)⁻¹
  have hA2 : ∀ N, N ≠ 0 → ∀ i ≤ N, MemLp (A N i) 2 P := by
    intro N _ i hi
    have h1 := (hflow.memLp_shiftDiff hsol (hmem N i hi) (η N • σ) 2).eval_piLp k
    exact h1.const_smul (η N)⁻¹
  have hAs : ∀ N, N ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin m),
      ‖(η N)⁻¹ • w k‖ₑ ^ 2 ≤ ENNReal.ofReal (η N ^ 2)⁻¹ * ‖w‖ₑ ^ 2 := by
    intro N hN w
    rw [enorm_smul, mul_pow, Real.enorm_of_nonneg (inv_pos.2 (hη0 N hN)).le,
      ← ENNReal.ofReal_pow (inv_pos.2 (hη0 N hN)).le, inv_pow]
    gcongr
    exact PiLp.enorm_apply_le w k
  have hψC : ∀ N, N ≠ 0 → ∀ i ≤ N, ENNReal.ofReal (η N ^ 2)⁻¹
      * M.shiftEnergy P v X Y Cs (η N • σ) (gridPt T N i) ≤ C₀ := by
    intro N hN i hi
    refine (mul_le_mul_right (hflow.shiftEnergy_le (hmem N i hi) hCs (η N • σ)) _).trans ?_
    rw [mul_left_comm, hsm _ (hη0 N hN)]
  have hAC : ∀ N, N ≠ 0 → ∀ i ≤ N, ∫⁻ ω, ‖A N i ω‖ₑ ^ 2 ∂P ≤ C₀ := by
    intro N hN i hi
    refine le_trans ?_ (hψC N hN i hi)
    refine (lintegral_mono fun ω => hAs N hN _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right le_self_add _
  have hAlim : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ENNReal.ofReal (T / N)
      * ∫⁻ ω, ‖A N i ω - cellAvg ℱ P (fun ω s => Z k s ω j) (gridPt T N i)
        (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (T / N) * (4 * C₀ + 4 * G)
        + ENNReal.ofReal √(T / N) * (16 * K ^ 2 * GB + ENNReal.ofReal (4 * Sg * T)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat T
      have h2 : Tendsto (fun N : ℕ => √(T / (N : ℝ))) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp h1
        rwa [Real.sqrt_zero] at this
      have h3 := ENNReal.Tendsto.mul_const (b := 4 * C₀ + 4 * G) (ENNReal.tendsto_ofReal h1)
        (Or.inr (by finiteness))
      have h4 := ENNReal.Tendsto.mul_const (b := 16 * K ^ 2 * GB + ENNReal.ofReal (4 * Sg * T))
        (ENNReal.tendsto_ofReal h2) (Or.inr (by finiteness))
      simpa using h3.add h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    have hle1 : ∀ᶠ N : ℕ in atTop, T / (N : ℝ) ≤ 1 :=
      (tendsto_const_div_atTop_nhds_zero_nat T).eventually_le_const one_pos
    filter_upwards [hle1, eventually_ne_atTop 0] with N hN1 hN
    have hd0 := hδ N hN
    have hη0' := hη0 N hN
    have hηle : η N ^ 2 ≤ T / N := by
      rw [hη2]
      exact mul_le_of_le_one_right hd0.le (Real.sqrt_le_one.2 hN1)
    have hcell : ∀ i ∈ Finset.range N, _ := fun i hi =>
      hflow.brownian_cell_le h.d_pos hsol (gridPt_nonneg hT.le N i)
        (by rw [← sub_pos, gridPt_succ_sub]; exact hd0)
        (gridPt_le hT.le (Finset.mem_range.1 hi)) k j hη0' (by rwa [gridPt_succ_sub])
    simp only [gridPt_succ_sub] at hcell
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have b1 := (sum_lintegral_shiftDiff_sub_le h hT.le hflow hsol hA (η N • σ) hN).trans
      (hflow.shiftEnergy_le ⟨hT.le, le_rfl⟩ hCs (η N • σ))
    have b2 := sum_lintegral_cellVec_sq_le (P := P)
      (fun i => (linearFSDEJ_stateS hsol hT.le i).b_meas) hT.le hN
    have b3 := sum_cellErr_le hsol hT.le hN K
    have c1 : ENNReal.ofReal (T / N / η N ^ 2)
        = ENNReal.ofReal (T / N) * ENNReal.ofReal (η N ^ 2)⁻¹ := by
      rw [← ENNReal.ofReal_mul hd0.le, div_eq_mul_inv]
    have c2 : ENNReal.ofReal (T / N / η N ^ 2) * ENNReal.ofReal (T / N)
        = ENNReal.ofReal √(T / N) := by
      rw [← ENNReal.ofReal_mul (by positivity), hη2]
      congr 1
      have h5 := Real.mul_self_sqrt hd0.le
      have h6 : 0 < √(T / N) := Real.sqrt_pos.2 hd0
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination -(T / N) * h5
    have c3 : (N : ℝ≥0∞) * ENNReal.ofReal (4 * Sg * η N ^ 2)
        = ENNReal.ofReal √(T / N) * ENNReal.ofReal (4 * Sg * T) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hη2]
      congr 1
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      field_simp
    calc _ ≤ ENNReal.ofReal (T / N / η N ^ 2)
          * (4 * (ENNReal.ofReal (K ^ 2 + 2 * Cs * T) * ‖η N • σ‖ₑ ^ 2)
            + 16 * K ^ 2 * (ENNReal.ofReal (T / N) * GB))
          + 4 * (ENNReal.ofReal (T / N) * G) + N * ENNReal.ofReal (4 * Sg * η N ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (T / N) * (4 * (ENNReal.ofReal (K ^ 2 + 2 * Cs * T)
            * (ENNReal.ofReal (η N ^ 2)⁻¹ * ‖η N • σ‖ₑ ^ 2)))
          + (ENNReal.ofReal (T / N / η N ^ 2) * ENNReal.ofReal (T / N)) * (16 * K ^ 2 * GB)
          + 4 * (ENNReal.ofReal (T / N) * G) + N * ENNReal.ofReal (4 * Sg * η N ^ 2) := by
          rw [mul_add]
          nth_rewrite 1 [c1]
          ring
      _ = _ := by
          rw [c2, c3, hsm _ hη0']
          ring
  have hZm := (hZ.Z_meas j).stronglyMeasurable
  refine ⟨2 * C₀, by finiteness, fun N => ⟨?_, fun i hi => ?_⟩⟩ <;> rw [mul_assoc]
  · refine cellDefect_le_of_tendsto (ℱ := ℱ) hT hZm (hZ.Z_prog j) (hZ.Z_sq j).lt_top hC₀
      (ψ := fun N i => ENNReal.ofReal (η N ^ 2)⁻¹
        * M.shiftEnergy P v X Y Cs (η N • σ) (gridPt T N i)) hAm hA2 ?_
      (fun N hN => hψC N hN N le_rfl) hAlim N
    intro N hN i i' hii hi'
    refine le_trans ?_ (mul_le_mul_right (lintegral_shiftDiff_sub_add_le h hflow hsol hA
      (gridPt_nonneg hT.le N i) (gridPt_mono hT.le N hii) (gridPt_le hT.le hi') (η N • σ)) _)
    rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add_left (lintegral_mono fun ω => ?_) _
    simp only [A]
    rw [← smul_sub]
    exact hAs N hN (M.shiftDiff v X Y (η N • σ) (gridPt T N i') ω
      - M.shiftDiff v X Y (η N • σ) (gridPt T N i) ω)
  · exact lintegral_cell_le_of_tendsto (ℱ := ℱ) hT hZm (hZ.Z_prog j) (hZ.Z_sq j).lt_top hAm hA2 hAC
      hAlim hi

end IsFlow

end MatchingData

end APosteriori
