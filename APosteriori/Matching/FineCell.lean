/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Matching.CellVector
import APosteriori.Matching.ShiftDifference
import APosteriori.WellPosedness.Stability.AdditiveNoise
import MVFBSDEJ.WellPosedness.Existence.TerminalRepEnl

/-!
# The integrands on a short cell

On a cell `[p, q]` let `L` be the state `S_q = X_q + κ Gᵀ Y_q` less the integral of its drift over
the cell. The conditional means given `ℱ_p` of the integrals over the cell of the integrands of
`Y` are those of the differences of `v_q` at `L` along the noise coefficients, up to an error
governed by the integrals of the drifts over the cell.

## Main definitions

* `MatchingData.frozenState` — the vector `L`.
* `MatchingData.cellErr` — the error of the cell.

## Main statements

* `MatchingData.IsFlow.lintegral_condExp_jump_cell_le` — the jump integrand.
* `MatchingData.IsFlow.lintegral_condExp_brownian_cell_le` — the Brownian integrand.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law LevyStochCalc
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.BrownianPoisson
open MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.Existence
open LevyStochCalc.BSDEJ.HilbertCell LevyStochCalc.Poisson.Compensated
open LevyStochCalc.Brownian.Ito LevyStochCalc.Driver.LevyDriver LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {T L α β₁ β₂ : ℝ}
  {M : MatchingData ν n m d}

namespace MatchingData

/-- The state `S_q` less the integral of its drift over `[p, q]`. -/
noncomputable def frozenState (M : MatchingData ν n m d) (T : ℝ) (X : Fin n → ℝ → Ω → ℝ)
    (Y : Fin m → ℝ → Ω → ℝ) (p q : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  stateVec (M.stateS X Y) q ω - cellVec (M.stateDrift T X Y) p q ω

/-- The error `2K² 𝔼|∫_p^q B|² + 2 𝔼|∫_p^q f|²` of a cell, for the drift `B` of the state `S` and
the driver `f`. -/
noncomputable def cellErr (M : MatchingData ν n m d) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ) (K : ℝ≥0) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) (p q : ℝ) : ℝ≥0∞ :=
  2 * K ^ 2 * ∫⁻ ω, ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 ∂P
    + 2 * ∫⁻ ω, ‖cellVec (driverProc P T M.coeffs X Y Z U) p q ω‖ₑ ^ 2 ∂P

/-- The columns of the constant part of the diffusion. -/
noncomputable def noiseCol (M : MatchingData ν n m d) (j : Fin d) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => M.σ₀ (i, j)

namespace IsFlow

variable {K : ℝ≥0} {u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {ξ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ} {p q : ℝ}

theorem lipschitzWith_apply (h : M.IsFlow D T K u v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin m) :
    LipschitzWith K fun x => v t x k :=
  LipschitzWith.of_dist_le_mul fun x y => by
    refine le_trans ?_ ((h.lip_v t ht).dist_le_mul x y)
    rw [Real.dist_eq, dist_eq_norm]
    exact PiLp.norm_apply_le (v t x - v t y) k

theorem lintegral_drift_lt_top (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hT : 0 ≤ T)
    (hp : 0 ≤ p) (hq : q ≤ T) (i : Fin n) :
    ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖M.stateDrift T X Y i ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
  (lintegral_mono fun _ => lintegral_mono_set (Set.Icc_subset_Icc hp hq)).trans_lt
    (linearFSDEJ_stateS hsol hT i).b_sq.lt_top

theorem stronglyMeasurable_frozenState (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ)
    (hT : 0 ≤ T) (p q : ℝ) :
    StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ q] (M.frozenState T X Y p q) :=
  (stronglyMeasurable_stateS hsol q).sub
    (stronglyMeasurable_cellVec (fun i => (linearFSDEJ_stateS hsol hT i).b_prog) p q)

theorem memLp_stateS (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : MemLp (stateVec (M.stateS X Y) t) 2 P :=
  memLp_toLp_of_forall fun i => (linearFSDEJ_stateS hsol (ht.1.trans ht.2) i).memLp ht

theorem memLp_frozenState (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ T) : MemLp (M.frozenState T X Y p q) 2 P := by
  have hT : 0 ≤ T := hp.trans (hpq.trans hq)
  exact (memLp_stateS hsol ⟨hp.trans hpq, hq⟩).sub
    (memLp_cellVec (fun i => (linearFSDEJ_stateS hsol hT i).b_meas)
      (lintegral_drift_lt_top hsol hT hp hq))

/-- **The error of replacing `Y_q + ∫_p^q f` by `v_q(L)`.** -/
theorem lintegral_sub_frozen_sq_le (h : M.IsFlow D T K u v)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ T)
    (k : Fin m) :
    ∫⁻ ω, ‖(Y k q ω - ∫ s in Set.Icc p q, -driverProc P T M.coeffs X Y Z U k ω s)
        - v q (M.frozenState T X Y p q ω) k‖ₑ ^ 2 ∂P ≤ M.cellErr P T K X Y Z U p q := by
  have hT : 0 ≤ T := hp.trans (hpq.trans hq)
  have hqT : q ∈ Set.Icc 0 T := ⟨hp.trans hpq, hq⟩
  have hm : Measurable fun ω => ‖cellVec (M.stateDrift T X Y) p q ω‖ₑ ^ 2 :=
    ((stronglyMeasurable_cellVec (fun i => (linearFSDEJ_stateS hsol hT i).b_prog) p q).mono
      ((enlJoint 𝒢₀ D h𝒢₀).le q)).enorm.pow_const 2
  rw [cellErr, ← lintegral_const_mul _ hm, ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_left (hm.const_mul _)]
  refine lintegral_mono_ae ?_
  filter_upwards [h.ae_eq_v hsol hqT] with ω hω
  rw [← stateVec_stateS] at hω
  set S := stateVec (M.stateS X Y) q ω
  set IB := cellVec (M.stateDrift T X Y) p q ω
  have e : (Y k q ω - ∫ s in Set.Icc p q, -driverProc P T M.coeffs X Y Z U k ω s)
      - v q (M.frozenState T X Y p q ω) k
      = (v q S - v q (S - IB)) k + cellVec (driverProc P T M.coeffs X Y Z U) p q ω k := by
    rw [integral_neg, cellVec_apply, PiLp.sub_apply, ← hω]
    simp only [frozenState, stateVec, S, IB]
    ring
  rw [e]
  refine (enorm_add_sq_le _ _).trans ?_
  have h1 : ‖(v q S - v q (S - IB)) k‖ₑ ≤ K * ‖IB‖ₑ := by
    refine (PiLp.enorm_apply_le (v q S - v q (S - IB)) k).trans ?_
    have := (h.lip_v q hqT).edist_le_mul S (S - IB)
    simpa [edist_eq_enorm_sub] using this
  have h2 := PiLp.enorm_apply_le (cellVec (driverProc P T M.coeffs X Y Z U) p q ω) k
  calc _ ≤ 2 * (K * ‖IB‖ₑ) ^ 2 + 2 * ‖cellVec (driverProc P T M.coeffs X Y Z U) p q ω‖ₑ ^ 2 := by
        gcongr
    _ = _ := by ring

/-- `v_q(L)` as a datum known at time `0` plus a joint stochastic integral on `[0, q]`. -/
theorem exists_frozen_representation (h : M.IsFlow D T K u v) (hd : 0 < d)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T)
    (k : Fin m) :
    ∃ (Z' : ∀ _ : Fin d, HorizonIntegrand P (enlJoint 𝒢₀ D h𝒢₀) q)
      (U' : MarkedHorizonIntegrand P ν (enlJoint 𝒢₀ D h𝒢₀) q) (Y₀ : Ω → ℝ),
      AEStronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ p] Y₀ P ∧ MemLp Y₀ 2 P
      ∧ (fun ω => v q (M.frozenState T X Y p q ω) k) =ᵐ[P] fun ω => Y₀ ω
        + jointIntegral (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
          (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) Z' U' ω := by
  have hT : 0 ≤ T := hp.trans (hpq.le.trans hq)
  have hq0 : 0 < q := hp.trans_lt hpq
  have hF := h.lipschitzWith_apply ⟨hq0.le, hq⟩ k
  have h2 : MemLp (fun ω => v q (M.frozenState T X Y p q ω) k) 2 P := by
    have hm : AEStronglyMeasurable (fun ω => v q (M.frozenState T X Y p q ω) k) P :=
      (hF.continuous.comp_stronglyMeasurable ((stronglyMeasurable_frozenState hsol hT p q).mono
        ((enlJoint 𝒢₀ D h𝒢₀).le q))).aestronglyMeasurable
    have h3 := (MemLp.of_le_mul (memLp_frozenState hsol hp hpq.le hq)
      (hm.sub (aestronglyMeasurable_const (b := v q 0 k))) (Eventually.of_forall fun ω => by
        simpa using hF.norm_sub_le (M.frozenState T X Y p q ω) 0)).add (memLp_const (v q 0 k))
    simpa using h3
  obtain ⟨Yh, Zh, Uh, hh⟩ := hasTerminalRep_enlJoint D h𝒢₀ hind₀ hd hq0 _ h2
    (hF.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_frozenState hsol hT p q)).aestronglyMeasurable
  have hl := hh.linearFSDEJ (EventuallyEq.refl _ _) hq0.le
  obtain ⟨Z', U', -, -, hrep⟩ := hl.exists_jointIntegral hq0.le
  refine ⟨Z', U', Yh 0, ?_, hl.memLp ⟨le_rfl, hq0.le⟩, ?_⟩
  · exact ((hh.Y_adapted 0).mono ((enlJoint 𝒢₀ D h𝒢₀).mono hp)
      le_rfl).stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [hrep, hh.terminal_ae_eq hq0.le] with ω e1 e2
    rw [← e2, e1]
    simp

/-- The state `L` as `S_p` plus the noise of the cell. -/
theorem frozenState_ae_eq (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T)
    {J : Fin n → MarkedHorizonIntegrand P ν (enlJoint 𝒢₀ D h𝒢₀) q}
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => M.H₀ e i) s)
    (i : Fin n) :
    (fun ω => M.frozenState T X Y p q ω i) =ᵐ[P] fun ω =>
      (stateVec (M.stateS X Y) p ω
        + ∑ j, ((D.W.W j).W q ω - (D.W.W j).W p ω) • M.noiseCol j) i
        + (J i).integral D.N (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) ω := by
  have hT : 0 ≤ T := hp.trans (hpq.le.trans hq)
  have hHm : Measurable fun e => M.H₀ e i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (Lp.stronglyMeasurable M.H₀).measurable
  have hH2 : MemLp (fun e => M.H₀ e i) 2 ν := (Lp.memLp M.H₀).eval_piLp i
  filter_upwards [(linearFSDEJ_stateS hsol hT i).ae_eq_add_window
    (c := fun j => M.σ₀ (i, j)) (a := fun e => M.H₀ e i)
    (fun s hs ω j => Set.indicator_of_mem hs _) (fun s hs ω e => Set.indicator_of_mem hs _) hHm hH2
    hp hpq hq (J i) (hJ i)] with ω hω
  change M.stateS X Y i q ω - ∫ s in Set.Icc p q, M.stateDrift T X Y i ω s = _
  rw [hω, PiLp.add_apply]
  have e : (∑ j, ((D.W.W j).W q ω - (D.W.W j).W p ω) • M.noiseCol j) i
      = ∑ j, ((D.W.W j).W q ω - (D.W.W j).W p ω) * M.σ₀ (i, j) := by
    simp [noiseCol]
  rw [e]
  simp only [stateVec]
  ring

/-- **The jump integrand on a cell.** -/
theorem lintegral_condExp_jump_cell_le (h : M.IsFlow D T K u v) (hd : 0 < d)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T)
    (k : Fin m) :
    ∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc p q, l2Class ν (U k s ω) | enlJoint 𝒢₀ D h𝒢₀ p]) ω
        - (P[fun ω => (q - p) • addOnePointClass ν (fun x => v q x k) M.H₀
            (M.frozenState T X Y p q ω) | enlJoint 𝒢₀ D h𝒢₀ p]) ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (q - p) * M.cellErr P T K X Y Z U p q := by
  have hT : 0 ≤ T := hp.trans (hpq.le.trans hq)
  obtain ⟨J, hJ⟩ := exists_windowKernel (T := q) P (enlJoint 𝒢₀ D h𝒢₀) hp le_rfl
    (Lp.stronglyMeasurable M.H₀).measurable (Lp.memLp M.H₀)
  obtain ⟨G, V, Y₀, -, hV, hY₀, hY₀2, hrep⟩ :=
    ((hsol.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _) hT).exists_window_representation hp
      hpq.le hq
  obtain ⟨Z', U', Y₀', hY₀', hY₀2', hrep'⟩ := h.exists_frozen_representation hd hsol hp hpq hq k
  have key := lintegral_condExp_cell_sub_addOnePoint_frozen_sq_le
    (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
    (crossWitnessEnl D h𝒢₀ hind₀) hp hpq le_rfl hJ
    ((stronglyMeasurable_stateS hsol p).aestronglyMeasurable)
    (memLp_stateS hsol ⟨hp, hpq.le.trans hq⟩) (frozenState_ae_eq hsol hp hpq hq hJ)
    (h.lipschitzWith_apply ⟨hp.trans hpq.le, hq⟩ k) hY₀ hY₀2 hrep hY₀' hY₀2' hrep'
  have e : (fun ω => ∫ s in Set.Icc p q, V.fibre ω s)
      = fun ω => ∫ s in Set.Icc p q, l2Class ν (U k s ω) := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    exact congrArg (l2Class ν) (funext fun e => hV ω s ⟨hp.trans hs.1, hs.2⟩ e)
  rw [e] at key
  exact key.trans (by gcongr; exact h.lintegral_sub_frozen_sq_le hsol hp hpq.le hq k)

/-- **The Brownian integrand on a cell.** -/
theorem lintegral_condExp_brownian_cell_le (h : M.IsFlow D T K u v) (hd : 0 < d)
    (hsol : M.SolvesEnl D h𝒢₀ hind₀ T ξ X Y Z U γ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T)
    (k : Fin m) (j : Fin d) {η : ℝ} (hη0 : 0 < η) (hη : η ^ 2 ≤ q - p) :
    ∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc p q, Z k s ω j | enlJoint 𝒢₀ D h𝒢₀ p]) ω
        - (q - p) / η * (P[fun ω => v q (M.frozenState T X Y p q ω + η • M.noiseCol j) k
            - v q (M.frozenState T X Y p q ω) k | enlJoint 𝒢₀ D h𝒢₀ p]) ω‖ₑ ^ 2 ∂P
      ≤ 2 * (ENNReal.ofReal (q - p) * M.cellErr P T K X Y Z U p q)
        + 2 * ENNReal.ofReal ((η * (K * √((q - p) * ∑ j, ‖M.noiseCol j‖ ^ 2))) ^ 2) := by
  have hT : 0 ≤ T := hp.trans (hpq.le.trans hq)
  obtain ⟨J, hJ⟩ := exists_windowKernel (T := q) P (enlJoint 𝒢₀ D h𝒢₀) hp le_rfl
    (Lp.stronglyMeasurable M.H₀).measurable (Lp.memLp M.H₀)
  obtain ⟨G, V, Y₀, hG, -, hY₀, hY₀2, hrep⟩ :=
    ((hsol.linearBSDEJ k).linearFSDEJ (EventuallyEq.refl _ _) hT).exists_window_representation hp
      hpq.le hq
  obtain ⟨Z', U', Y₀', hY₀', hY₀2', hrep'⟩ := h.exists_frozen_representation hd hsol hp hpq hq k
  have key := lintegral_condExp_cell_sub_shift_frozen_sq_le
    (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
    (crossWitnessEnl D h𝒢₀ hind₀) hp hpq le_rfl hη0 hη hJ
    ((stronglyMeasurable_stateS hsol p).aestronglyMeasurable)
    (memLp_stateS hsol ⟨hp, hpq.le.trans hq⟩) (frozenState_ae_eq hsol hp hpq hq hJ)
    (h.lipschitzWith_apply ⟨hp.trans hpq.le, hq⟩ k) hY₀ hY₀2 hrep hY₀' hY₀2' hrep' j
  have e : (fun ω => ∫ s in Set.Icc p q, (G j).toFun ω s)
      = fun ω => ∫ s in Set.Icc p q, Z k s ω j := by
    funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun s hs => hG j ω s ⟨hp.trans hs.1, hs.2⟩
  rw [e] at key
  refine key.trans ?_
  gcongr
  exact h.lintegral_sub_frozen_sq_le hsol hp hpq.le hq k

end IsFlow

end MatchingData

end APosteriori
