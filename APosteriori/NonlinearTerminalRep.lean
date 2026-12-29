/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.ExponentialWeight
import APosteriori.NonlinearTerminal
import APosteriori.Preamble
import APosteriori.ReflectedMap
import LevyStochCalc.Poisson.CompensatedCongr
import LevyStochCalc.Poisson.DeterministicKernel
import LevyStochCalc.Poisson.IntegrandFibre
import MVFBSDEJ.WellPosedness.System.JumpLeftEnergy

/-!
# The sum and the difference of the states of the scalar feedback system

Let `(X, Y, Z, U)` solve the scalar system with `b = −κ y`, `σ = σ₀ − κ z`, `h = h₀ − κ u`,
`f = κ⁻¹ x` and `Y_T = g(X_T)`. The processes `S = X + κ Y` and `R = X − κ Y` satisfy

`dS = −S dt + σ₀ dW + ∫_E h₀(e) Ñ(dt, de)`,
`dR = R dt + (σ₀ − 2κ Z) dW + ∫_E (h₀(e) − 2κ U(e)) Ñ(dt, de)`,

so `S` has additive noise. Hence, on the horizon `[0, T]`,

`S_T = e^{−T} S₀ + ∫_0^T e^{−(T − s)} σ₀ dW_s + ∫_0^T ∫_E e^{−(T − s)} h₀(e) Ñ(ds, de)`,
`R_T = e^T R₀ + ∫_0^T e^{T − s} (σ₀ − 2κ Z_s) dW_s
  + ∫_0^T ∫_E e^{T − s} (h₀(e) − 2κ U_s(e)) Ñ(ds, de)`,

and `R_T = Γ(S_T)` for the `1`-Lipschitz map `Γ = (id − κ g) ∘ (id + κ g)⁻¹`.

## Main statements

* `SolutionS.exists_nlTerm_representation` — the two representations.
* `SolutionS.initial_nlTerm` — measurability and square integrability of `X₀` and `Y₀`.
* `SolutionS.reflectedMap_terminal` — `Γ(X_T + κ Y_T) = X_T − κ Y_T`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.Law
  LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability

universe u v w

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

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The coordinate of the jump floor is measurable. -/
theorem measurable_coord_floor (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    Measurable fun e => h₀ e 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
    (Lp.stronglyMeasurable h₀).measurable

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The coordinate of the jump floor is square integrable. -/
theorem memLp_coord_floor (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    MemLp (fun e => h₀ e 0) 2 ν :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (Lp.memLp h₀)

omit [MeasurableSpace.CountablyGenerated E] in
/-- The backward equation at the terminal time: `Y_T = ξ` almost surely. -/
theorem linearBSDEJ_terminal_ae_eq {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ}
    {Z : ℝ → Ω → Fin d → ℝ} {U : ℝ → Ω → E → ℝ} (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U)
    (hT : 0 ≤ T) : Y T =ᵐ[P] ξ := by
  filter_upwards [h.eqn T ⟨hT, le_rfl⟩] with ω hω
  simpa using hω

omit [IsProbabilityMeasure P] [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν] in
/-- Almost every point of the horizon has its time in `[0, T]`. -/
theorem ae_time_mem_markedEnergyMeasure :
    ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T), q.2.1 ∈ Set.Icc 0 T :=
  (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
    (ae_restrict_mem measurableSet_Icc)

/-- **The jump coefficient along a solution**: at almost every sample point, time and mark,
`γ_s(e) = h₀(e) − κ U_s(e)`. -/
theorem ae_jumpProc_nlTerm_eq
    (hs : Solves D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) :
    ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T),
      jumpProc T γ 0 q.2.1 q.1 q.2.2 = h₀ q.2.2 0 - κ * U 0 q.2.1 q.1 q.2.2 := by
  have hγm := (hs.linearFSDEJ 0).γ_meas
  have hUm := (hs.linearBSDEJ 0).U_meas
  refine MVFBSDEJ.WellPosedness.Existence.ae_markedEnergyMeasure_of_ae_ae_ae
    (p := fun q => jumpProc T γ 0 q.2.1 q.1 q.2.2 = h₀ q.2.2 0 - κ * U 0 q.2.1 q.1 q.2.2)
    (measurableSet_eq_fun hγm
      (((measurable_coord_floor h₀).comp measurable_snd.snd).sub (hUm.const_mul κ))) ?_
  filter_upwards [hs.jump_rep, hs.ae_ae_memLp_jump, ae_restrict_mem measurableSet_Icc]
    with s h1 h2 hsT
  filter_upwards [h1, h2] with ω h3 h4
  have h5 := MVFBSDEJ.WellPosedness.System.coeFn_uLift h4
  filter_upwards [h3, h5, Lp.coeFn_sub h₀ (κ • uLift ν fun e k => U k s ω e),
    Lp.coeFn_smul κ (uLift ν fun e k => U k s ω e)] with e e1 e2 e3 e4
  rw [jumpProc_of_mem hsT]
  have e5 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) e1
  simp only [nlTermCoeffs, tupleAt, e3, Pi.sub_apply, e4, Pi.smul_apply, e2, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] at e5
  exact e5

/-- **`S_T = X_T + κ Y_T` and `R_T = X_T − κ Y_T` as stochastic integrals.** For a solution of the
scalar feedback system on `[0, T]`, `S_T` is the sum of `e^{−T} S₀` and the integrals of the
deterministic integrands `e^{−(T − s)} σ₀` and `e^{−(T − s)} h₀(e)`, and `R_T` is the sum of
`e^T R₀` and the integrals of integrands `Z', V` with `e^{−(T − s)} V_s(e) = h₀(e) − 2κ U_s(e)`. -/
theorem SolutionS.exists_nlTerm_representation
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : κ ≠ 0) :
    ∃ (I Z' : ∀ _ : Fin d, Brownian.Ito.HorizonIntegrand P ℱ T)
      (J V : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T),
      (∀ j ω, ∀ s ∈ Set.Icc 0 T, (I j).toFun ω s = Real.exp (-(T - s)) * σ₀ (0, j))
      ∧ (∀ ω, ∀ s ∈ Set.Icc 0 T, ∀ e, J.toFun ω s e = Real.exp (-(T - s)) * h₀ e 0)
      ∧ (∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T),
          Real.exp (-(T - q.2.1)) * V.toFun q.1 q.2.1 q.2.2
            = h₀ q.2.2 0 - 2 * κ * U 0 q.2.1 q.1 q.2.2)
      ∧ (fun ω => X 0 T ω + κ * Y 0 T ω) =ᵐ[P] (fun ω =>
          Real.exp (-T) * (X 0 0 ω + κ * Y 0 0 ω)
            + Driver.LevyDriver.jointIntegral hℱW hℱN I J ω)
      ∧ (fun ω => X 0 T ω - κ * Y 0 T ω) =ᵐ[P] (fun ω =>
          Real.exp T * (X 0 0 ω - κ * Y 0 0 ω)
            + Driver.LevyDriver.jointIntegral hℱW hℱN Z' V ω) := by
  obtain ⟨X', Y', hX, hY, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hx := hs.linearFSDEJ 0
  have hy := (hs.linearBSDEJ 0).linearFSDEJ (EventuallyEq.refl _ _) hT.le
  have hjump := ae_jumpProc_nlTerm_eq hs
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
  obtain ⟨I, K, hI, hK, hS⟩ := (hx.linComb hy 1 κ hT.le).exists_terminal_representation hT.le
    (ρ := -1) (fun ω s hs' => by
      rw [hb ω s hs', hf ω s hs']
      field_simp
      ring)
  obtain ⟨Z', V, -, hV, hR⟩ := (hx.linComb hy 1 (-κ) hT.le).exists_terminal_representation hT.le
    (ρ := 1) (fun ω s hs' => by
      rw [hb ω s hs', hf ω s hs']
      field_simp
      ring)
  -- the deterministic jump kernel
  set k : ℝ × E → ℝ := fun z =>
    (Set.Icc 0 T).indicator (fun s => Real.exp (-(T - s))) z.1 * h₀ z.2 0 with hk_def
  have hkm : Measurable k :=
    (((by fun_prop : Measurable fun s : ℝ => Real.exp (-(T - s))).indicator
      measurableSet_Icc).comp measurable_fst).mul ((measurable_coord_floor h₀).comp measurable_snd)
  have hkv : ∀ z : ℝ × E, z.1 ∉ Set.Icc (0 : ℝ) T → k z = 0 := fun z hz => by
    simp only [hk_def, Set.indicator_of_notMem hz, zero_mul]
  have hkK : ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T),
      K.toFun q.1 q.2.1 q.2.2 = k (q.2.1, q.2.2) := by
    filter_upwards [hjump, ae_time_mem_markedEnergyMeasure (P := P) (ν := ν) (T := T)]
      with q h1 h2
    rw [hK q.1 q.2.1 h2, h1]
    simp only [hk_def, Set.indicator_of_mem h2]
    ring_nf
  have hkq : Poisson.Compensated.markedEnergy P ν T (fun _ s e => k (s, e)) ≠ ⊤ := by
    rw [Poisson.Compensated.markedEnergy_eq_eLpNorm_sq (φ := fun _ s e => k (s, e))
      (hkm.comp measurable_snd), ← eLpNorm_congr_ae hkK,
      ← Poisson.Compensated.markedEnergy_eq_eLpNorm_sq K.measurable_uncurry]
    exact K.energy_ne_top
  let J : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T :=
    { toFun := fun _ s e => k (s, e)
      measurable_uncurry := hkm.comp measurable_snd
      progressive := Poisson.Compensated.markedProgressivelyMeasurable_deterministic ℱ hkm
      vanishing := fun _ s e hs' => hkv (s, e) hs'
      energy_ne_top := hkq }
  have hJK : K.integral D.N hℱN =ᵐ[P] J.integral D.N hℱN :=
    Poisson.Compensated.stochasticIntegral_congr_ae D.N hℱN K.toFun J.toFun
      K.measurable_uncurry J.measurable_uncurry K.progressive J.progressive K.sq_int_global
      J.sq_int_global hT hkK
  refine ⟨I, Z', J, V, fun j ω s hs' => ?_, fun ω s hs' e => ?_, ?_, ?_, ?_⟩
  · rw [hI j ω s hs', hσ ω s hs' j]
    ring_nf
  · simp only [J, hk_def, Set.indicator_of_mem hs']
  · filter_upwards [hjump, ae_time_mem_markedEnergyMeasure (P := P) (ν := ν) (T := T)]
      with q h1 h2
    rw [hV q.1 q.2.1 h2, h1, ← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  · filter_upwards [hS, hJK, hx.initial_ae_eq hT.le] with ω h1 h2 h3
    simp only [Driver.LevyDriver.jointIntegral, neg_one_mul, one_mul] at h1 ⊢
    rw [← hX 0 T hTT, ← hY 0 T hTT, ← hX 0 0 h0, ← hY 0 0 h0, ← h2, h3]
    exact h1
  · filter_upwards [hR, hx.initial_ae_eq hT.le] with ω h1 h2
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h1
    rw [← hX 0 T hTT, ← hY 0 T hTT, ← hX 0 0 h0, ← hY 0 0 h0, h2]
    exact h1

/-- The initial values of the two states are measurable at time `0` and square integrable. -/
theorem SolutionS.initial_nlTerm
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T) :
    Measurable[ℱ 0] (X 0 0) ∧ Measurable[ℱ 0] (Y 0 0) ∧ MemLp (X 0 0) 2 P
      ∧ MemLp (Y 0 0) 2 P := by
  obtain ⟨X', Y', hX, hY, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hx := hs.linearFSDEJ 0
  have hy := hs.linearBSDEJ 0
  rw [← hX 0 0 h0, ← hY 0 0 h0]
  exact ⟨hx.X_adapted 0, hy.Y_adapted 0, hx.ξ₀_sq.ae_eq (hx.initial_ae_eq hT.le).symm,
    hy.memLp_initial hT.le⟩

/-- The jump channel of a solution is square integrable in the mark, at almost every time, almost
surely. -/
theorem SolutionS.ae_ae_memLp_jump_nlTerm
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ∀ k, MemLp (fun e => U k s ω e) 2 ν := by
  obtain ⟨X', Y', -, -, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  refine (ae_all_iff.mpr fun k => ?_).mono fun ω hω => ae_all_iff.mpr hω
  let UU : Poisson.Compensated.MarkedHorizonIntegrand P ν ℱ T :=
    { toFun := fun ω s e => U k s ω e
      measurable_uncurry := (hs.linearBSDEJ k).U_meas
      progressive := (hs.linearBSDEJ k).U_prog
      vanishing := (hs.linearBSDEJ k).U_vanish
      energy_ne_top := (hs.linearBSDEJ k).U_sq }
  filter_upwards [UU.ae_fibre_eq] with ω hω
  filter_upwards [hω] with s hs'
  exact (Lp.memLp _).ae_eq hs'

/-- **The terminal condition in the variables `S` and `R`**: `Γ(X_T + κ Y_T) = X_T − κ Y_T` almost
surely, for `Γ = (id − κ g) ∘ (id + κ g)⁻¹`. -/
theorem SolutionS.reflectedMap_terminal
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g σ₀ h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : 0 ≤ κ) (hgm : Monotone g) (hgc : Continuous g) :
    (fun ω => reflectedMap κ g (X 0 T ω + κ * Y 0 T ω))
      =ᵐ[P] fun ω => X 0 T ω - κ * Y 0 T ω := by
  obtain ⟨X', Y', hX, hY, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  filter_upwards [linearBSDEJ_terminal_ae_eq (hs.linearBSDEJ 0) hT.le] with ω hω
  have e : Y 0 T ω = g (X 0 T ω) := by
    rw [← hX 0 T hTT, ← hY 0 T hTT, hω]
    rfl
  rw [e, reflectedMap_apply hκ hgm hgc]

end APosteriori
