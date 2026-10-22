/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.LinearGenerator
import APosteriori.WellPosedness.Existence.PaperAdmissible
import LevyStochCalc.Brownian.MultidimItoCongr
import LevyStochCalc.Poisson.CompensatedNonpos

/-!
# Redefinition on a null set of times defines the same continuous-time model

Remark 3.2 of the a-posteriori paper: redefining the coefficients `b, σ, h, f` on a Lebesgue-null
set `S` of times does not change the solutions of (1.1). The equations see the interior
coefficients only through the drift, diffusion and driver processes along the solution
`Θ = (X, Y, Z, U)`, which change only on `S × Ω`, and through the jump coefficient at almost every
time. The time integrals `∫ b(s, Θ_s, μ_s) ds` and `∫ f(s, Θ_s, μ_s) ds` and the energies see the
integrands only up to `ds`-null sets, the Itô integral `∫ σ(s, Θ_s, μ_s) dW_s` only up to
`ds ⊗ dP`-null sets, and the representation of the jump coefficient by `γ` is asked at almost
every time. The terminal function is not redefined.

The solution notion `PaperWeakSolution` stores, besides the identities, the joint and
progressive measurability of the three coefficient processes along `Θ`. These are pointwise
conditions, not invariant under a change on `S × Ω`, so they enter as a hypothesis on the
redefined coefficients: for coefficients `C` and `C'` agreeing off a null set of times, a solution
in `ℍ²_weak` for `C` whose coefficient processes for `C'` are jointly and progressively measurable
is a solution for `C'`, with the same `(X, Y, Z, U)`, the same representative `γ` and the same
initial datum (`PaperWeakSolution.of_agreeOff`). Under the standing assumptions of the paper —
the joint Borel measurability of §2.3 with the Hilbert-norm `W₂`, Assumption 2.2 and Assumption 2.3
along the diagonal — for `T ≥ 0` and `S` measurable, these measurability conditions hold along every
tuple of `ℍ²_weak` for both `C` and its redefinition by the linear generator, and the solutions in
`ℍ²_weak` coincide (`paperWeakSolution_redefineOn_iff`).

## Main definitions

* `AgreeOff` — the interior coefficients agree at every time off `S`, and the terminal functions
  agree.
* `CoeffProcMeas` — the drift, diffusion and driver processes along `Θ` are jointly and
  progressively measurable.

## Main statements

* `agreeOff_redefineOn` — the redefinition on `S` agrees with `C` off `S`.
* `PaperWeakSolution.of_agreeOff` — a solution in `ℍ²_weak` for `C` is a solution for `C'` with
  the same data, given the measurability of the processes of `C'`.
* `paperWeakSolution_redefineOn_iff` — under the standing assumptions, the redefinition on a
  measurable null set has the same solutions in `ℍ²_weak`.
* `coeffOrigin_of_agreeOff`, `diagonalLipschitzH_of_agreeOff` — Assumption 2.2 and Assumption 2.3
  along the diagonal pass to coefficients agreeing off a null set of times.
* `paperWeakSolution_iff_of_agreeOff` — two jointly Borel coefficient systems agreeing off a null
  set of times, one of them under Assumptions 2.2 and 2.3, have the same solutions in `ℍ²_weak`.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law APosteriori.Law
open scoped NNReal ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.BrownianPoisson
        MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability
            MVFBSDEJ.WellPosedness.Existence LevyStochCalc

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  {n m d : ℕ}

/-! ### Coefficients agreeing off a set of times -/

/-- The coefficients `C` and `C'` agree off the set `S` of times: the drift, the diffusion, the
jump coefficient and the driver agree at every time outside `S`, at every tuple and law, and the
terminal functions agree. -/
structure AgreeOff (S : Set ℝ) (C C' : Coeffs ν n m d) : Prop where
  b : ∀ t ∉ S, ∀ θ μ, C'.b t θ μ = C.b t θ μ
  σ : ∀ t ∉ S, ∀ θ μ, C'.σ t θ μ = C.σ t θ μ
  h : ∀ t ∉ S, ∀ θ μ, C'.h t θ μ = C.h t θ μ
  f : ∀ t ∉ S, ∀ θ μ, C'.f t θ μ = C.f t θ μ
  g : C'.g = C.g

theorem AgreeOff.symm {S : Set ℝ} {C C' : Coeffs ν n m d} (h : AgreeOff S C C') :
    AgreeOff S C' C where
  b t ht θ μ := (h.b t ht θ μ).symm
  σ t ht θ μ := (h.σ t ht θ μ).symm
  h t ht θ μ := (h.h t ht θ μ).symm
  f t ht θ μ := (h.f t ht θ μ).symm
  g := h.g.symm

/-- **The redefinition of `C` on `S` by the linear generator agrees with `C` off `S`.** -/
theorem agreeOff_redefineOn (C : Coeffs ν n m d) (S : Set ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (β₁ β₂ : ℝ) : AgreeOff S C (redefineOn C S G β₁ β₂) where
  b _ ht θ μ := (redefineOn_of_notMem ht θ μ).1
  σ _ ht θ μ := (redefineOn_of_notMem ht θ μ).2.1
  h _ ht θ μ := (redefineOn_of_notMem ht θ μ).2.2.1
  f _ ht θ μ := (redefineOn_of_notMem ht θ μ).2.2.2
  g := redefineOn_g

/-! ### The coefficient processes off the set -/

section Processes

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {S : Set ℝ} {C C' : Coeffs ν n m d}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ}

theorem AgreeOff.driftProc_eq (hC : AgreeOff S C C') {s : ℝ} (hs : s ∉ S) (i : Fin n)
    (ω : Ω) : driftProc P T C' X Y Z U i ω s = driftProc P T C X Y Z U i ω s := by
  simp only [driftProc, Set.indicator_apply, hC.b s hs]

theorem AgreeOff.diffusionProc_eq (hC : AgreeOff S C C') {s : ℝ} (hs : s ∉ S) (i : Fin n)
    (ω : Ω) : diffusionProc P T C' X Y Z U i s ω = diffusionProc P T C X Y Z U i s ω := by
  funext j
  simp only [diffusionProc, Set.indicator_apply, hC.σ s hs]

theorem AgreeOff.driverProc_eq (hC : AgreeOff S C C') {s : ℝ} (hs : s ∉ S) (k : Fin m)
    (ω : Ω) : driverProc P T C' X Y Z U k ω s = driverProc P T C X Y Z U k ω s := by
  simp only [driverProc, Set.indicator_apply, hC.f s hs]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem AgreeOff.terminalVal_eq (hC : AgreeOff S C C') :
    terminalVal P T C' X = terminalVal P T C X := by
  funext k ω
  simp only [terminalVal, hC.g]

omit [IsProbabilityMeasure P] in
/-- A process changed only at the times of a null set has the same energy. -/
theorem energy_congr_of_null (hS0 : volume S = 0) {H H' : Ω → ℝ → ℝ}
    (h : ∀ s ∉ S, ∀ ω, H' ω s = H ω s) :
    Brownian.Ito.energy P T H' = Brownian.Ito.energy P T H :=
  lintegral_congr fun ω => lintegral_congr_ae (ae_restrict_of_ae
    ((measure_eq_zero_iff_ae_notMem.mp hS0).mono fun s hs => by simp only [h s hs ω]))

/-- A path changed only at the times of a null set has the same integral over every set. -/
theorem setIntegral_congr_of_null (hS0 : volume S = 0) {A : Set ℝ} {f f' : ℝ → ℝ}
    (h : ∀ s ∉ S, f' s = f s) : ∫ s in A, f' s = ∫ s in A, f s :=
  integral_congr_ae (ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.mp hS0).mono h))

/-- **The multidimensional Itô integral sees its integrand only off a null set of times**: two
integrands agreeing at every time off a null set have almost surely equal integrals at every
time. -/
theorem multidimStochasticIntegral_congr_of_null (hS0 : volume S = 0)
    (W : Brownian.Multidim.MultidimBrownianMotion P d) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱ : ∀ j : Fin d, Brownian.IsBrownianFiltration (W.W j) ℱ) {Z₁ Z₂ : ℝ → Ω → Fin d → ℝ}
    (hm₁ : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z₁ s ω j))
    (hp₁ : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₁ s ω j)
    (hq₁ : ∀ j : Fin d, ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖Z₁ s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm₂ : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z₂ s ω j))
    (hp₂ : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₂ s ω j)
    (hq₂ : ∀ j : Fin d, ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖Z₂ s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (h : ∀ s ∉ S, ∀ ω, Z₁ s ω = Z₂ s ω) (t : ℝ) :
    Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z₁ hm₁ hp₁ hq₁ t
      =ᵐ[P]
        Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z₂ hm₂ hp₂ hq₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · filter_upwards [Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral_ae_zero_of_nonpos
        W ℱ hℱ Z₁ hm₁ hp₁ hq₁ ht,
      Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral_ae_zero_of_nonpos
        W ℱ hℱ Z₂ hm₂ hp₂ hq₂ ht] with ω h1 h2
    rw [h1, h2]
  · exact Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral_congr_ae W ℱ hℱ hm₁ hp₁ hq₁
      hm₂ hp₂ hq₂ ht (ae_of_all _ fun ω => ae_restrict_of_ae
        ((measure_eq_zero_iff_ae_notMem.mp hS0).mono fun s hs => h s hs ω))

variable (ℱ P T) in
/-- The drift, diffusion and driver processes of `C` along `Θ = (X, Y, Z, U)` are jointly and
progressively measurable. -/
structure CoeffProcMeas (C : Coeffs ν n m d) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) : Prop where
  b_meas : ∀ i, Measurable (Function.uncurry (driftProc P T C X Y Z U i))
  b_prog : ∀ i, Probability.ProgressivelyMeasurable ℱ (driftProc P T C X Y Z U i)
  σ_meas : ∀ i j,
    Measurable (Function.uncurry fun ω s => diffusionProc P T C X Y Z U i s ω j)
  σ_prog : ∀ i j,
    Probability.ProgressivelyMeasurable ℱ fun ω s => diffusionProc P T C X Y Z U i s ω j
  f_meas : ∀ k, Measurable (Function.uncurry (driverProc P T C X Y Z U k))
  f_prog : ∀ k, Probability.ProgressivelyMeasurable ℱ (driverProc P T C X Y Z U k)

theorem PaperAdmissible.coeffProcMeas {γ : Fin n → ℝ → Ω → E → ℝ}
    (h : PaperAdmissible ℱ P T C X Y Z U γ) : CoeffProcMeas ℱ P T C X Y Z U :=
  ⟨h.b_meas, h.b_prog, h.σ_meas, h.σ_prog, h.f_meas, h.f_prog⟩

/-! ### Solutions -/

variable {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}
  {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **A solution in `ℍ²_weak` for `C` is one for coefficients agreeing with `C` off a null set of
times**, with the same data, provided the drift, diffusion and driver processes of the new
coefficients along `Θ` are jointly and progressively measurable. -/
theorem PaperWeakSolution.of_agreeOff (hS0 : volume S = 0) (hC : AgreeOff S C C')
    (hmeas : CoeffProcMeas ℱ P T C' X Y Z U)
    (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) :
    PaperWeakSolution D ℱ hℱW hℱN T C' ξ₀ X Y Z U γ where
  toPaperWeakTuple := h.toPaperWeakTuple
  b_meas := hmeas.b_meas
  b_prog := hmeas.b_prog
  b_sq i := by
    rw [energy_congr_of_null hS0 fun s hs ω => hC.driftProc_eq hs i ω]
    exact h.b_sq i
  σ_meas := hmeas.σ_meas
  σ_prog := hmeas.σ_prog
  σ_sq i j := by
    rw [energy_congr_of_null hS0 fun s hs ω => congrFun (hC.diffusionProc_eq hs i ω) j]
    exact h.σ_sq i j
  γ_meas := h.γ_meas
  γ_prog := h.γ_prog
  γ_sq := h.γ_sq
  f_meas := hmeas.f_meas
  f_prog := hmeas.f_prog
  f_sq k := by
    rw [energy_congr_of_null hS0 fun s hs ω => hC.driverProc_eq hs k ω]
    exact h.f_sq k
  jump_rep := by
    filter_upwards [h.jump_rep, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hS0)]
      with s hs hsS
    filter_upwards [hs] with ω hω
    rw [hC.h s hsS]
    exact hω
  fwd i := by
    obtain ⟨M, hM1, hM2, hM3⟩ := h.fwd i
    refine ⟨M, fun t ht => (hM1 t ht).trans (multidimStochasticIntegral_congr_of_null hS0 _ _ _
      _ _ _ _ _ _ (fun s hs ω => (hC.diffusionProc_eq hs i ω).symm) t), hM2, ?_⟩
    filter_upwards [hM3] with ω hω t ht
    rw [hω t ht, setIntegral_congr_of_null hS0 fun s hs => hC.driftProc_eq hs i ω]
  bwd k := by
    obtain ⟨M, hM1, hM2, hM3⟩ := h.bwd k
    refine ⟨M, hM1, hM2, ?_⟩
    filter_upwards [hM3] with ω hω t ht
    rw [hω t ht, setIntegral_congr_of_null hS0 fun s hs => hC.driverProc_eq hs k ω,
      hC.terminalVal_eq]

/-! ### The redefinition by the linear generator -/

variable {L : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ : ℝ}

/-- Under the standing assumptions, the coefficient processes of `C` and of its redefinition on a
measurable null set are jointly and progressively measurable along every tuple of `ℍ²_weak`. -/
theorem PaperWeakTuple.coeffProcMeas_redefineOn (hΘ : PaperWeakTuple ℱ P ν T X Y Z U)
    (hT : 0 ≤ T) (hS : MeasurableSet S) (hS0 : volume S = 0) (hmeas : CoeffBorelW2 T C)
    (horig : CoeffOrigin T C) (hL : DiagonalLipschitzH ℱ P T L C) :
    CoeffProcMeas ℱ P T C X Y Z U ∧ CoeffProcMeas ℱ P T (redefineOn C S G β₁ β₂) X Y Z U := by
  obtain ⟨_, hA⟩ := hΘ.exists_paperAdmissible_of_coeffBorelW2 hT hmeas horig hL
  obtain ⟨_, hA'⟩ := hΘ.exists_paperAdmissible_of_coeffBorelW2 hT (coeffBorelW2_redefineOn hS hmeas)
    (coeffOrigin_redefineOn hS0 horig) ((diagonalLipschitzH_redefineOn_iff hS0).mpr hL)
  exact ⟨PaperAdmissible.coeffProcMeas hA, PaperAdmissible.coeffProcMeas hA'⟩

/-- **Remark 3.2 in `ℍ²_weak`**: under the standing assumptions, for `T ≥ 0` and a measurable
Lebesgue-null set `S`, the solutions of (1.1) in `ℍ²_weak` for `C` and for its redefinition on `S`
by the linear generator coincide. -/
theorem paperWeakSolution_redefineOn_iff (hT : 0 ≤ T) (hS : MeasurableSet S)
    (hS0 : volume S = 0) (hmeas : CoeffBorelW2 T C) (horig : CoeffOrigin T C)
    (hL : DiagonalLipschitzH ℱ P T L C) :
    PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ
      ↔ PaperWeakSolution D ℱ hℱW hℱN T (redefineOn C S G β₁ β₂) ξ₀ X Y Z U γ := by
  constructor
  · intro h
    exact PaperWeakSolution.of_agreeOff hS0 (agreeOff_redefineOn C S G β₁ β₂)
      (PaperWeakTuple.coeffProcMeas_redefineOn h.toPaperWeakTuple hT hS hS0 hmeas horig hL).2 h
  · intro h
    exact PaperWeakSolution.of_agreeOff hS0 (agreeOff_redefineOn C S G β₁ β₂).symm
      (PaperWeakTuple.coeffProcMeas_redefineOn (G := G) (β₁ := β₁) (β₂ := β₂)
        h.toPaperWeakTuple hT hS hS0 hmeas horig hL).1 h

/-! ### Any two coefficient systems agreeing off a null set -/

/-- **Assumption 2.2 passes to coefficients agreeing off a null set of times**: the origin values
change only on the null set. -/
theorem coeffOrigin_of_agreeOff (hS0 : volume S = 0) (hC : AgreeOff S C C')
    (h : CoeffOrigin T C) : CoeffOrigin T C' := by
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ∉ S := ae_restrict_notMem_of_null hS0
  refine ⟨h.b_memLp.ae_eq ?_, h.σ_memLp.ae_eq ?_, h.h_memLp.ae_eq ?_, h.f_memLp.ae_eq ?_⟩ <;>
    filter_upwards [hae] with t ht
  exacts [(hC.b t ht 0 _).symm, (hC.σ t ht 0 _).symm, (hC.h t ht 0 _).symm,
    (hC.f t ht 0 _).symm]

/-- **Assumption 2.3, interior, along the diagonal, passes to coefficients agreeing off a null
set of times**, with the same constant. -/
theorem diagonalLipschitzH_of_agreeOff (hS0 : volume S = 0) (hC : AgreeOff S C C')
    (h : DiagonalLipschitzH ℱ P T L C) : DiagonalLipschitzH ℱ P T L C' := by
  filter_upwards [h, ae_restrict_notMem_of_null (T := T) hS0] with t ht hS
  simpa only [hC.b t hS, hC.σ t hS, hC.h t hS, hC.f t hS] using ht

/-- **Remark 3.2 in `ℍ²_weak` for any two coefficient systems agreeing off a null set of times**:
if both satisfy the joint Borel measurability of §2.3 with the Hilbert-norm `W₂` and one of them
Assumptions 2.2 and 2.3 along the diagonal, then for `T ≥ 0` the two have the same solutions of
(1.1) in `ℍ²_weak`. -/
theorem paperWeakSolution_iff_of_agreeOff (hT : 0 ≤ T) (hS0 : volume S = 0)
    (hC : AgreeOff S C C') (hmeas : CoeffBorelW2 T C) (hmeas' : CoeffBorelW2 T C')
    (horig : CoeffOrigin T C) (hL : DiagonalLipschitzH ℱ P T L C) :
    PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ
      ↔ PaperWeakSolution D ℱ hℱW hℱN T C' ξ₀ X Y Z U γ := by
  constructor
  · intro h
    obtain ⟨_, hA⟩ := h.toPaperWeakTuple.exists_paperAdmissible_of_coeffBorelW2 hT hmeas'
      (coeffOrigin_of_agreeOff hS0 hC horig) (diagonalLipschitzH_of_agreeOff hS0 hC hL)
    exact PaperWeakSolution.of_agreeOff hS0 hC (PaperAdmissible.coeffProcMeas hA) h
  · intro h
    obtain ⟨_, hA⟩ := h.toPaperWeakTuple.exists_paperAdmissible_of_coeffBorelW2 hT hmeas horig hL
    exact PaperWeakSolution.of_agreeOff hS0 hC.symm (PaperAdmissible.coeffProcMeas hA) h

end Processes

end APosteriori
