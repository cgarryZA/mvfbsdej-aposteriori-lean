/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.MulDeterministic
import APosteriori.Preamble
import APosteriori.TransferExample
import APosteriori.WellPosedness.Enlarged.BrownianPart
import MVFBSDEJ.WellPosedness.Existence.CoeffPredictable
import MVFBSDEJ.WellPosedness.Existence.ForwardZero
import MVFBSDEJ.WellPosedness.Stability.MomentAt

/-!
# Transfer of a Brownian integrand to the jump integrand: the solution

Let `(X¹, Y¹, Z¹)` solve the scalar system without jumps of coefficients `C₁`, driven by the
Brownian part of a Lévy driver `D`. The system with the appended coordinate has the solution

`X = (X¹, R)`, `Y = (Y¹, R)`, `Z = (Z¹, 0)`, `U = (0, (c/2) Z¹)`,

where `R` solves the linear equation `dR_t = −R_t dt + ∫_E (c/2) Z¹_t Ñ(dt, de)` from `R_0 = 0`.

## Main definitions

* `transferX`, `transferZ`, `transferU` — the coordinate families of the enlarged solution.

## Main statements

* `exists_decay_linearFSDEJ` — the equation for `R` has a solution.
* `solves_transfer` — the enlarged tuple solves the enlarged system.
* `exists_solutionSEnl_transfer` — it does in the class `𝒮`, up to versions of `(Z, U)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace APosteriori

open MVFBSDEJ.Law MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System
  MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.BrownianPoisson
  APosteriori.WellPosedness APosteriori.WellPosedness.Enlarged
  APosteriori.WellPosedness.Stability LevyStochCalc LevyStochCalc.Driver
  LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}

/-! ### The appended coordinate -/

section Decay

/-- A progressively measurable process, constant in the mark, is marked progressively
measurable. -/
theorem markedProgressivelyMeasurable_of_unmarked {ℱ : Filtration ℝ mΩ} {H : Ω → ℝ → ℝ}
    (h : ProgressivelyMeasurable ℱ H) :
    MarkedProgressivelyMeasurable ℱ fun ω s (_ : E) => H ω s := fun t => by
  letI : MeasurableSpace Ω := ℱ t
  exact (h t).comp_measurable
    (by fun_prop : Measurable fun p : Ω × ℝ × E => ((p.1, p.2.1) : Ω × ℝ))

omit [IsProbabilityMeasure P] in
/-- For a probability measure on the marks, the marked energy of a process constant in the mark is
its energy. -/
theorem markedEnergy_of_unmarked [IsProbabilityMeasure ν] (T : ℝ) (H : Ω → ℝ → ℝ) :
    Poisson.Compensated.markedEnergy P ν T (fun ω s _ => H ω s) = Brownian.Ito.energy P T H := by
  simp [Poisson.Compensated.markedEnergy, Brownian.Ito.energy]

variable [SigmaFinite ν] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}

/-- **The linear equation `dR_t = −R_t dt + ∫_E V_t(e) Ñ(dt, de)`, `R_0 = 0`, has a solution**, over
a right-continuous filtration whose right-continuation is constant before `0` and whose time-`0`
field contains the null sets, for `V` marked progressive, of finite energy and vanishing off
`[0, T]`. -/
theorem exists_decay_linearFSDEJ [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 ≤ T)
    {V : ℝ → Ω → E → ℝ} (hVm : Measurable fun p : Ω × ℝ × E => V p.2.1 p.1 p.2.2)
    (hVp : MarkedProgressivelyMeasurable ℱ fun ω s e => V s ω e)
    (hVv : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → V s ω e = 0)
    (hVq : Poisson.Compensated.markedEnergy P ν T (fun ω s e => V s ω e) ≠ ⊤) :
    ∃ R : ℝ → Ω → ℝ, LinearFSDEJ D ℱ hℱW hℱN T (fun _ => 0)
      (fun ω s => (Set.Icc 0 T).indicator (fun s => -R s ω) s) R (fun _ _ _ => 0) V := by
  have hw : Measurable fun s => Real.exp (clampTime T s) :=
    (Real.continuous_exp.comp (continuous_clampTime T)).measurable
  have hB : ∀ s, |Real.exp (clampTime T s)| ≤ Real.exp T := fun s => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (clampTime_mem hT s).2
  obtain ⟨X, hX⟩ := Existence.exists_linearFSDEJ (D := D) (hℱW := hℱW) (hℱN := hℱN) hℱ0 hnull hT
    (ξ₀ := fun _ => (0 : ℝ)) (memLp_const 0) measurable_const (b := fun _ _ => (0 : ℝ))
    measurable_const (Poisson.progressivelyMeasurable_const' 0) (fun _ _ _ => rfl)
    (by simp [Brownian.Ito.energy]) (σ := fun _ _ _ => (0 : ℝ)) (fun _ => measurable_const)
    (fun _ => Poisson.progressivelyMeasurable_const' 0) (fun _ _ _ => rfl)
    (fun _ => by simp [Brownian.Ito.energy])
    (γ := fun s ω e => Real.exp (clampTime T s) * V s ω e)
    ((hw.comp measurable_snd.fst).mul hVm) (markedProgressivelyMeasurable_weight_mul hw hVp)
    (fun ω s e hs => by rw [hVv ω s e hs, mul_zero])
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVq)
      (markedEnergy_weight_mul_le hB (fun ω s e => V s ω e) T))
  have h := hX.mul_deterministic hT (q := fun t => Real.exp (-t)) (q' := fun t => -Real.exp (-t))
    (fun t _ => by
      have := ((hasDerivAt_neg t).exp).hasDerivWithinAt (s := Set.Icc 0 T)
      simpa using this)
    (by fun_prop)
  refine ⟨fun t ω => Real.exp (-clampTime T t) * X t ω, ?_⟩
  convert h using 1
  · funext ω
    simp
  · funext ω s
    by_cases hs : s ∈ Set.Icc 0 T
    · simp [Set.indicator_of_mem hs, clampTime_of_mem hs]
    · simp [Set.indicator_of_notMem hs]
  · funext s ω j
    simp
  · funext s ω e
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Decay

/-! ### The enlarged tuple -/

/-- The family `(X¹, R)`: the coordinate of `X₁` followed by `R`. -/
def transferX (X₁ : Fin 1 → ℝ → Ω → ℝ) (R : ℝ → Ω → ℝ) (i : Fin 2) (t : ℝ) (ω : Ω) : ℝ :=
  (![X₁ 0 t ω, R t ω] : Fin 2 → ℝ) i

/-- The family `(Z¹, 0)`. -/
def transferZ (Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (k : Fin 2) (s : ℝ) (ω : Ω) (j : Fin 1) : ℝ :=
  (![Z₁ 0 s ω j, 0] : Fin 2 → ℝ) k

/-- The family `(0, (c/2) Z¹)`, constant in the mark. -/
noncomputable def transferU (E : Type v) (c : ℝ) (Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (k : Fin 2)
    (s : ℝ) (ω : Ω) (_ : E) : ℝ :=
  (![0, c / 2 * Z₁ 0 s ω 0] : Fin 2 → ℝ) k

section Tuple

variable [IsProbabilityMeasure ν] {c : ℝ} {X₁ Y₁ : Fin 1 → ℝ → Ω → ℝ}
  {Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ} {U₁ : Fin 1 → ℝ → Ω → E → ℝ} {R : ℝ → Ω → ℝ}

omit mΩ in
/-- The jump channel of the enlarged tuple is the constant `(0, (c/2) Z¹)`. -/
theorem uLift_transferU (s : ℝ) (ω : Ω) :
    uLift ν (fun e k => transferU E c Z₁ k s ω e) = constU ν (c / 2 * Z₁ 0 s ω 0) := by
  have h : MemLp (fun e : E => (WithLp.toLp 2 (fun k => transferU E c Z₁ k s ω e) :
      EuclideanSpace ℝ (Fin 2))) 2 ν := memLp_const (WithLp.toLp 2 ![0, c / 2 * Z₁ 0 s ω 0])
  rw [uLift_of_memLp h]
  rfl

omit mΩ [IsProbabilityMeasure ν] in
/-- The first coordinates of the enlarged tuple are the tuple of the system without jumps. -/
theorem headTuple_tupleAt (s : ℝ) (ω : Ω) :
    headTuple (tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁) (transferU E c Z₁) s ω)
      = tupleAt (0 : Measure E) X₁ Y₁ Z₁ U₁ s ω := by
  haveI : Subsingleton (Lp (EuclideanSpace ℝ (Fin 1)) 2 (0 : Measure E)) := lp_zero_subsingleton
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _)))
  · ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · ext p
    obtain rfl : p = (0, 0) := Subsingleton.elim _ _
    rfl

omit mΩ in
/-- The norm of the enlarged tuple is bounded by that of the tuple of the system without jumps and
the appended coordinate. -/
theorem norm_tupleAt_transfer_le (s : ℝ) (ω : Ω) :
    ‖tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁) (transferU E c Z₁) s ω‖
      ≤ (1 + |c|) * ‖tupleAt (0 : Measure E) X₁ Y₁ Z₁ U₁ s ω‖ + |R s ω| := by
  set θ := tupleAt (0 : Measure E) X₁ Y₁ Z₁ U₁ s ω with hθ
  have n0 := norm_nonneg θ
  have hc := abs_nonneg c
  have hR := abs_nonneg (R s ω)
  have hcn := mul_nonneg hc n0
  have hX : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
  have hY : ‖θ.2.1‖ ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
  have hZ : ‖θ.2.2.1‖ ≤ ‖θ‖ :=
    (norm_fst_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have eX : (WithLp.toLp 2 fun i => transferX X₁ R i s ω : EuclideanSpace ℝ (Fin 2))
      = snocX θ.1 (R s ω) := by ext i; fin_cases i <;> rfl
  have eY : (WithLp.toLp 2 fun i => transferX Y₁ R i s ω : EuclideanSpace ℝ (Fin 2))
      = snocX θ.2.1 (R s ω) := by ext i; fin_cases i <;> rfl
  have eZ : (WithLp.toLp 2 fun p : Fin 2 × Fin 1 => transferZ Z₁ p.1 s ω p.2 :
      EuclideanSpace ℝ (Fin 2 × Fin 1)) = snocZ θ.2.2.1 0 := by
    ext ⟨i, j⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases i <;> rfl
  have hz : |Z₁ 0 s ω 0| ≤ ‖θ.2.2.1‖ := PiLp.norm_apply_le θ.2.2.1 (0, 0)
  have hU : ‖constU ν (c / 2 * Z₁ 0 s ω 0)‖ ≤ |c| * ‖θ‖ := by
    rw [norm_constU, abs_mul, abs_div, abs_two]
    have h1 := mul_le_mul_of_nonneg_left (hz.trans hZ) hc
    have h2 := mul_nonneg hc (abs_nonneg (Z₁ 0 s ω 0))
    linarith
  have bX := norm_snocX_le θ.1 (R s ω)
  have bY := norm_snocX_le θ.2.1 (R s ω)
  have bZ := norm_snocZ_le θ.2.2.1 0
  rw [abs_zero] at bZ
  obtain ⟨N, hN⟩ : ∃ N, N = ‖θ‖ := ⟨_, rfl⟩
  rw [← hN] at n0 hcn hX hY hZ hU ⊢
  rw [add_mul, one_mul]
  simp only [tupleAt, Prod.norm_def, uLift_transferU, eX, eY, eZ]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;> linarith

omit [IsProbabilityMeasure P] in
/-- **The enlarged tuple is square integrable exactly when the tuple of the system without jumps
is**, when the appended coordinate is square integrable. -/
theorem memLp_tupleAt_transfer_iff {s : ℝ} (hR : MemLp (R s) 2 P)
    (hm : AEStronglyMeasurable (tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
      (transferU E c Z₁) s) P) :
    MemLp (tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁) (transferU E c Z₁) s) 2 P
      ↔ MemLp (tupleAt (0 : Measure E) X₁ Y₁ Z₁ U₁ s) 2 P := by
  constructor
  · intro h
    have h' := memLp_headTuple h
    simpa only [headTuple_tupleAt (U₁ := U₁)] using h'
  · intro h
    refine ((h.norm.const_mul (1 + |c|)).add hR.abs).of_le hm (ae_of_all _ fun ω => ?_)
    refine (norm_tupleAt_transfer_le (U₁ := U₁) s ω).trans ?_
    exact Real.le_norm_self _

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The law of the first coordinates of the enlarged tuple** is that of the tuple of the system
without jumps. -/
theorem headTupleP2_lawP2_tupleAt {s : ℝ} (hR : MemLp (R s) 2 P)
    (hm : AEStronglyMeasurable (tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
      (transferU E c Z₁) s) P) :
    headTupleP2 (lawP2 P (tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
        (transferU E c Z₁) s))
      = lawP2 P (tupleAt (0 : Measure E) X₁ Y₁ Z₁ U₁ s) := by
  by_cases h : MemLp (tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
      (transferU E c Z₁) s) 2 P
  · rw [lawP2_headTuple h]
    simp only [headTuple_tupleAt (U₁ := U₁)]
  · rw [lawP2_of_not_memLp h, headTupleP2_dirac_zero,
      lawP2_of_not_memLp (mt (memLp_tupleAt_transfer_iff (U₁ := U₁) hR hm).2 h)]

end Tuple

/-! ### The enlarged solution -/

section Solution

variable [IsProbabilityMeasure ν] [MeasurableSpace.CountablyGenerated E]
  {D : LevyDriver.{u, v, w} P 1 ν} {ℱ 𝒦 : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin 1, Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : Poisson.IsPoissonFiltration D.N ℱ}
  {h𝒦W : ∀ j : Fin 1, Brownian.IsBrownianFiltration ((brownianPart D).W.W j) 𝒦}
  {h𝒦N : Poisson.IsPoissonFiltration (brownianPart D).N 𝒦} {T c : ℝ}
  {C₁ : Coeffs (0 : Measure E) 1 1 1} {ξ₁ : Fin 1 → Ω → ℝ} {X₁ Y₁ : Fin 1 → ℝ → Ω → ℝ}
  {Z₁ : Fin 1 → ℝ → Ω → Fin 1 → ℝ} {U₁ γ₁ : Fin 1 → ℝ → Ω → E → ℝ} {R : ℝ → Ω → ℝ}

/-- **The enlarged tuple solves the enlarged system.** Let `(X₁, Y₁, Z₁, U₁)` solve the system
of coefficients `C₁` driven by the Brownian part of `D` over a filtration `𝒦 ≤ ℱ`, and let `R`
solve `dR_t = −R_t dt + ∫_E (c/2) Z¹_t Ñ(dt, de)`, `R_0 = 0`, over `ℱ`. Then
`((X¹, R), (Y¹, R), (Z¹, 0), (0, (c/2) Z¹))` solves the system of coefficients
`transferCoeffs ν c C₁` over `ℱ` with initial value `(X¹_0, 0)`. -/
theorem solves_transfer (hle : ∀ t, 𝒦 t ≤ ℱ t) (hT : 0 ≤ T)
    (h : Solves (brownianPart D) 𝒦 h𝒦W h𝒦N T C₁ ξ₁ X₁ Y₁ Z₁ U₁ γ₁)
    (hR : LinearFSDEJ D ℱ hℱW hℱN T (fun _ => 0)
      (fun ω s => (Set.Icc 0 T).indicator (fun s => -R s ω) s) R (fun _ _ _ => 0)
      (transferU E c Z₁ 1)) :
    Solves D ℱ hℱW hℱN T (transferCoeffs ν c C₁) (fun i ω => (![ξ₁ 0 ω, 0] : Fin 2 → ℝ) i)
      (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁) (transferU E c Z₁) (transferU E c Z₁) := by
  have hX1 := (h.linearFSDEJ 0).of_brownianPart (hℱW := hℱW) (hℱN := hℱN) hle
  have hY1 := (h.linearBSDEJ 0).of_brownianPart (hℱW := hℱW) (hℱN := hℱN) hle
  have hRb := hR.linearBSDEJ hT
  -- the tuple is measurable at each time
  have hm : ∀ s, AEStronglyMeasurable (tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
      (transferU E c Z₁) s) P := fun s => by
    refine ((stronglyMeasurable_tupleAt_of (mΩ := ℱ s) (fun i => ?_) (fun k => ?_)
      (fun k j => ?_) ?_).mono (ℱ.le s)).aestronglyMeasurable
    · fin_cases i
      · exact hX1.X_adapted s
      · exact hR.X_adapted s
    · fin_cases k
      · exact hY1.Y_adapted s
      · exact hR.X_adapted s
    · fin_cases k
      · exact (hY1.Z_prog j).stronglyMeasurable_eval s
      · exact stronglyMeasurable_const
    · simp only [uLift_transferU]
      exact continuous_constU.comp_stronglyMeasurable
        (((hY1.Z_prog 0).stronglyMeasurable_eval s).const_mul (c / 2))
  have hlaw : ∀ s ∈ Set.Icc (0 : ℝ) T, headTupleP2 (lawP2 P (tupleAt ν (transferX X₁ R)
      (transferX Y₁ R) (transferZ Z₁) (transferU E c Z₁) s))
      = lawP2 P (tupleAt (0 : Measure E) X₁ Y₁ Z₁ U₁ s) := fun s hs =>
    headTupleP2_lawP2_tupleAt (hR.memLp_apply hs) (hm s)
  -- the coefficient processes
  have hb0 : driftProc P T (transferCoeffs ν c C₁) (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
      (transferU E c Z₁) 0 = driftProc P T C₁ X₁ Y₁ Z₁ U₁ 0 := by
    funext ω s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · simp only [driftProc, Set.indicator_of_mem hs, transferCoeffs, hlaw s hs,
        headTuple_tupleAt (U₁ := U₁), snocX_zero]
    · simp only [driftProc, Set.indicator_of_notMem hs]
  have hb1 : driftProc P T (transferCoeffs ν c C₁) (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
      (transferU E c Z₁) 1 = fun ω s => (Set.Icc 0 T).indicator (fun s => -R s ω) s := rfl
  have hσ0 : diffusionProc P T (transferCoeffs ν c C₁) (transferX X₁ R) (transferX Y₁ R)
      (transferZ Z₁) (transferU E c Z₁) 0 = diffusionProc P T C₁ X₁ Y₁ Z₁ U₁ 0 := by
    funext s ω j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · simp only [diffusionProc, Set.indicator_of_mem hs, transferCoeffs, hlaw s hs,
        headTuple_tupleAt (U₁ := U₁), snocZ_zero]
    · simp only [diffusionProc, Set.indicator_of_notMem hs]
  have hσ1 : diffusionProc P T (transferCoeffs ν c C₁) (transferX X₁ R) (transferX Y₁ R)
      (transferZ Z₁) (transferU E c Z₁) 1 = fun _ _ _ => 0 := by
    funext s ω j
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · simp only [diffusionProc, Set.indicator_of_mem hs]
      exact neg_zero
    · simp only [diffusionProc, Set.indicator_of_notMem hs]
  have hf0 : driverProc P T (transferCoeffs ν c C₁) (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
      (transferU E c Z₁) 0 = driverProc P T C₁ X₁ Y₁ Z₁ U₁ 0 := by
    funext ω s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · simp only [driverProc, Set.indicator_of_mem hs, transferCoeffs, hlaw s hs,
        headTuple_tupleAt (U₁ := U₁), snocX_zero]
    · simp only [driverProc, Set.indicator_of_notMem hs]
  have hf1 : driverProc P T (transferCoeffs ν c C₁) (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
      (transferU E c Z₁) 1 = fun ω s => -(Set.Icc 0 T).indicator (fun s => -R s ω) s := by
    funext ω s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · simp only [driverProc, Set.indicator_of_mem hs, neg_neg]
      rfl
    · simp only [driverProc, Set.indicator_of_notMem hs, neg_zero]
  have hj0 : jumpProc T (transferU E c Z₁) 0 = fun _ _ _ => 0 := by
    funext s ω e
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · simp only [jumpProc, Set.indicator_of_mem hs]
      rfl
    · simp only [jumpProc, Set.indicator_of_notMem hs]
  have hj1 : jumpProc T (transferU E c Z₁) 1 = transferU E c Z₁ 1 := by
    funext s ω e
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · simp only [jumpProc, Set.indicator_of_mem hs]
    · simp only [jumpProc, Set.indicator_of_notMem hs, hR.γ_vanish ω s e hs]
  -- the terminal value
  have hTm : T ∈ Set.Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hXT : MemLp (fun ω => (WithLp.toLp 2 fun i => transferX X₁ R i T ω :
      EuclideanSpace ℝ (Fin 2))) 2 P := by
    refine memLp_toLp_of_forall fun i => ?_
    fin_cases i
    · exact hX1.memLp_apply hTm
    · exact hR.memLp_apply hTm
  have hg0 : terminalVal P T (transferCoeffs ν c C₁) (transferX X₁ R) 0
      = terminalVal P T C₁ X₁ 0 := by
    have hh : ∀ ω, headX (WithLp.toLp 2 fun i => transferX X₁ R i T ω)
        = (WithLp.toLp 2 fun i => X₁ i T ω : EuclideanSpace ℝ (Fin 1)) := fun ω => by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    funext ω
    simp only [terminalVal, transferCoeffs, snocX_zero, lawP2_headX hXT, hh]
  have hg1 : terminalVal P T (transferCoeffs ν c C₁) (transferX X₁ R) 1 = R T := rfl
  refine Solves.of_linear (ae_of_all _ fun s => ae_of_all _ fun ω => ?_) (fun i => ?_)
    (fun k => ?_)
  · have e : (transferCoeffs ν c C₁).h s (tupleAt ν (transferX X₁ R) (transferX Y₁ R) (transferZ Z₁)
        (transferU E c Z₁) s ω) (lawP2 P (tupleAt ν (transferX X₁ R) (transferX Y₁ R)
        (transferZ Z₁) (transferU E c Z₁) s)) = constU ν (c / 2 * Z₁ 0 s ω 0) := by
      change constU ν (c * Z₁ 0 s ω 0) - uLift ν (fun e k => transferU E c Z₁ k s ω e) = _
      rw [uLift_transferU, constU_sub]
      congr 1
      ring
    rw [e]
    exact (Lp.coeFn_const 2 ν
      (WithLp.toLp 2 ![0, c / 2 * Z₁ 0 s ω 0] : EuclideanSpace ℝ (Fin 2))).symm
  · fin_cases i
    · change LinearFSDEJ D ℱ hℱW hℱN T (ξ₁ 0) (driftProc _ _ _ _ _ _ _ 0) (X₁ 0)
        (diffusionProc _ _ _ _ _ _ _ 0) (jumpProc T (transferU E c Z₁) 0)
      rw [hb0, hσ0, hj0]
      exact hX1
    · change LinearFSDEJ D ℱ hℱW hℱN T (fun _ => 0) (driftProc _ _ _ _ _ _ _ 1) R
        (diffusionProc _ _ _ _ _ _ _ 1) (jumpProc T (transferU E c Z₁) 1)
      rw [hb1, hσ1, hj1]
      exact hR
  · fin_cases k
    · change LinearBSDEJ D ℱ hℱW hℱN T (terminalVal _ _ _ _ 0) (driverProc _ _ _ _ _ _ _ 0) (Y₁ 0)
        (Z₁ 0) (fun _ _ _ => 0)
      rw [hg0, hf0]
      exact hY1
    · change LinearBSDEJ D ℱ hℱW hℱN T (terminalVal _ _ _ _ 1) (driverProc _ _ _ _ _ _ _ 1) R
        (fun _ _ _ => 0) (transferU E c Z₁ 1)
      rw [hg1, hf1]
      exact hRb

/-- **The enlarged system has the solution** `((X¹, R), (Y¹, R), (Z¹, 0), (0, (c/2) Z¹))`, up to
versions of `(Z, U)` and up to the values of `X¹, Y¹` off `[0, T]`, when `(X¹, Y¹, Z¹)` solves the
system of coefficients `C₁` driven by the Brownian part of the driver. -/
theorem exists_solutionSEnl_transfer (D : LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hT : 0 < T) (hJ : JointBorel T C₁)
    (h : SolutionSEnl (brownianPart D) h𝒢₀ (indep_brownianPart D hind₀) T C₁ ξ₁ X₁ Y₁ Z₁ U₁ γ₁) :
    ∃ (R : ℝ → Ω → ℝ) (X' Y' : Fin 1 → ℝ → Ω → ℝ) (Z' : Fin 2 → ℝ → Ω → Fin 1 → ℝ)
      (U' : Fin 2 → ℝ → Ω → E → ℝ),
      LinearFSDEJ D (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
        (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) T (fun _ => 0)
        (fun ω s => (Set.Icc 0 T).indicator (fun s => -R s ω) s) R (fun _ _ _ => 0)
        (transferU E c Z₁ 1)
      ∧ (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, X' i t = X₁ i t)
      ∧ (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, Y' k t = Y₁ k t)
      ∧ (∀ k j, ∀ᵐ p ∂(Brownian.Ito.energyMeasure P T),
          transferZ Z₁ k p.2 p.1 j = Z' k p.2 p.1 j)
      ∧ (∀ k, ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν T),
          transferU E c Z₁ k q.2.1 q.1 q.2.2 = U' k q.2.1 q.1 q.2.2)
      ∧ SolutionSEnl D h𝒢₀ hind₀ T (transferCoeffs ν c C₁)
          (fun i ω => (![ξ₁ 0 ω, 0] : Fin 2 → ℝ) i) (transferX X' R) (transferX Y' R) Z' U'
          (transferU E c Z₁) := by
  obtain ⟨X', Y', hXe, hYe, hs⟩ := h.toPaperWeakSolution.exists_solves hT
  have hle := enlJoint_brownianPart_le D h𝒢₀
  have hY1 := hs.linearBSDEJ 0
  have hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[enlJoint 𝒢₀ D h𝒢₀ 0] s :=
    fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0
  have hc : Measurable fun _ : ℝ => c / 2 := measurable_const
  obtain ⟨R, hR⟩ := exists_decay_linearFSDEJ (D := D)
    (hℱW := isBrownianFiltration_enlJoint D h𝒢₀ hind₀)
    (hℱN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀) (hF0_enlJoint D h𝒢₀) hnull hT.le
    (V := transferU E c Z₁ 1)
    (((hY1.Z_meas 0).comp (by fun_prop : Measurable fun p : Ω × ℝ × E =>
      ((p.1, p.2.1) : Ω × ℝ))).const_mul (c / 2))
    (markedProgressivelyMeasurable_of_unmarked
      (progressivelyMeasurable_weight_mul hc ((hY1.Z_prog 0).mono hle)))
    (fun ω s e hs' => by
      change c / 2 * Z₁ 0 s ω 0 = 0
      rw [hY1.Z_vanish ω s hs', Pi.zero_apply, mul_zero])
    (by
      change Poisson.Compensated.markedEnergy P ν T (fun ω s _ => c / 2 * Z₁ 0 s ω 0) ≠ ⊤
      rw [markedEnergy_of_unmarked T fun ω s => c / 2 * Z₁ 0 s ω 0]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hY1.Z_sq 0))
        (energy_weight_mul_le (fun _ => le_rfl) (fun ω s => Z₁ 0 s ω 0) T))
  have hsol := solves_transfer hle hT.le hs hR
  obtain ⟨Z', U', hZ, hU, hp⟩ := hsol.exists_paperSolution
    ((jointBorel_transfer hJ).coeffRegular _ P) (crossWitnessEnl D h𝒢₀ hind₀) (hF0_enlJoint D h𝒢₀)
    hnull hT
  exact ⟨R, X', Y', Z', U', hR, hXe, hYe, hZ, hU, solutionS_of_paperSolution hp⟩

end Solution

end APosteriori
