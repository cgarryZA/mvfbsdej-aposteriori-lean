/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.WellPosedness.Stability.LinearRestart
import MVFBSDEJ.WellPosedness.System.Solves

/-!
# Restarting and delaying a solution of the coupled system

Let `(X, Y, Z, U)` solve the system (1.1) with coefficients `C` on `[0, T]`, for a Lévy driver `D`
over a filtration `ℱ`.

* For `0 ≤ s ≤ T`, `(X_{s + ·}, Y_{s + ·}, Z_{s + ·}, U_{s + ·})` solves on `[0, T - s]` the system
  with the coefficients `C(s + ·)` and the initial datum `X_s`, for the driver restarted at `s`
  over the filtration restarted at `s`.
* A solution on `[0, T]` for the driver restarted at `s`, held at `(X_0, Y_0, 0, 0)` on `[0, s)` and
  delayed by `s`, solves on `[0, s + T]` the system for `D` with the coefficients vanishing before
  `s` and equal to `C(· - s)` from `s` on.

## Main definitions

* `Coeffs.shift`, `Coeffs.hold` — the restarted and the delayed coefficients.
* `shiftState`, `shiftMart`, `shiftMark` — the coordinate processes read from `s` on.
* `holdState`, `holdMart`, `holdMark` — the coordinate processes delayed by `s`.

## Main statements

* `Solves.mono_filtration` — a solution over a filtration solves over larger ones.
* `Solves.restart`, `Solves.hold`.
-/

open MeasureTheory Filter MVFBSDEJ.Law
open scoped ENNReal

namespace MVFBSDEJ.WellPosedness.System

open MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
open LevyStochCalc LevyStochCalc.Probability

universe u v w

section Coefficients

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The coefficients read from the time `s` on: `ψ(s + t, ·, ·)` at the time `t`, with the same
terminal function. -/
def Coeffs.shift (C : Coeffs ν n m d) (s : ℝ) : Coeffs ν n m d where
  b t := C.b (s + t)
  σ t := C.σ (s + t)
  h t := C.h (s + t)
  f t := C.f (s + t)
  g := C.g

open Classical in
/-- The coefficients delayed by `s`: zero before `s` and `ψ(t - s, ·, ·)` at the times `t ≥ s`, with
the same terminal function. -/
noncomputable def Coeffs.hold (C : Coeffs ν n m d) (s : ℝ) : Coeffs ν n m d where
  b t θ μ := if s ≤ t then C.b (t - s) θ μ else 0
  σ t θ μ := if s ≤ t then C.σ (t - s) θ μ else 0
  h t θ μ := if s ≤ t then C.h (t - s) θ μ else 0
  f t θ μ := if s ≤ t then C.f (t - s) θ μ else 0
  g := C.g

end Coefficients

section Processes

variable {Ω E : Type*} {n d : ℕ}

/-- The state processes read from the time `s` on, constant before the time `0`. -/
def shiftState (s : ℝ) (X : Fin n → ℝ → Ω → ℝ) (i : Fin n) (r : ℝ) (ω : Ω) : ℝ :=
  X i (s + max r 0) ω

/-- Vector integrands read from the time `s` on, zero before the time `0`. -/
noncomputable def shiftMart (s : ℝ) (Z : Fin n → ℝ → Ω → Fin d → ℝ) (k : Fin n) (r : ℝ) (ω : Ω)
    (j : Fin d) : ℝ :=
  (Set.Ici (0 : ℝ)).indicator (fun r => Z k (s + r) ω j) r

/-- Marked integrands read from the time `s` on, zero before the time `0`. -/
noncomputable def shiftMark (s : ℝ) (U : Fin n → ℝ → Ω → E → ℝ) (k : Fin n) (r : ℝ) (ω : Ω)
    (e : E) : ℝ :=
  (Set.Ici (0 : ℝ)).indicator (fun r => U k (s + r) ω e) r

/-- The state processes delayed by `s`, equal to their value at `0` up to the time `s`. -/
def holdState (s : ℝ) (X : Fin n → ℝ → Ω → ℝ) (i : Fin n) (r : ℝ) (ω : Ω) : ℝ :=
  X i (max (r - s) 0) ω

/-- Vector integrands delayed by `s`. -/
def holdMart (s : ℝ) (Z : Fin n → ℝ → Ω → Fin d → ℝ) (k : Fin n) (r : ℝ) (ω : Ω) : Fin d → ℝ :=
  Z k (r - s) ω

/-- Marked integrands delayed by `s`. -/
def holdMark (s : ℝ) (U : Fin n → ℝ → Ω → E → ℝ) (k : Fin n) (r : ℝ) (ω : Ω) (e : E) : ℝ :=
  U k (r - s) ω e

variable {s r : ℝ}

theorem shiftState_of_nonneg (X : Fin n → ℝ → Ω → ℝ) (hr : 0 ≤ r) (i : Fin n) :
    shiftState s X i r = X i (s + r) := by
  funext ω
  rw [shiftState, max_eq_left hr]

theorem shiftMart_of_nonneg (Z : Fin n → ℝ → Ω → Fin d → ℝ) (hr : 0 ≤ r) (k : Fin n) :
    shiftMart s Z k r = Z k (s + r) := by
  funext ω j
  exact Set.indicator_of_mem (Set.mem_Ici.2 hr) _

theorem shiftMark_of_nonneg (U : Fin n → ℝ → Ω → E → ℝ) (hr : 0 ≤ r) (k : Fin n) :
    shiftMark s U k r = U k (s + r) := by
  funext ω e
  exact Set.indicator_of_mem (Set.mem_Ici.2 hr) _

theorem holdState_of_le (X : Fin n → ℝ → Ω → ℝ) (hr : s ≤ r) (i : Fin n) :
    holdState s X i r = X i (r - s) := by
  funext ω
  rw [holdState, max_eq_left (sub_nonneg.2 hr)]

theorem holdState_of_ge (X : Fin n → ℝ → Ω → ℝ) (hr : r ≤ s) (i : Fin n) :
    holdState s X i r = X i 0 := by
  funext ω
  rw [holdState, max_eq_right (sub_nonpos.2 hr)]

end Processes

/-! ### Almost every time under a translation -/

/-- A property of almost every time of `[0, T]` holds at `s + r` for almost every
`r ∈ [0, T - s]`. -/
theorem ae_restrict_Icc_add {T s : ℝ} (hs : 0 ≤ s) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), p t) :
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) (T - s))), p (s + r) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  filter_upwards [(measurePreserving_add_left volume s).quasiMeasurePreserving.ae h] with r hr hr'
  exact hr ⟨by linarith [hr'.1], by linarith [hr'.2]⟩

/-- A property of almost every time of `[0, T]` holds at `t - s` for almost every
`t ∈ [s, s + T]`. -/
theorem ae_restrict_Icc_sub {T s : ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), p t) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (s + T))), s ≤ t → p (t - s) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  filter_upwards [(measurePreserving_sub_right volume s).quasiMeasurePreserving.ae h]
    with t ht ht' hst
  exact ht ⟨sub_nonneg.2 hst, by linarith [ht'.2]⟩

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ 𝒢 : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T s : ℝ} {C : Coeffs ν n m d}
  {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-! ### The tuple and the coefficient processes -/

omit [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The tuple of the restarted processes at `r ≥ 0` is the tuple at `s + r`. -/
theorem tupleAt_shift {r : ℝ} (hr : 0 ≤ r) :
    tupleAt ν (shiftState s X) (shiftState s Y) (shiftMart s Z) (shiftMark s U) r
      = tupleAt ν X Y Z U (s + r) := by
  funext ω
  simp only [tupleAt, shiftState_of_nonneg _ hr, shiftMart_of_nonneg _ hr,
    shiftMark_of_nonneg _ hr]

omit [MeasurableSpace Ω] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The tuple of the delayed processes at `r ≥ s` is the tuple at `r - s`. -/
theorem tupleAt_hold {r : ℝ} (hr : s ≤ r) :
    tupleAt ν (holdState s X) (holdState s Y) (holdMart s Z) (holdMark s U) r
      = tupleAt ν X Y Z U (r - s) := by
  funext ω
  simp only [tupleAt, holdState_of_le _ hr]
  rfl

private theorem indicator_shift {F : Type*} [Zero F] (hs : 0 ≤ s) {a a' : ℝ → F}
    (h : ∀ r, 0 ≤ r → a' r = a (s + r)) (r : ℝ) :
    (Set.Ici (0 : ℝ)).indicator (fun r => (Set.Icc (0 : ℝ) T).indicator a (s + r)) r
      = (Set.Icc (0 : ℝ) (T - s)).indicator a' r := by
  by_cases h0 : r ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem h0]
    by_cases h1 : r ∈ Set.Icc (0 : ℝ) (T - s)
    · rw [Set.indicator_of_mem h1, h r h0, Set.indicator_of_mem
        (show s + r ∈ Set.Icc (0 : ℝ) T from ⟨add_nonneg hs h0, by linarith [h1.2]⟩)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h' =>
        h1 ⟨h0, by linarith [h'.2]⟩]
  · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem fun h' => h0 h'.1]

private theorem indicator_hold {F : Type*} [Zero F] (hs : 0 ≤ s) {a a' : ℝ → F}
    (h : ∀ r, s ≤ r → a' r = a (r - s)) (h' : ∀ r, r < s → a' r = 0) (r : ℝ) :
    (Set.Icc (0 : ℝ) T).indicator a (r - s) = (Set.Icc (0 : ℝ) (s + T)).indicator a' r := by
  rcases lt_or_ge r s with hr | hr
  · rw [Set.indicator_of_notMem fun h0 => absurd h0.1 (by linarith)]
    by_cases h1 : r ∈ Set.Icc (0 : ℝ) (s + T)
    · rw [Set.indicator_of_mem h1, h' r hr]
    · rw [Set.indicator_of_notMem h1]
  · by_cases h1 : r ∈ Set.Icc (0 : ℝ) (s + T)
    · rw [Set.indicator_of_mem h1, h r hr, Set.indicator_of_mem
        (show r - s ∈ Set.Icc (0 : ℝ) T from ⟨sub_nonneg.2 hr, by linarith [h1.2]⟩)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h0 =>
        h1 ⟨hs.trans hr, by linarith [h0.2]⟩]

/-- **A solution of (1.1) solves it over a larger filtration** for which the driver is still a Lévy
driver. -/
theorem Solves.mono_filtration (h : Solves D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 ≤ T)
    (hle : ∀ t, ℱ t ≤ 𝒢 t) (h𝒢W : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) 𝒢)
    (h𝒢N : Poisson.IsPoissonFiltration D.N 𝒢) : Solves D 𝒢 h𝒢W h𝒢N T C ξ₀ X Y Z U γ :=
  Solves.of_linear h.jump_rep (fun i => (h.linearFSDEJ i).mono_filtration hle h𝒢W h𝒢N)
    fun k => (h.linearBSDEJ k).mono_filtration hT hle h𝒢W h𝒢N

/-- **Restarting a solution of (1.1) at `s`.** If `(X, Y, Z, U)` solves (1.1) with coefficients `C`
on `[0, T]` and `0 ≤ s ≤ T`, then the processes read from `s` on solve on `[0, T - s]` the system
with the coefficients `C(s + ·)` and the initial datum `X_s`, for the driver restarted at `s` over
the filtration restarted at `s`. -/
theorem Solves.restart (h : Solves D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (h𝒢 : shiftFiltration ℱ s = 𝒢)
    (h𝒢W : ∀ j : Fin d, Brownian.IsBrownianFiltration ((D.shift s hs).W.W j) 𝒢)
    (h𝒢N : Poisson.IsPoissonFiltration (D.shift s hs).N 𝒢) :
    Solves (D.shift s hs) 𝒢 h𝒢W h𝒢N (T - s) (C.shift s) (fun i => X i s) (shiftState s X)
      (shiftState s Y) (shiftMart s Z) (shiftMark s U) (shiftMark s γ) := by
  refine Solves.of_linear ?_ (fun i => ?_) fun k => ?_
  · filter_upwards [ae_restrict_Icc_add hs h.jump_rep, ae_restrict_mem measurableSet_Icc]
      with r hr hr0
    simp only [tupleAt_shift hr0.1, shiftMark_of_nonneg _ hr0.1]
    exact hr
  · have hb : (fun ω r => (Set.Ici (0 : ℝ)).indicator
        (fun r => driftProc P T C X Y Z U i ω (s + r)) r)
        = driftProc P (T - s) (C.shift s) (shiftState s X) (shiftState s Y) (shiftMart s Z)
          (shiftMark s U) i := by
      funext ω r
      exact indicator_shift hs (fun r hr => by simp only [tupleAt_shift hr]; rfl) r
    have hσ : (fun r ω j => (Set.Ici (0 : ℝ)).indicator
        (fun r => diffusionProc P T C X Y Z U i (s + r) ω j) r)
        = diffusionProc P (T - s) (C.shift s) (shiftState s X) (shiftState s Y) (shiftMart s Z)
          (shiftMark s U) i := by
      funext r ω j
      exact indicator_shift hs (fun r hr => by simp only [tupleAt_shift hr]; rfl) r
    have hγ : (fun r ω e => (Set.Ici (0 : ℝ)).indicator (fun r => jumpProc T γ i (s + r) ω e) r)
        = jumpProc (T - s) (shiftMark s γ) i := by
      funext r ω e
      exact indicator_shift hs (fun r hr => by rw [shiftMark_of_nonneg _ hr]) r
    have := (h.linearFSDEJ i).restart hs hsT h𝒢 h𝒢W h𝒢N
    rw [hb, hσ, hγ] at this
    exact this
  · have hf : (fun ω r => (Set.Ici (0 : ℝ)).indicator
        (fun r => driverProc P T C X Y Z U k ω (s + r)) r)
        = driverProc P (T - s) (C.shift s) (shiftState s X) (shiftState s Y) (shiftMart s Z)
          (shiftMark s U) k := by
      funext ω r
      exact indicator_shift hs (fun r hr => by simp only [tupleAt_shift hr]; rfl) r
    have hg : terminalVal P T C X k = terminalVal P (T - s) (C.shift s) (shiftState s X) k := by
      funext ω
      simp only [terminalVal, shiftState_of_nonneg _ (sub_nonneg.2 hsT), add_sub_cancel]
      rfl
    have := (h.linearBSDEJ k).restart hs hsT h𝒢 h𝒢W h𝒢N
    rw [hf, hg] at this
    exact this

/-- **Delaying a solution of (1.1) by `s`.** Let `(X, Y, Z, U)` solve (1.1) with coefficients `C` on
`[0, T]` for the driver restarted at `s ≥ 0`, over a filtration contained in the filtration `ℱ` of
`D` restarted at `s`, with `X_0` and `Y_0` measurable at every time of `ℱ`. Then the processes equal
to `(X_0, Y_0, 0, 0)` before `s` and to `(X, Y, Z, U)(· - s)` from `s` on solve on `[0, s + T]`
the system for `D` over `ℱ` with the coefficients vanishing before `s` and equal to `C(· - s)` from
`s` on. -/
theorem Solves.hold {𝒦 : Filtration ℝ ‹MeasurableSpace Ω›} {hs : 0 ≤ s}
    {h𝒦W : ∀ j : Fin d, Brownian.IsBrownianFiltration ((D.shift s hs).W.W j) 𝒦}
    {h𝒦N : Poisson.IsPoissonFiltration (D.shift s hs).N 𝒦}
    (h : Solves (D.shift s hs) 𝒦 h𝒦W h𝒦N T C ξ₀ X Y Z U γ)
    (hle : ∀ t, 𝒦 t ≤ shiftFiltration ℱ s t) (hX0 : ∀ i t, Measurable[ℱ t] (X i 0))
    (hY0 : ∀ k t, Measurable[ℱ t] (Y k 0)) (hT : 0 ≤ T)
    (hℱW : ∀ j : Fin d, Brownian.IsBrownianFiltration (D.W.W j) ℱ)
    (hℱN : Poisson.IsPoissonFiltration D.N ℱ) :
    Solves D ℱ hℱW hℱN (s + T) (C.hold s) ξ₀ (holdState s X) (holdState s Y) (holdMart s Z)
      (holdMark s U) (fun i r ω e => (Set.Ici s).indicator (fun r => γ i (r - s) ω e) r) := by
  have hif : ∀ {r : ℝ}, r < s → ¬ s ≤ r := fun hr => not_le.2 hr
  refine Solves.of_linear ?_ (fun i => ?_) fun k => ?_
  · filter_upwards [ae_restrict_Icc_sub (s := s) h.jump_rep] with r hr
    rcases lt_or_ge r s with hrs | hrs
    · refine Eventually.of_forall fun ω => ?_
      have h0 : (C.hold s).h r (tupleAt ν (holdState s X) (holdState s Y) (holdMart s Z)
          (holdMark s U) r ω) (lawP2 P (tupleAt ν (holdState s X) (holdState s Y) (holdMart s Z)
          (holdMark s U) r)) = 0 := if_neg (hif hrs)
      rw [h0]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 ν] with e he
      rw [he]
      simp only [Set.indicator_of_notMem (show r ∉ Set.Ici s from hif hrs)]
      rfl
    · simp only [tupleAt_hold hrs, Set.indicator_of_mem (show r ∈ Set.Ici s from hrs)]
      simp only [Coeffs.hold, if_pos hrs]
      exact hr hrs
  · have hb : (fun ω r => driftProc P T C X Y Z U i ω (r - s))
        = driftProc P (s + T) (C.hold s) (holdState s X) (holdState s Y) (holdMart s Z)
          (holdMark s U) i := by
      funext ω r
      exact indicator_hold hs (fun r hr => by
        simp only [tupleAt_hold hr, Coeffs.hold, if_pos hr])
        (fun r hr => by simp only [Coeffs.hold, if_neg (hif hr)]; rfl) r
    have hσ : (fun r => diffusionProc P T C X Y Z U i (r - s))
        = diffusionProc P (s + T) (C.hold s) (holdState s X) (holdState s Y) (holdMart s Z)
          (holdMark s U) i := by
      funext r ω j
      exact indicator_hold hs (fun r hr => by
        simp only [tupleAt_hold hr, Coeffs.hold, if_pos hr])
        (fun r hr => by simp only [Coeffs.hold, if_neg (hif hr)]; rfl) r
    have hγ : (fun r => jumpProc T γ i (r - s))
        = jumpProc (s + T) (fun i r ω e =>
          (Set.Ici s).indicator (fun r => γ i (r - s) ω e) r) i := by
      funext r ω e
      exact indicator_hold hs (fun r hr => Set.indicator_of_mem (show r ∈ Set.Ici s from hr) _)
        (fun r hr => Set.indicator_of_notMem (show r ∉ Set.Ici s from hif hr) _) r
    have := (h.linearFSDEJ i).hold hle (hX0 i) hT hℱW hℱN
    rw [hb, hσ, hγ] at this
    exact this
  · have hf : (fun ω r => driverProc P T C X Y Z U k ω (r - s))
        = driverProc P (s + T) (C.hold s) (holdState s X) (holdState s Y) (holdMart s Z)
          (holdMark s U) k := by
      funext ω r
      exact indicator_hold hs (fun r hr => by
        simp only [tupleAt_hold hr, Coeffs.hold, if_pos hr])
        (fun r hr => by simp only [Coeffs.hold, if_neg (hif hr)]; rfl) r
    have hg : terminalVal P T C X k = terminalVal P (s + T) (C.hold s) (holdState s X) k := by
      funext ω
      simp only [terminalVal, holdState_of_le X (le_add_of_nonneg_right hT), add_sub_cancel_left]
      rfl
    have := (h.linearBSDEJ k).hold hle (hY0 k) hT hℱW hℱN
    rw [hf, hg] at this
    exact this

end MVFBSDEJ.WellPosedness.System
