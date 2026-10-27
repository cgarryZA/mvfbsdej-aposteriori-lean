/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearMean

/-!
# A solution of the mean/offset system gives an exact discrete solution

§6.2.2 of the a-posteriori paper. On a grid of step `τ`, let `m, C` be real sequences on the nodes
with `m_{i+1} = mᵢ + τ (0.2 mᵢ − (mᵢ + Cᵢ))`, `Cᵢ (1 + τ) = 0.4 mᵢ τ + λ τ tanh(mᵢ / 0.5) + C_{i+1}`
and `C_N = 0.2 m_N`, the mean/offset system of the exact discrete reference with `Aᵢ = 1`. For an
initial datum `ξ ∈ L²(ℱ₀)` with `𝔼ξ = m₀`, the tuple

`X₀ = ξ`, `X_{i+1} = Xᵢ + τ (0.2 mᵢ − Yᵢ) + Iᵢ w`, `Yₖ = Xₖ + Cₖ`, `Zᵢ = w`, `M = 0`,

with `w = ½ (σ₀, h₀)` the integrand of the coordinate, is an exact discrete solution of the
benchmark with nonlinear mean dependence: `𝔼Xₖ = mₖ`, so the coefficients read at the laws of the
tuple are those read at `m`, and the forward and backward steps and the terminal condition hold.

## Main definitions

* `NonlinMeanRef.X`, `NonlinMeanRef.Y` — the tuple.
* `NonlinMeanRef.tuple` — the tuple as a vector tuple.

## Main statements

* `NonlinMeanRef.isScheme_tuple`, `NonlinMeanRef.follows_tuple` — it is an exact discrete
  solution.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace NonlinMeanRef
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {N : ℕ}
  (D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 ν)))
  (lam : ℝ) (m C : Fin (N + 1) → ℝ) (ξ : Ω → ℝ)

variable (ν) in
/-- The floors `s₀ = (σ₀, h₀) = (1/2, 1/2)` read as an integrand of the coordinate. -/
noncomputable def s₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin 1) (Fin 1)
    (toLp 2 (EuclideanSpace.single (0, 0) (1 / 2),
      Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 0

variable (ν) in
/-- The integrand `w = ½ s₀` of the reference. -/
noncomputable def w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 ν) := (1 / 2 : ℝ) • s₀ ν

theorem s₀_sub_w : s₀ ν - w ν = w ν := by
  simp only [w]
  module

/-- The increment `Iᵢ w` at the step `i`. -/
noncomputable def noise (i : Fin N) : Ω → ℝ :=
  (D.step i).incrFun (toLpMeas (D.ℱ i.castSucc) (memLp_const (w ν)) stronglyMeasurable_const)

/-- The forward state `X₀ = ξ`, `X_{i+1} = Xᵢ + τ (0.2 mᵢ − (Xᵢ + Cᵢ)) + Iᵢ w`. -/
noncomputable def X (k : Fin (N + 1)) : Ω → ℝ :=
  Fin.induction (motive := fun _ => Ω → ℝ) ξ
    (fun i Xi ω => Xi ω + D.τ * (1 / 5 * m i.castSucc - (Xi ω + C i.castSucc)) + noise D i ω) k

/-- The backward state `Yₖ = Xₖ + Cₖ`. -/
noncomputable def Y (k : Fin (N + 1)) (ω : Ω) : ℝ := X D m C ξ k ω + C k

variable {D lam m C ξ}

theorem X_zero : X D m C ξ 0 = ξ := Fin.induction_zero _ _

theorem X_succ (i : Fin N) (ω : Ω) :
    X D m C ξ i.succ ω = X D m C ξ i.castSucc ω
      + D.τ * (1 / 5 * m i.castSucc - Y D m C ξ i.castSucc ω) + noise D i ω := by
  unfold X
  rw [Fin.induction_succ]
  rfl

theorem memLp_X (hξ : MemLp ξ 2 μ) (k : Fin (N + 1)) : MemLp (X D m C ξ k) 2 μ := by
  induction k using Fin.induction with
  | zero => rw [X_zero]; exact hξ
  | succ i ih =>
    rw [show X D m C ξ i.succ = _ from funext (X_succ i)]
    exact (ih.add (((memLp_const _).sub (ih.add (memLp_const _))).const_mul _)).add
      ((D.step i).memLp_incrFun _)

theorem stronglyMeasurable_X (hξm : StronglyMeasurable[D.ℱ 0] ξ) (k : Fin (N + 1)) :
    StronglyMeasurable[D.ℱ k] (X D m C ξ k) := by
  induction k using Fin.induction with
  | zero => rw [X_zero]; exact hξm
  | succ i ih =>
    have ih' := ih.mono (D.mono (Fin.castSucc_lt_succ (i := i)).le)
    rw [show X D m C ξ i.succ = _ from funext (X_succ i)]
    exact (ih'.add ((stronglyMeasurable_const.sub (ih'.add stronglyMeasurable_const)).const_mul
      _)).add ((D.step i).stronglyMeasurable_incrFun _)

/-- **The mean of the reference** is `m`: `𝔼Xₖ = mₖ`. -/
theorem integral_X (hξ : MemLp ξ 2 μ) (hm0 : ∫ ω, ξ ω ∂μ = m 0)
    (hm : ∀ i : Fin N, m i.succ
      = m i.castSucc + D.τ * (1 / 5 * m i.castSucc - (m i.castSucc + C i.castSucc)))
    (k : Fin (N + 1)) : ∫ ω, X D m C ξ k ω ∂μ = m k := by
  induction k using Fin.induction with
  | zero => rw [X_zero, hm0]
  | succ i ih =>
    have hX : Integrable (X D m C ξ i.castSucc) μ := (memLp_X hξ i.castSucc).integrable one_le_two
    have hn : Integrable (noise D i) μ := ((D.step i).memLp_incrFun _).integrable one_le_two
    have e : X D m C ξ i.succ = fun ω => (1 - D.τ) * X D m C ξ i.castSucc ω + 1 * noise D i ω
        + D.τ * (1 / 5 * m i.castSucc - C i.castSucc) := by
      funext ω
      rw [X_succ]
      simp only [Y]
      ring
    rw [e, HVecTuple.integral_affine_two hX hn, ih,
      show ∫ ω, noise D i ω ∂μ = 0 from integral_incrFun_eq_zero i _, hm i]
    ring

theorem memLp_Y (hξ : MemLp ξ 2 μ) (k : Fin (N + 1)) : MemLp (Y D m C ξ k) 2 μ :=
  (memLp_X hξ k).add (memLp_const _)

theorem stronglyMeasurable_Y (hξm : StronglyMeasurable[D.ℱ 0] ξ) (k : Fin (N + 1)) :
    StronglyMeasurable[D.ℱ k] (Y D m C ξ k) :=
  (stronglyMeasurable_X hξm k).add stronglyMeasurable_const

variable (D m C ξ) in
/-- The forward half of the reference: the drift `0.2 mᵢ − Yᵢ` and the forward integrand `w`. -/
noncomputable def fwd (hξ : MemLp ξ 2 μ) (hξm : StronglyMeasurable[D.ℱ 0] ξ) :
    HForwardData D where
  X := X D m C ξ
  b i ω := 1 / 5 * m i.castSucc - Y D m C ξ i.castSucc ω
  s _ _ := w ν
  memLp_X := memLp_X hξ
  adapted_X := stronglyMeasurable_X hξm
  memLp_b _ := (memLp_const _).sub (memLp_Y hξ _)
  adapted_b _ := stronglyMeasurable_const.sub (stronglyMeasurable_Y hξm _)
  memLp_s _ := memLp_const _
  adapted_s _ := stronglyMeasurable_const

variable (D lam m C ξ) in
/-- The backward half of the reference: `Zᵢ = w`, `M = 0`, the driver
`Xᵢ + 0.2 mᵢ + λ tanh(mᵢ / 0.5)` and the terminal value `X_N + 0.2 m_N`. -/
noncomputable def bwd (hξ : MemLp ξ 2 μ) (hξm : StronglyMeasurable[D.ℱ 0] ξ) :
    HBackwardData D where
  Y := Y D m C ξ
  Z _ _ := w ν
  M _ _ := 0
  f i ω := X D m C ξ i.castSucc ω + 1 / 5 * m i.castSucc
    + lam * Real.tanh (m i.castSucc / (1 / 2))
  g ω := X D m C ξ (Fin.last N) ω + 1 / 5 * m (Fin.last N)
  memLp_Y := memLp_Y hξ
  adapted_Y := stronglyMeasurable_Y hξm
  memLp_Z _ := memLp_const _
  adapted_Z _ := stronglyMeasurable_const
  memLp_M _ := memLp_const 0
  adapted_M _ := stronglyMeasurable_const
  memLp_f _ := ((memLp_X hξ _).add (memLp_const _)).add (memLp_const _)
  adapted_f _ := ((stronglyMeasurable_X hξm _).add stronglyMeasurable_const).add
    stronglyMeasurable_const
  memLp_g := (memLp_X hξ _).add (memLp_const _)
  adapted_g := (stronglyMeasurable_X hξm _).add stronglyMeasurable_const
  M_zero := ae_of_all _ fun _ => rfl
  M_mart i := by
    rw [show (fun _ : Ω => (0 : ℝ) - 0) = 0 from funext fun _ => sub_self 0, condExp_zero]
  M_orth i U := by simp

variable (D lam m C ξ) in
/-- **The reference of the benchmark with nonlinear mean dependence** as a vector tuple. -/
noncomputable def tuple (hξ : MemLp ξ 2 μ) (hξm : StronglyMeasurable[D.ℱ 0] ξ) :
    HVecTuple D 1 1 where
  fwd _ := fwd D m C ξ hξ hξm
  bwd _ := bwd D lam m C ξ hξ hξm

/-- The reference starts at `ξ`. -/
theorem tuple_fwd_X_zero (hξ : MemLp ξ 2 μ) (hξm : StronglyMeasurable[D.ℱ 0] ξ) (a : Fin 1) :
    ((tuple D lam m C ξ hξ hξm).fwd a).X 0 = ξ :=
  X_zero (D := D) (m := m) (C := C)

/-- **The reference solves the scheme** when `m, C` solve the offset recursion
`Cᵢ (1 + τ) = 0.4 mᵢ τ + λ τ tanh(mᵢ / 0.5) + C_{i+1}` with `C_N = 0.2 m_N`. -/
theorem isScheme_tuple (hξ : MemLp ξ 2 μ) (hξm : StronglyMeasurable[D.ℱ 0] ξ)
    (hC : ∀ i : Fin N, C i.castSucc * (1 + D.τ)
      = 2 / 5 * m i.castSucc * D.τ + lam * D.τ * Real.tanh (m i.castSucc / (1 / 2)) + C i.succ)
    (hlast : C (Fin.last N) = 1 / 5 * m (Fin.last N)) :
    (tuple D lam m C ξ hξ hξm).IsScheme where
  fwd _ i := Eventually.of_forall fun ω => X_succ i ω
  bwd _ := by
    refine ⟨fun i => Eventually.of_forall fun ω => ?_, Eventually.of_forall fun ω => ?_⟩
    · change Y D m C ξ i.succ ω = Y D m C ξ i.castSucc ω
        - D.τ * (X D m C ξ i.castSucc ω + 1 / 5 * m i.castSucc
          + lam * Real.tanh (m i.castSucc / (1 / 2))) + noise D i ω + (0 - 0)
      simp only [Y, X_succ]
      linear_combination -(hC i)
    · change Y D m C ξ (Fin.last N) ω = X D m C ξ (Fin.last N) ω + 1 / 5 * m (Fin.last N)
      rw [Y, hlast]

variable [MeasurableSpace.CountablyGenerated E]

/-- **The reference follows the benchmark with nonlinear mean dependence**, along its own laws,
when `𝔼ξ = m₀` and `m` solves the mean recursion `m_{i+1} = mᵢ + τ (0.2 mᵢ − (mᵢ + Cᵢ))`. -/
theorem follows_tuple (hξ : MemLp ξ 2 μ) (hξm : StronglyMeasurable[D.ℱ 0] ξ)
    (hm0 : ∫ ω, ξ ω ∂μ = m 0)
    (hm : ∀ i : Fin N, m i.succ
      = m i.castSucc + D.τ * (1 / 5 * m i.castSucc - (m i.castSucc + C i.castSucc)))
    (T : ℝ) : (tuple D lam m C ξ hξ hξm).Follows (nonlinMeanCoeffs ν lam) T where
  b i a := by
    obtain rfl := Subsingleton.elim a 0
    funext ω
    rw [HVecTuple.evalB_nonlinMean]
    change _ = 1 / 5 * (∫ ω, X D m C ξ i.castSucc ω ∂μ) - Y D m C ξ i.castSucc ω
    rw [integral_X hξ hm0 hm]
    rfl
  s i a := by
    obtain rfl := Subsingleton.elim a 0
    funext ω
    rw [HVecTuple.evalS_nonlinMean]
    exact s₀_sub_w.symm
  f i c := by
    obtain rfl := Subsingleton.elim c 0
    funext ω
    rw [HVecTuple.evalF_nonlinMean]
    change _ = X D m C ξ i.castSucc ω + 1 / 5 * (∫ ω, X D m C ξ i.castSucc ω ∂μ)
      + lam * Real.tanh ((∫ ω, X D m C ξ i.castSucc ω ∂μ) / (1 / 2))
    rw [integral_X hξ hm0 hm]
    rfl
  g c := by
    obtain rfl := Subsingleton.elim c 0
    funext ω
    rw [HVecTuple.evalG_nonlinMean]
    change _ = X D m C ξ (Fin.last N) ω + 1 / 5 * (∫ ω, X D m C ξ (Fin.last N) ω ∂μ)
    rw [integral_X hξ hm0 hm]
    rfl

end NonlinMeanRef

end APosteriori.CoupledFBSDEJ
