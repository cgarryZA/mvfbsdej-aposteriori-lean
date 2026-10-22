/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.InventoryReference

/-!
# The exact discrete reference of the inventory benchmark solves the scheme

§6.2.4 of the a-posteriori paper. On a grid of step `τ`, with `R > 0`, `Q, Q̄, Q_T, Q̄_T ≥ 0`,
`1 + κτ > 0` and `1 + (κ + ā)τ > 0`, the printed reference

`m₀ = 𝔼ξ₀`, `m_{i+1} = mᵢ (1 − τ (κ + ā + Πᵢ / R))`,
`X₀ = ξ₀`, `X_{i+1} = Xᵢ + τ (−κ Xᵢ − ā mᵢ − R⁻¹ Yᵢ) + Iᵢ (σ₀, h₀)`,
`Yᵢ = Pᵢ (Xᵢ − mᵢ) + Πᵢ mᵢ`, `Zᵢ = P_{i+1} (σ₀, h₀)`, `M = 0`,

coordinate by coordinate, is an exact discrete solution of the inventory benchmark: it is adapted
and square integrable, `𝔼Xᵢ = mᵢ` and `𝔼Yᵢ = Πᵢ mᵢ`, and it satisfies the forward and backward
steps and the terminal condition with the coefficients read at its own laws. With
`HVecTuple.Y_ae_eq_inventory`, every exact solution with the same initial datum agrees with it,
so on these grids the scheme has exactly one solution, the printed reference.

## Main definitions

* `InventoryRef.mean`, `InventoryRef.X`, `InventoryRef.Y` — the printed reference.
* `InventoryRef.tuple` — the reference as a vector tuple.

## Main statements

* `InventoryRef.isScheme_tuple`, `InventoryRef.follows_tuple` — it is an exact discrete solution.
* `HVecTuple.ae_eq_of_inventory` — two exact solutions with almost surely equal initial data are
  almost surely equal.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace InventoryRef
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} {N d n : ℕ}
  (D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)))
  (κ abar R Q Qbar QT QbarT : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
  (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) (ξ₀ : Fin n → Ω → ℝ)

/-- The forward integrand `(σ₀_{a·}, h₀_a)` of the coordinate `a`. -/
noncomputable def w (a : Fin n) : WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin n) (Fin d) (toLp 2 (σ₀, h₀)) a

/-- The forward mean `m₀ = 𝔼ξ₀`, `m_{i+1} = mᵢ (1 − τ (κ + ā + Πᵢ / R))`. -/
noncomputable def mean (a : Fin n) (k : Fin (N + 1)) : ℝ :=
  Fin.induction (motive := fun _ => ℝ) (∫ ω, ξ₀ a ω ∂μ)
    (fun i mi =>
      mi * (1 - D.τ * (κ + abar + invRic (κ + abar) R Qbar QbarT D.τ N i.castSucc / R))) k

/-- The increment `Iᵢ (σ₀_{a·}, h₀_a)` of the coordinate `a` at the step `i`. -/
noncomputable def noise (a : Fin n) (i : Fin N) : Ω → ℝ :=
  (D.step i).incrFun
    (toLpMeas (D.ℱ i.castSucc) (memLp_const (w σ₀ h₀ a)) stronglyMeasurable_const)

/-- The forward state `X₀ = ξ₀`,
`X_{i+1} = Xᵢ + τ (−κ Xᵢ − ā mᵢ − R⁻¹ (Pᵢ (Xᵢ − mᵢ) + Πᵢ mᵢ)) + Iᵢ (σ₀, h₀)`. -/
noncomputable def X (a : Fin n) (k : Fin (N + 1)) : Ω → ℝ :=
  Fin.induction (motive := fun _ => Ω → ℝ) (ξ₀ a)
    (fun i Xi ω => Xi ω + D.τ * (-(κ * Xi ω) - abar * mean D κ abar R Qbar QbarT ξ₀ a i.castSucc
      - R⁻¹ * (invRic κ R Q QT D.τ N i.castSucc
          * (Xi ω - mean D κ abar R Qbar QbarT ξ₀ a i.castSucc)
        + invRic (κ + abar) R Qbar QbarT D.τ N i.castSucc
          * mean D κ abar R Qbar QbarT ξ₀ a i.castSucc))
      + noise D σ₀ h₀ a i ω) k

/-- The backward state `Yₖ = Pₖ (Xₖ − mₖ) + Πₖ mₖ`. -/
noncomputable def Y (a : Fin n) (k : Fin (N + 1)) (ω : Ω) : ℝ :=
  invRic κ R Q QT D.τ N k * (X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k ω
      - mean D κ abar R Qbar QbarT ξ₀ a k)
    + invRic (κ + abar) R Qbar QbarT D.τ N k * mean D κ abar R Qbar QbarT ξ₀ a k

variable {D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀}

omit [IsProbabilityMeasure μ] in
theorem mean_zero (a : Fin n) : mean D κ abar R Qbar QbarT ξ₀ a 0 = ∫ ω, ξ₀ a ω ∂μ :=
  Fin.induction_zero _ _

omit [IsProbabilityMeasure μ] in
theorem mean_succ (a : Fin n) (i : Fin N) :
    mean D κ abar R Qbar QbarT ξ₀ a i.succ = mean D κ abar R Qbar QbarT ξ₀ a i.castSucc
      * (1 - D.τ * (κ + abar + invRic (κ + abar) R Qbar QbarT D.τ N i.castSucc / R)) :=
  Fin.induction_succ _ _ i

theorem X_zero (a : Fin n) : X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a 0 = ξ₀ a :=
  Fin.induction_zero _ _

theorem X_succ (a : Fin n) (i : Fin N) (ω : Ω) :
    X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.succ ω
      = X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc ω
        + D.τ * (-(κ * X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc ω)
          - abar * mean D κ abar R Qbar QbarT ξ₀ a i.castSucc
          - R⁻¹ * Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc ω)
        + noise D σ₀ h₀ a i ω := by
  unfold X
  rw [Fin.induction_succ]
  rfl

/-- The reference is square integrable. -/
theorem memLp_X (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (a : Fin n) (k : Fin (N + 1)) :
    MemLp (X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k) 2 μ := by
  induction k using Fin.induction with
  | zero => rw [X_zero]; exact hξ a
  | succ i ih =>
    have hY : MemLp (Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc) 2 μ :=
      ((ih.sub (memLp_const _)).const_mul _).add (memLp_const _)
    rw [show X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.succ = _ from funext (X_succ a i)]
    exact (ih.add ((((ih.const_mul κ).neg.sub (memLp_const _)).sub (hY.const_mul _)).const_mul
      _)).add ((D.step i).memLp_incrFun _)

/-- The reference is adapted. -/
theorem stronglyMeasurable_X (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) (a : Fin n)
    (k : Fin (N + 1)) : StronglyMeasurable[D.ℱ k] (X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k) := by
  induction k using Fin.induction with
  | zero => rw [X_zero]; exact hξm a
  | succ i ih =>
    have ih' := ih.mono (D.mono (Fin.castSucc_lt_succ (i := i)).le)
    have hY : StronglyMeasurable[D.ℱ i.succ] (Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc) :=
      ((ih'.sub stronglyMeasurable_const).const_mul _).add stronglyMeasurable_const
    rw [show X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.succ = _ from funext (X_succ a i)]
    exact (ih'.add ((((ih'.const_mul κ).neg.sub stronglyMeasurable_const).sub
      (hY.const_mul _)).const_mul _)).add ((D.step i).stronglyMeasurable_incrFun _)

/-- **The mean of the reference** is the printed forward mean: `𝔼Xₖ = mₖ`. -/
theorem integral_X (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (a : Fin n) (k : Fin (N + 1)) :
    ∫ ω, X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k ω ∂μ = mean D κ abar R Qbar QbarT ξ₀ a k := by
  induction k using Fin.induction with
  | zero => rw [X_zero, mean_zero]
  | succ i ih =>
    have hX : Integrable (X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc) μ :=
      (memLp_X hξ a i.castSucc).integrable one_le_two
    have hn : Integrable (noise D σ₀ h₀ a i) μ := ((D.step i).memLp_incrFun _).integrable one_le_two
    set m := mean D κ abar R Qbar QbarT ξ₀ a i.castSucc
    set p := invRic κ R Q QT D.τ N i.castSucc
    set π := invRic (κ + abar) R Qbar QbarT D.τ N i.castSucc
    have e : X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.succ = fun ω =>
        (1 - D.τ * κ - D.τ * R⁻¹ * p) * X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc ω
          + 1 * noise D σ₀ h₀ a i ω + D.τ * (-(abar * m) - R⁻¹ * (π - p) * m) := by
      funext ω
      rw [X_succ]
      simp only [Y]
      ring
    rw [e, HVecTuple.integral_affine_two hX hn, ih,
      show ∫ ω, noise D σ₀ h₀ a i ω ∂μ = 0 from integral_incrFun_eq_zero i _, mean_succ]
    ring

theorem memLp_Y (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (a : Fin n) (k : Fin (N + 1)) :
    MemLp (Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k) 2 μ :=
  (((memLp_X hξ a k).sub (memLp_const _)).const_mul _).add (memLp_const _)

theorem stronglyMeasurable_Y (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) (a : Fin n)
    (k : Fin (N + 1)) : StronglyMeasurable[D.ℱ k] (Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k) :=
  (((stronglyMeasurable_X hξm a k).sub stronglyMeasurable_const).const_mul _).add
    stronglyMeasurable_const

/-- The mean of the backward state of the reference: `𝔼Yₖ = Πₖ mₖ`. -/
theorem integral_Y (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (a : Fin n) (k : Fin (N + 1)) :
    ∫ ω, Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k ω ∂μ
      = invRic (κ + abar) R Qbar QbarT D.τ N k * mean D κ abar R Qbar QbarT ξ₀ a k := by
  have hX : Integrable (X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k) μ :=
    (memLp_X hξ a k).integrable one_le_two
  have e : Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k = fun ω =>
      invRic κ R Q QT D.τ N k * X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k ω
        + 0 * X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a k ω
        + (invRic (κ + abar) R Qbar QbarT D.τ N k - invRic κ R Q QT D.τ N k)
          * mean D κ abar R Qbar QbarT ξ₀ a k := by
    funext ω
    simp only [Y]
    ring
  rw [e, HVecTuple.integral_affine_two hX hX, integral_X hξ]
  ring

variable (D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀) in
/-- The forward half of the coordinate `a` of the reference. -/
noncomputable def fwd (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))
    (a : Fin n) : HForwardData D where
  X := X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a
  b i ω := -(κ * X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc ω)
    - abar * mean D κ abar R Qbar QbarT ξ₀ a i.castSucc
    - R⁻¹ * Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ a i.castSucc ω
  s _ _ := w σ₀ h₀ a
  memLp_X := memLp_X hξ a
  adapted_X := stronglyMeasurable_X hξm a
  memLp_b _ := ((((memLp_X hξ a _).const_mul κ).neg.sub (memLp_const _)).sub
    ((memLp_Y hξ a _).const_mul _))
  adapted_b _ := ((((stronglyMeasurable_X hξm a _).const_mul κ).neg.sub
    stronglyMeasurable_const).sub ((stronglyMeasurable_Y hξm a _).const_mul _))
  memLp_s _ := memLp_const _
  adapted_s _ := stronglyMeasurable_const

variable (D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀) in
/-- The backward half of the coordinate `c` of the reference: `Zᵢ = P_{i+1} (σ₀_{c·}, h₀_c)`,
`M = 0`, the driver and the terminal value of the benchmark at the means `mᵢ`, `Πᵢ mᵢ`. -/
noncomputable def bwd (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))
    (c : Fin n) : HBackwardData D where
  Y := Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ c
  Z i _ := invRic κ R Q QT D.τ N i.succ • w σ₀ h₀ c
  M _ _ := 0
  f i ω := -(κ * Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ c i.castSucc ω)
    - abar * (invRic (κ + abar) R Qbar QbarT D.τ N i.castSucc
      * mean D κ abar R Qbar QbarT ξ₀ c i.castSucc)
    + Q * (X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ c i.castSucc ω
      - mean D κ abar R Qbar QbarT ξ₀ c i.castSucc)
    + Qbar * mean D κ abar R Qbar QbarT ξ₀ c i.castSucc
  g ω := QT * (X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ c (Fin.last N) ω
      - mean D κ abar R Qbar QbarT ξ₀ c (Fin.last N))
    + QbarT * mean D κ abar R Qbar QbarT ξ₀ c (Fin.last N)
  memLp_Y := memLp_Y hξ c
  adapted_Y := stronglyMeasurable_Y hξm c
  memLp_Z _ := memLp_const _
  adapted_Z _ := stronglyMeasurable_const
  memLp_M _ := memLp_const 0
  adapted_M _ := stronglyMeasurable_const
  memLp_f i := (((((memLp_Y hξ c _).const_mul κ).neg.sub (memLp_const _)).add
    (((memLp_X hξ c _).sub (memLp_const _)).const_mul _)).add (memLp_const _))
  adapted_f i := (((((stronglyMeasurable_Y hξm c _).const_mul κ).neg.sub
    stronglyMeasurable_const).add (((stronglyMeasurable_X hξm c _).sub
      stronglyMeasurable_const).const_mul _)).add stronglyMeasurable_const)
  memLp_g := (((memLp_X hξ c _).sub (memLp_const _)).const_mul _).add (memLp_const _)
  adapted_g := (((stronglyMeasurable_X hξm c _).sub stronglyMeasurable_const).const_mul _).add
    stronglyMeasurable_const
  M_zero := ae_of_all _ fun _ => rfl
  M_mart i := by
    rw [show (fun _ : Ω => (0 : ℝ) - 0) = 0 from funext fun _ => sub_self 0, condExp_zero]
  M_orth i U := by simp

variable (D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀) in
/-- **The printed reference of the inventory benchmark** as a vector tuple. -/
noncomputable def tuple (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
    (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) : HVecTuple D n n where
  fwd := fwd D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm
  bwd := bwd D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm

/-- The reference starts at `ξ₀`. -/
theorem tuple_fwd_X_zero (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))
    (a : Fin n) : ((tuple D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm).fwd a).X 0 = ξ₀ a :=
  X_zero (D := D) (κ := κ) (abar := abar) (R := R) (Q := Q) (Qbar := Qbar) (QT := QT)
    (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) a

/-- **The reference solves the scheme**: the forward step, the backward step with no martingale
increment, and the terminal condition, for `R > 0`, nonnegative costs, `1 + κτ > 0` and
`1 + (κ + ā)τ > 0`. -/
theorem isScheme_tuple (hR : 0 < R) (hQ : 0 ≤ Q) (hQbar : 0 ≤ Qbar) (hQT : 0 ≤ QT)
    (hQbarT : 0 ≤ QbarT) (hκ : 0 < 1 + κ * D.τ) (hκa : 0 < 1 + (κ + abar) * D.τ)
    (hξ : ∀ a, MemLp (ξ₀ a) 2 μ)
    (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) :
    (tuple D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm).IsScheme where
  fwd a i := Eventually.of_forall fun ω => X_succ a i ω
  bwd c := by
    have hτ0 : 0 ≤ D.τ := D.τ_nonneg
    refine ⟨fun i => ?_, Eventually.of_forall fun ω => ?_⟩
    · set P' := invRic κ R Q QT D.τ N i.succ
      have hZv : ((tuple D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm).bwd c).Zv i
          = P' • toLpMeas (D.ℱ i.castSucc) (memLp_const (w σ₀ h₀ c)) stronglyMeasurable_const := by
        refine Subtype.ext ?_
        simp only [HBackwardData.Zv, coe_toLpMeas, Submodule.coe_smul]
        rw [← MemLp.toLp_const_smul]
        rfl
      have hdP := invRic_mul_denom hR hQ hQT hκ hτ0 i
      have hdPb := invRic_mul_denom hR hQbar hQbarT hκa hτ0 i
      filter_upwards [(D.step i).incrFun_smul
        (toLpMeas (D.ℱ i.castSucc) (memLp_const (w σ₀ h₀ c)) stronglyMeasurable_const) P']
        with ω h
      rw [hZv, h, Pi.smul_apply, smul_eq_mul]
      change Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ c i.succ ω
        = Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ c i.castSucc ω - D.τ * _
          + P' * noise D σ₀ h₀ c i ω + (0 - 0)
      simp only [tuple, bwd, Y, X_succ, mean_succ]
      linear_combination
        (-(X D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ c i.castSucc ω
          - mean D κ abar R Qbar QbarT ξ₀ c i.castSucc)) * hdP
        - mean D κ abar R Qbar QbarT ξ₀ c i.castSucc * hdPb
    · change Y D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ c (Fin.last N) ω = _
      simp only [Y, invRic_last]
      rfl

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The reference follows the inventory benchmark**, along its own laws. -/
theorem follows_tuple (hξ : ∀ a, MemLp (ξ₀ a) 2 μ) (hξm : ∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a))
    (T : ℝ) :
    (tuple D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm).Follows
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T where
  b i a := by
    funext ω
    rw [HVecTuple.evalB_inventory]
    have hm : ∫ ω, ((tuple D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm).fwd a).X i.castSucc ω ∂μ
        = mean D κ abar R Qbar QbarT ξ₀ a i.castSucc :=
        integral_X (D := D) (κ := κ) (abar := abar) (R := R) (Q := Q) (Qbar := Qbar) (QT := QT)
          (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) hξ a i.castSucc
    rw [hm]
    rfl
  s i a := rfl
  f i c := by
    funext ω
    rw [HVecTuple.evalF_inventory]
    have hm : ∫ ω, ((tuple D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm).fwd c).X i.castSucc ω ∂μ
        = mean D κ abar R Qbar QbarT ξ₀ c i.castSucc :=
        integral_X (D := D) (κ := κ) (abar := abar) (R := R) (Q := Q) (Qbar := Qbar) (QT := QT)
          (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) hξ c i.castSucc
    have hy : ∫ ω, ((tuple D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm).bwd c).Y i.castSucc ω ∂μ
        = invRic (κ + abar) R Qbar QbarT D.τ N i.castSucc
          * mean D κ abar R Qbar QbarT ξ₀ c i.castSucc :=
        integral_Y (D := D) (κ := κ) (abar := abar) (R := R) (Q := Q) (Qbar := Qbar) (QT := QT)
          (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) hξ c i.castSucc
    rw [hm, hy]
    rfl
  g c := by
    funext ω
    rw [HVecTuple.evalG_inventory]
    have hm : ∫ ω, ((tuple D κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm).fwd c).X (Fin.last N) ω ∂μ
        = mean D κ abar R Qbar QbarT ξ₀ c (Fin.last N) :=
        integral_X (D := D) (κ := κ) (abar := abar) (R := R) (Q := Q) (Qbar := Qbar) (QT := QT)
          (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀) hξ c (Fin.last N)
    rw [hm]
    rfl

end InventoryRef

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {κ abar R Q Qbar QT QbarT : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {T : ℝ}

/-- **Exact solutions of the inventory benchmark are unique**: for `R > 0`, nonnegative costs,
`1 + κτ > 0` and `1 + (κ + ā)τ > 0`, two exact discrete solutions with almost surely equal
initial data are almost surely equal: states, integrands and martingales, at every node. -/
theorem ae_eq_of_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQbar : 0 ≤ Qbar) (hQT : 0 ≤ QT)
    (hQbarT : 0 ≤ QbarT) (hκ : 0 < 1 + κ * D.τ) (hκa : 0 < 1 + (κ + abar) * D.τ)
    {Θ Θ' : HVecTuple D n n} (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (hs' : Θ'.IsScheme)
    (hf' : Θ'.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T)
    (h0 : ∀ a, (Θ'.fwd a).X 0 =ᵐ[μ] (Θ.fwd a).X 0) :
    (∀ a k, (Θ'.fwd a).X k =ᵐ[μ] (Θ.fwd a).X k)
      ∧ (∀ c k, (Θ'.bwd c).Y k =ᵐ[μ] (Θ.bwd c).Y k)
      ∧ (∀ c i, (Θ'.bwd c).Z i =ᵐ[μ] (Θ.bwd c).Z i)
      ∧ ∀ c k, (Θ'.bwd c).M k =ᵐ[μ] (Θ.bwd c).M k := by
  have hY : ∀ k, (∀ a, (Θ'.fwd a).X k =ᵐ[μ] (Θ.fwd a).X k) →
      ∀ c, (Θ'.bwd c).Y k =ᵐ[μ] (Θ.bwd c).Y k := by
    intro k hXk c
    have hm := integral_congr_ae (hXk c)
    filter_upwards [(Y_ae_eq_inventory hR hQ hQbar hQT hQbarT hκ hκa hs' hf' k c).2,
      (Y_ae_eq_inventory hR hQ hQbar hQT hQbarT hκ hκa hs hf k c).2, hXk c]
      with ω h1 h2 h3
    rw [h1, h2, h3, hm]
  have hX : ∀ k a, (Θ'.fwd a).X k =ᵐ[μ] (Θ.fwd a).X k := by
    intro k
    induction k using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      intro a
      have hYi := hY i.castSucc ih a
      have hm := integral_congr_ae (ih a)
      have hsv : (Θ'.fwd a).sv i = (Θ.fwd a).sv i := by
        have hs_eq : (Θ'.fwd a).s i = (Θ.fwd a).s i := by
          rw [hf'.s i a, hf.s i a]
          rfl
        unfold HForwardData.sv
        exact Subtype.ext ((MemLp.toLp_eq_toLp_iff ((Θ'.fwd a).memLp_s i)
          ((Θ.fwd a).memLp_s i)).mpr (EventuallyEq.of_eq hs_eq))
      filter_upwards [hs'.fwd a i, hs.fwd a i, ih a, hYi] with ω h1 h2 h3 h4
      rw [h1, h2, hsv, hf'.b i a, hf.b i a, evalB_inventory, evalB_inventory, h3, h4, hm]
  refine ⟨fun a k => hX k a, fun c k => hY k (hX k) c, fun c i => ?_, fun c k => ?_⟩
  · filter_upwards [Z_ae_eq_inventory hR hQ hQT hκ hs' hf' i c,
      Z_ae_eq_inventory hR hQ hQT hκ hs hf i c] with ω h1 h2
    rw [h1, h2]
  · filter_upwards [M_ae_eq_zero_inventory hR hQ hQT hκ hs' hf' c k,
      M_ae_eq_zero_inventory hR hQ hQT hκ hs hf c k] with ω h1 h2
    rw [h1, h2]

end HVecTuple

end APosteriori.CoupledFBSDEJ
