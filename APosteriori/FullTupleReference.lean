/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkDiscreteFeedback
import APosteriori.BenchmarkCentred
import APosteriori.BenchmarkFullTuple

/-!
# The exact discrete reference of the full-tuple-law variant

§6.1.2 of the a-posteriori paper. Let `Θ` be an exact discrete solution of the full-tuple-law
variant, `b = 𝔪(μ) − β₁ y`, `σ = σ₀ − β₁ z`, `h = h₀ − β₁ u`, `f = β₂ x`, `g = x`, with
`β₁, β₂ ≥ 0`, over grid drivers with integrands in `ℝ ⊕₂ L²(ν)`, and let `Aᵢ` be the scalar
Riccati recursion `A_N = 1`, `Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})`. The statistic
`𝔪ᵢ = 𝔪(Law Θᵢ)` read along the node states is deterministic, so the drift is a deterministic
term minus `β₁ Yᵢ`, and backward induction from `Y_N = X_N` gives

`Yₖ = Aₖ Xₖ + Cₖ`,   `C_N = 0`,   `(1 + τ β₁ A_{i+1}) Cᵢ = C_{i+1} + τ A_{i+1} 𝔪ᵢ`,

with `M ≡ 0`. The one-step decomposition then identifies the integrands,
`Zᵢ = κ_{i+1} σ₀`, `Uᵢ = κ_{i+1} h₀` with `κ = A / (1 + β₁ A)`, deterministic. Taking means in
the forward relation, `x̄_{i+1} = x̄ᵢ + τ (𝔪ᵢ − β₁ (Aᵢ x̄ᵢ + Cᵢ))` for `x̄ᵢ = 𝔼Xᵢ`, and
`𝔪ᵢ = λ_X x̄ᵢ + λ_Y (Aᵢ x̄ᵢ + Cᵢ) + λ_Z κ_{i+1} σ₀ + λ_U κ_{i+1} ∫ h₀ dν`.

## Main definitions

* `HVecTuple.fullStat` — the statistic `𝔪ᵢ = 𝔪(Law Θᵢ)` along the node states.
* `HVecTuple.fullOffset` — the offset recursion `C_N = 0`,
  `Cᵢ = (C_{i+1} + τ A_{i+1} 𝔪ᵢ) / (1 + τ β₁ A_{i+1})`.

## Main statements

* `HVecTuple.Y_ae_eq_fullTuple` — `Yₖ = Aₖ Xₖ + Cₖ`.
* `HVecTuple.M_ae_eq_zero_fullTuple` — `M ≡ 0`.
* `HVecTuple.Z_ae_eq_fullTuple` — `(Zᵢ, Uᵢ) = κ_{i+1} (σ₀, h₀)`.
* `HVecTuple.integral_X_succ_fullTuple` — the mean recursion.
* `HVecTuple.fullStat_eq` — the statistic in terms of the means and the feedbacks.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The scalar Riccati recursion -/

section Riccati

variable {N : ℕ} {τ β₁ β₂ : ℝ} {A : Fin (N + 1) → ℝ}

/-- The scalar Riccati recursion `A_N = 1`, `Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})` stays
nonnegative for `τ, β₁, β₂ ≥ 0`. -/
theorem fullRic_nonneg (hτ : 0 ≤ τ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + τ * β₂) / (1 + τ * β₁ * A i.succ))
    (k : Fin (N + 1)) : 0 ≤ A k := by
  induction k using Fin.reverseInduction with
  | last => rw [hlast]; exact zero_le_one
  | cast i ih =>
    rw [hrec i]
    exact div_nonneg (by positivity) (by positivity)

end Riccati

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {N : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin 1) × Lp ℝ 2 ν))}
  {β₁ β₂ lX lY lZ lU : ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {T : ℝ}

variable (Θ : HVecTuple D 1 1) (lX lY lZ lU)

/-- The full-tuple statistic `𝔪ᵢ = 𝔪(Law Θᵢ)` along the node state at the node `i`. -/
noncomputable def fullStat (i : Fin N) : ℝ :=
  correctedFullTupleStat ν lX lY lZ lU (tupleMean (lawP2 μ (Θ.nodeState i))) 0

/-- The offset recursion `C_N = 0`, `Cᵢ = (C_{i+1} + τ A_{i+1} 𝔪ᵢ) / (1 + τ β₁ A_{i+1})`. -/
noncomputable def fullOffset (β₁ : ℝ) (A : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.reverseInduction 0 fun i c =>
    (c + D.τ * A i.succ * Θ.fullStat lX lY lZ lU i) / (1 + D.τ * β₁ * A i.succ)

variable {lX lY lZ lU}

theorem fullOffset_last (A : Fin (N + 1) → ℝ) :
    Θ.fullOffset lX lY lZ lU β₁ A (Fin.last N) = 0 :=
  Fin.reverseInduction_last

theorem fullOffset_castSucc (A : Fin (N + 1) → ℝ) (i : Fin N) :
    Θ.fullOffset lX lY lZ lU β₁ A i.castSucc
      = (Θ.fullOffset lX lY lZ lU β₁ A i.succ + D.τ * A i.succ * Θ.fullStat lX lY lZ lU i)
        / (1 + D.τ * β₁ * A i.succ) :=
  Fin.reverseInduction_castSucc i

/-! ### The coefficients along the node states -/

/-- The drift along the node state: `bᵢ = 𝔪ᵢ − β₁ Yᵢ`. -/
theorem evalB_fullTuple (i : Fin N) (ω : Ω) :
    Θ.evalB (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T i 0 ω
      = Θ.fullStat lX lY lZ lU i - β₁ * (Θ.bwd 0).Y i.castSucc ω := by
  simp only [evalB, correctedFullTupleCoeffs, fullStat, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, nodeState, yAt_apply]

/-- The driver along the node state: `fᵢ = β₂ Xᵢ`. -/
theorem evalF_fullTuple (i : Fin N) (ω : Ω) :
    Θ.evalF (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T i 0 ω
      = β₂ * (Θ.fwd 0).X i.castSucc ω := by
  simp only [evalF, correctedFullTupleCoeffs, PiLp.smul_apply, smul_eq_mul, nodeState,
    xAt_apply]

omit [MeasurableSpace.CountablyGenerated E] in
/-- The terminal value along the terminal state: `g = X_N`. -/
theorem evalG_fullTuple (ω : Ω) :
    Θ.evalG (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) 0 ω
      = (Θ.fwd 0).X (Fin.last N) ω := by
  simp only [evalG, correctedFullTupleCoeffs, xAt_apply]

/-- The forward integrand along the node state: `sᵢ = s₀ − β₁ Zᵢ`, with `s₀ = (σ₀, h₀)` the floors
read as an integrand of the coordinate. -/
theorem evalS_fullTuple (i : Fin N) (ω : Ω) :
    Θ.evalS (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T i 0 ω
      = integrandCoordEquiv ν (Fin 1) (Fin 1) (toLp 2 (σ₀, h₀)) 0 - β₁ • (Θ.bwd 0).Z i ω := by
  have e : (toLp 2 (σ₀ - β₁ • (Θ.nodeState i ω).2.2.1, h₀ - β₁ • (Θ.nodeState i ω).2.2.2)
      : WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 1) × Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      = toLp 2 (σ₀, h₀) - β₁ • Θ.zuAt i ω := by
    rfl
  simp only [evalS, correctedFullTupleCoeffs]
  rw [e, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, integrandCoordEquiv_zuAt]

/-! ### The affine decoupling -/

variable {Θ} {A : Fin (N + 1) → ℝ}

/-- **The affine decoupling of an exact solution of the full-tuple-law variant**: for
`β₁, β₂ ≥ 0` and the scalar Riccati recursion `A`, every exact solution has `Yₖ = Aₖ Xₖ + Cₖ`
almost everywhere at every node, with the offset recursion `C`. -/
theorem Y_ae_eq_fullTuple (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ * β₂) / (1 + D.τ * β₁ * A i.succ))
    (k : Fin (N + 1)) :
    (Θ.bwd 0).Y k =ᵐ[μ] fun ω => A k * (Θ.fwd 0).X k ω + Θ.fullOffset lX lY lZ lU β₁ A k := by
  induction k using Fin.reverseInduction with
  | last =>
    filter_upwards [(hs.bwd 0).terminal] with ω hω
    rw [hω, hf.g 0, evalG_fullTuple, hlast, fullOffset_last]
    ring
  | cast i ih =>
    have hA := fullRic_nonneg D.τ_pos.le hβ₁ hβ₂ hlast hrec i.succ
    have hden : 0 < 1 + D.τ * β₁ * A i.succ := by
      have := mul_nonneg (mul_nonneg D.τ_pos.le hβ₁) hA
      linarith
    have h := (hs.dM_ae_eq_zero_of_affine i (Matrix.of fun _ _ => A i.succ)
      (fun _ => Θ.fullOffset lX lY lZ lU β₁ A i.succ) 0 (by
        filter_upwards [ih] with ω hω
        rw [hω, Fin.sum_univ_one, Matrix.of_apply])).2
    filter_upwards [h] with ω hω
    rw [Fin.sum_univ_one, Matrix.of_apply, hf.f i 0, evalF_fullTuple, hf.b i 0,
      evalB_fullTuple] at hω
    rw [fullOffset_castSucc, hrec i, div_mul_eq_mul_div, ← add_div,
      eq_div_iff hden.ne']
    linear_combination hω

/-- **The orthogonal martingale of an exact solution of the full-tuple-law variant vanishes**:
`M ≡ 0` almost everywhere, for `β₁, β₂ ≥ 0`. -/
theorem M_ae_eq_zero_fullTuple (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ * β₂) / (1 + D.τ * β₁ * A i.succ))
    (k : Fin (N + 1)) : (Θ.bwd 0).M k =ᵐ[μ] 0 := by
  have hΔ : ∀ i : Fin N,
      (fun ω => (Θ.bwd 0).M i.succ ω - (Θ.bwd 0).M i.castSucc ω) =ᵐ[μ] 0 := fun i =>
    (hs.dM_ae_eq_zero_of_affine i (Matrix.of fun _ _ => A i.succ)
      (fun _ => Θ.fullOffset lX lY lZ lU β₁ A i.succ) 0 (by
        filter_upwards [Y_ae_eq_fullTuple hβ₁ hβ₂ hs hf hlast hrec i.succ] with ω hω
        rw [hω, Fin.sum_univ_one, Matrix.of_apply])).1
  filter_upwards [(Θ.bwd 0).M_zero, ae_all_iff.mpr hΔ] with ω h0 hω
  have e := cum_telescope (fun k => (Θ.bwd 0).M k ω) k
  have hz : cum (fun j : Fin N => (Θ.bwd 0).M j.succ ω - (Θ.bwd 0).M j.castSucc ω) k = 0 := by
    unfold cum
    exact Finset.sum_eq_zero fun j _ => hω _
  rw [hz] at e
  simp only [Pi.zero_apply] at h0 ⊢
  linarith

/-! ### The feedback -/

/-- **The integrand of an exact solution of the full-tuple-law variant is deterministic**:
`(Zᵢ, Uᵢ) = κ_{i+1} (σ₀, h₀)` almost surely with `κ = A / (1 + β₁ A)`, for `β₁, β₂ ≥ 0`. -/
theorem Z_ae_eq_fullTuple (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ * β₂) / (1 + D.τ * β₁ * A i.succ))
    (i : Fin N) :
    (Θ.bwd 0).Z i =ᵐ[μ] fun _ => (A i.succ / (1 + β₁ * A i.succ))
      • integrandCoordEquiv ν (Fin 1) (Fin 1) (toLp 2 (σ₀, h₀)) 0 := by
  have hA := fullRic_nonneg D.τ_pos.le hβ₁ hβ₂ hlast hrec i.succ
  have hden : 0 < 1 + β₁ * A i.succ := by
    have := mul_nonneg hβ₁ hA
    linarith
  set a := A i.succ with ha
  set C' := Θ.fullOffset lX lY lZ lU β₁ A i.succ
  have hY := Y_ae_eq_fullTuple hβ₁ hβ₂ hs hf hlast hrec i.succ
  have hsum : MemLp (fun ω => ∑ b : Fin 1, (fun _ => a) b • (Θ.fwd b).s i ω) 2 μ :=
    memLp_finsetSum _ fun b _ => ((Θ.fwd b).memLp_s i).const_smul a
  have hsumm : StronglyMeasurable[D.ℱ i.castSucc]
      (fun ω => ∑ b : Fin 1, (fun _ => a) b • (Θ.fwd b).s i ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun b _ => ((Θ.fwd b).adapted_s i).const_smul a
  have hZ := (Θ.bwd 0).Zv_eq_of_Y_succ i ((hs.bwd 0).backward i)
    (A := fun ω => ∑ b : Fin 1, a * ((Θ.fwd b).X i.castSucc ω + D.τ * (Θ.fwd b).b i ω) + C')
    ((memLp_finsetSum _ fun b _ => (((Θ.fwd b).memLp_X i.castSucc).add
      (((Θ.fwd b).memLp_b i).const_mul D.τ)).const_mul a).add (memLp_const C'))
    ((Finset.stronglyMeasurable_fun_sum _ fun b _ => (((Θ.fwd b).adapted_X i.castSucc).add
      (((Θ.fwd b).adapted_b i).const_mul D.τ)).const_mul a).add stronglyMeasurable_const)
    (∑ b : Fin 1, (fun _ => a) b • (Θ.fwd b).sv i) (by
      filter_upwards [hY, ae_all_iff.mpr fun b => hs.fwd b i,
        (D.step i).incrFun_sum_smul (fun _ => a) fun b => (Θ.fwd b).sv i]
        with ω h1 h2 h3
      rw [h1, h3]
      simp only [h2, Fin.sum_univ_one]
      ring)
  simp only [HForwardData.sv, HBackwardData.Zv] at hZ
  rw [← toLpMeas_sum_smul _ (fun _ => a) (fun b => (Θ.fwd b).s i)
    (fun b => (Θ.fwd b).memLp_s i) (fun b => (Θ.fwd b).adapted_s i) hsum hsumm] at hZ
  have h2 := congrArg Subtype.val hZ
  simp only [coe_toLpMeas] at h2
  filter_upwards [(MemLp.toLp_eq_toLp_iff _ _).mp h2] with ω hω
  rw [Fin.sum_univ_one, hf.s i 0, evalS_fullTuple] at hω
  set s₀ := integrandCoordEquiv ν (Fin 1) (Fin 1) (toLp 2 (σ₀, h₀)) 0
  set w := (Θ.bwd 0).Z i ω
  have h1 : (1 + β₁ * a) • w = a • s₀ := by
    calc (1 + β₁ * a) • w = w + (β₁ * a) • w := by rw [add_smul, one_smul]
      _ = a • (s₀ - β₁ • w) + (β₁ * a) • w := by nth_rewrite 1 [hω]; rfl
      _ = a • s₀ := by rw [smul_sub, smul_smul, mul_comm a β₁, sub_add_cancel]
  calc w = (1 + β₁ * a)⁻¹ • ((1 + β₁ * a) • w) := by
        rw [smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
    _ = (a / (1 + β₁ * a)) • s₀ := by rw [h1, smul_smul, div_eq_inv_mul]

/-! ### The means -/

/-- **The mean recursion**: `x̄_{i+1} = x̄ᵢ + τ (𝔪ᵢ − β₁ (Aᵢ x̄ᵢ + Cᵢ))`, `x̄ᵢ = 𝔼Xᵢ`. -/
theorem integral_X_succ_fullTuple (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ * β₂) / (1 + D.τ * β₁ * A i.succ))
    (i : Fin N) :
    ∫ ω, (Θ.fwd 0).X i.succ ω ∂μ = ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ
      + D.τ * (Θ.fullStat lX lY lZ lU i - β₁ * (A i.castSucc * ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ
        + Θ.fullOffset lX lY lZ lU β₁ A i.castSucc)) := by
  have hX : Integrable ((Θ.fwd 0).X i.castSucc) μ :=
    ((Θ.fwd 0).memLp_X _).integrable one_le_two
  rw [HForwardData.integral_X_succ (hs.fwd 0) i, hf.b i 0]
  congr 2
  calc ∫ ω, Θ.evalB (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T i 0 ω ∂μ
      = ∫ ω, (Θ.fullStat lX lY lZ lU i - β₁ * (A i.castSucc * (Θ.fwd 0).X i.castSucc ω
          + Θ.fullOffset lX lY lZ lU β₁ A i.castSucc)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Y_ae_eq_fullTuple hβ₁ hβ₂ hs hf hlast hrec i.castSucc] with ω hω
        rw [evalB_fullTuple, hω]
    _ = _ := by
        have h1 : Integrable (fun ω => A i.castSucc * (Θ.fwd 0).X i.castSucc ω
            + Θ.fullOffset lX lY lZ lU β₁ A i.castSucc) μ :=
          (hX.const_mul _).add (integrable_const _)
        rw [integral_sub (integrable_const _) (h1.const_mul β₁), integral_const,
          integral_const_mul, integral_add (hX.const_mul _) (integrable_const _),
          integral_const_mul, integral_const]
        simp only [probReal_univ, one_smul]

/-- **The statistic along the node states**: `𝔪ᵢ = λ_X 𝔼Xᵢ + λ_Y 𝔼Yᵢ + λ_Z κ_{i+1} σ₀
+ λ_U κ_{i+1} ∫ h₀ dν` with `κ = A / (1 + β₁ A)`. -/
theorem fullStat_eq (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme)
    (hf : Θ.Follows (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T)
    (hlast : A (Fin.last N) = 1)
    (hrec : ∀ i : Fin N, A i.castSucc = (A i.succ + D.τ * β₂) / (1 + D.τ * β₁ * A i.succ))
    (i : Fin N) :
    Θ.fullStat lX lY lZ lU i = lX * ∫ ω, (Θ.fwd 0).X i.castSucc ω ∂μ
      + lY * ∫ ω, (Θ.bwd 0).Y i.castSucc ω ∂μ
      + lZ * (A i.succ / (1 + β₁ * A i.succ) * σ₀ (0, 0))
      + lU * (A i.succ / (1 + β₁ * A i.succ) * ∫ e, h₀ e 0 ∂ν) := by
  set κ := A i.succ / (1 + β₁ * A i.succ) with hκ
  have hZ := Z_ae_eq_fullTuple hβ₁ hβ₂ hs hf hlast hrec i
  have hpt : ∀ᵐ ω ∂μ, correctedFullTupleStat ν lX lY lZ lU (Θ.nodeState i ω) 0
      = lX * (Θ.fwd 0).X i.castSucc ω + lY * (Θ.bwd 0).Y i.castSucc ω + lZ * (κ * σ₀ (0, 0))
        + lU * (κ * ∫ e, h₀ e 0 ∂ν) := by
    filter_upwards [hZ] with ω hω
    have h1 : (Θ.zuAt i ω).fst (0, 0) = κ * σ₀ (0, 0) := by
      rw [← fst_Z_apply, hω]
      rfl
    have h2 : (∫ e, (Θ.zuAt i ω).snd e ∂ν) 0 = κ * ∫ e, h₀ e 0 ∂ν := by
      have hc := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        |>.integral_comp_comm ((Lp.memLp (Θ.zuAt i ω).snd).integrable one_le_two)
      simp only [PiLp.proj_apply] at hc
      have hsnd : ((A i.succ / (1 + β₁ * A i.succ))
          • integrandCoordEquiv ν (Fin 1) (Fin 1) (toLp 2 (σ₀, h₀)) 0).snd
          = κ • lpCoord ν 0 h₀ := rfl
      rw [← hc, integral_congr_ae (coeFn_lpCoord (0 : Fin 1) (Θ.zuAt i ω).snd).symm,
        ← snd_Z_eq, hω, hsnd, integral_congr_ae (Lp.coeFn_smul κ (lpCoord ν 0 h₀))]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_congr_ae (coeFn_lpCoord (0 : Fin 1) h₀)]
    rw [correctedFullTupleStat_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nodeState, xAt_apply, yAt_apply,
      matOneEquiv_apply, h1, h2]
  have hint : Integrable (fun ω => correctedFullTupleStat ν lX lY lZ lU (Θ.nodeState i ω)) μ :=
    (correctedFullTupleStat ν lX lY lZ lU).integrable_comp
      ((Θ.memLp_nodeState i).integrable one_le_two)
  have hX : Integrable ((Θ.fwd 0).X i.castSucc) μ :=
    ((Θ.fwd 0).memLp_X _).integrable one_le_two
  have hY : Integrable ((Θ.bwd 0).Y i.castSucc) μ :=
    ((Θ.bwd 0).memLp_Y _).integrable one_le_two
  have hp := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    |>.integral_comp_comm hint
  simp only [PiLp.proj_apply] at hp
  have i2 : Integrable (fun ω => lX * (Θ.fwd 0).X i.castSucc ω
      + lY * (Θ.bwd 0).Y i.castSucc ω) μ := (hX.const_mul _).add (hY.const_mul _)
  have i3 : Integrable (fun ω => lX * (Θ.fwd 0).X i.castSucc ω
      + lY * (Θ.bwd 0).Y i.castSucc ω + lZ * (κ * σ₀ (0, 0))) μ := i2.add (integrable_const _)
  rw [fullStat, tupleMean_lawP2 (Θ.memLp_nodeState i),
    ← (correctedFullTupleStat ν lX lY lZ lU).integral_comp_comm
      ((Θ.memLp_nodeState i).integrable one_le_two), ← hp, integral_congr_ae hpt,
    integral_add i3 (integrable_const _), integral_add i2 (integrable_const _),
    integral_add (hX.const_mul _) (hY.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, integral_const]
  simp only [probReal_univ, one_smul]

end HVecTuple

end APosteriori.CoupledFBSDEJ
