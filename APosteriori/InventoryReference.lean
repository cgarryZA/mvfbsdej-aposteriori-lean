/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkInventory
import APosteriori.InventoryRiccatiDiscrete
import APosteriori.BenchmarkCentred
import APosteriori.BenchmarkDiscreteFeedback

/-!
# The exact discrete reference of the inventory benchmark

§8.2.4 of the a-posteriori paper. Let `Θ` be an exact discrete solution of the inventory benchmark
`inventoryCoeffs` on a grid of step `τ`, `mᵢ = 𝔼Xᵢ` its forward mean, and let `Pᵢ`, `Πᵢ` be the
backward recursions `invRic κ R Q Q_T τ N`, `invRic (κ + ā) R Q̄ Q̄_T τ N`. For `R > 0`,
nonnegative costs and a step with `1 + κτ > 0` and `1 + (κ + ā)τ > 0` (the denominators are then
positive), on every coordinate

`Yᵢ = Pᵢ (Xᵢ − mᵢ) + Πᵢ mᵢ`, `𝔼Yᵢ = Πᵢ mᵢ`, `m_{i+1} = mᵢ (1 − τ (κ + ā + Πᵢ / R))`,
`Zᵢ = P_{i+1} σ₀`, `Uᵢ = P_{i+1} h₀`, `M ≡ 0`.

The centred form `Yᵢ − 𝔼Yᵢ = Pᵢ (Xᵢ − mᵢ)`, the integrands and the martingale need only the
recursion of `P`, so only `R > 0`, `Q, Q_T ≥ 0` and `1 + κτ > 0`.

The proof is a backward induction. Given the affine form at `i + 1`, the forward step writes
`Y_{i+1}` as an `ℱᵢ`-measurable variable plus the increment of `P_{i+1}` times the constant
forward integrand `(σ₀, h₀)`; the uniqueness of the one-step decomposition gives the integrand
`P_{i+1} (σ₀, h₀)`, no martingale increment, and `Yᵢ − τ fᵢ` equal to the measurable part. The
mean of the backward step then gives `𝔼Yᵢ = Πᵢ mᵢ`, and subtracting the means gives
`Yᵢ − 𝔼Yᵢ = Pᵢ (Xᵢ − mᵢ)`.

## Main statements

* `HVecTuple.evalB_inventory`, `HVecTuple.evalF_inventory`, `HVecTuple.evalG_inventory` — the
  coefficients along an exact solution.
* `HVecTuple.Yc_ae_eq_inventory` — the centred affine form `Yᵢ = Pᵢ (Xᵢ − mᵢ) + 𝔼Yᵢ`.
* `HVecTuple.Y_ae_eq_inventory` — the affine form `Yᵢ = Pᵢ (Xᵢ − mᵢ) + Πᵢ mᵢ` and `𝔼Yᵢ = Πᵢ mᵢ`.
* `HVecTuple.integral_X_succ_inventory` — the forward mean recursion.
* `HVecTuple.Z_ae_eq_inventory`, `HVecTuple.M_ae_eq_zero_inventory` — the integrands and the
  martingale.
-/

open MeasureTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {κ abar R Q Qbar QT QbarT : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {T : ℝ} {Θ : HVecTuple D n n}

/-! ### The coefficients along a tuple -/

/-- The value mean of the law of the node state is the mean of the backward state. -/
theorem snd_fst_tupleMean_nodeState_apply (i : Fin N) (c : Fin n) :
    (tupleMean (lawP2 μ (Θ.nodeState i))).2.1 c = ∫ ω, (Θ.bwd c).Y i.castSucc ω ∂μ := by
  have h := (Θ.memLp_nodeState i).integrable one_le_two
  rw [tupleMean_lawP2 (Θ.memLp_nodeState i), snd_integral h, fst_integral h.snd]
  change (∫ ω, Θ.yAt i.castSucc ω ∂μ) c = _
  have h' := (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm
    ((Θ.memLp_yAt i.castSucc).integrable one_le_two)
  simpa using h'.symm

/-- The state mean of the law of the node state is the mean of the forward state. -/
theorem fst_tupleMean_nodeState_apply (i : Fin N) (a : Fin n) :
    (tupleMean (lawP2 μ (Θ.nodeState i))).1 a = ∫ ω, (Θ.fwd a).X i.castSucc ω ∂μ := by
  rw [fst_tupleMean_nodeState_eq_xMean]
  rfl

/-- The drift of the inventory benchmark along a tuple:
`b = −κ Xₐ − ā 𝔼Xₐ − R⁻¹ Yₐ`. -/
theorem evalB_inventory (i : Fin N) (a : Fin n) (ω : Ω) :
    Θ.evalB (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T i a ω
      = -(κ * (Θ.fwd a).X i.castSucc ω) - abar * ∫ ω, (Θ.fwd a).X i.castSucc ω ∂μ
        - R⁻¹ * (Θ.bwd a).Y i.castSucc ω := by
  simp only [evalB, inventoryCoeffs, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, fst_tupleMean_nodeState_apply]
  rfl

/-- The driver of the inventory benchmark along a tuple:
`f = −κ Y_c − ā 𝔼Y_c + Q (X_c − 𝔼X_c) + Q̄ 𝔼X_c`. -/
theorem evalF_inventory (i : Fin N) (c : Fin n) (ω : Ω) :
    Θ.evalF (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T i c ω
      = -(κ * (Θ.bwd c).Y i.castSucc ω) - abar * ∫ ω, (Θ.bwd c).Y i.castSucc ω ∂μ
        + Q * ((Θ.fwd c).X i.castSucc ω - ∫ ω, (Θ.fwd c).X i.castSucc ω ∂μ)
        + Qbar * ∫ ω, (Θ.fwd c).X i.castSucc ω ∂μ := by
  simp only [evalF, inventoryCoeffs, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul, fst_tupleMean_nodeState_apply,
    snd_fst_tupleMean_nodeState_apply]
  rfl

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The terminal value of the inventory benchmark along a tuple:
`g = Q_T (X_{c,N} − 𝔼X_{c,N}) + Q̄_T 𝔼X_{c,N}`. -/
theorem evalG_inventory (c : Fin n) (ω : Ω) :
    Θ.evalG (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) c ω
      = QT * ((Θ.fwd c).X (Fin.last N) ω - ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ)
        + QbarT * ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ := by
  simp only [evalG, inventoryCoeffs, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, barycentre_xAt]
  rfl

/-! ### The affine form -/

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- `∫ (α F + β G + γ) = α ∫ F + β ∫ G + γ` for a probability measure. -/
theorem integral_affine_two {F G : Ω → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) (α β γ : ℝ) :
    ∫ ω, (α * F ω + β * G ω + γ) ∂μ = α * ∫ ω, F ω ∂μ + β * ∫ ω, G ω ∂μ + γ := by
  have h1 : Integrable (fun ω => α * F ω) μ := hF.const_mul α
  have h2 : Integrable (fun ω => β * G ω) μ := hG.const_mul β
  have h12 : Integrable (fun ω => α * F ω + β * G ω) μ := h1.add h2
  rw [integral_add h12 (integrable_const γ), integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const]
  simp

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The one-step decomposition along the inventory benchmark**: if
`Y_{i+1} = p (X_{i+1} − m') + y'` with deterministic `p, m', y'`, then `Y_{i+1}` is the
`ℱᵢ`-measurable `p (Xᵢ + τ bᵢ − m') + y'` plus the increment of `p sᵢ`. -/
theorem Y_succ_ae_eq_inventory_step (hs : Θ.IsScheme) (i : Fin N) (c : Fin n) {p m' y' : ℝ}
    (hY : (Θ.bwd c).Y i.succ =ᵐ[μ] fun ω => p * ((Θ.fwd c).X i.succ ω - m') + y') :
    (Θ.bwd c).Y i.succ =ᵐ[μ] fun ω =>
      (p * ((Θ.fwd c).X i.castSucc ω + D.τ * (Θ.fwd c).b i ω - m') + y')
        + (D.step i).incrFun (p • (Θ.fwd c).sv i) ω := by
  filter_upwards [hY, (hs.fwd c) i, (D.step i).incrFun_smul ((Θ.fwd c).sv i) p] with ω h1 h2 h3
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The affine form of an exact solution of the inventory benchmark**: for `R > 0`,
`Q, Q̄, Q_T, Q̄_T ≥ 0` and a step with `1 + κτ > 0`, `1 + (κ + ā)τ > 0`, at every node `k` and
on every coordinate, `𝔼Y_k = Π_k 𝔼X_k` and `Y_k = P_k (X_k − 𝔼X_k) + Π_k 𝔼X_k` almost surely,
with `P = invRic κ R Q Q_T τ N` and `Π = invRic (κ + ā) R Q̄ Q̄_T τ N`. -/
theorem Y_ae_eq_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQbar : 0 ≤ Qbar) (hQT : 0 ≤ QT)
    (hQbarT : 0 ≤ QbarT) (hκ : 0 < 1 + κ * D.τ) (hκa : 0 < 1 + (κ + abar) * D.τ)
    (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (k : Fin (N + 1))
    (c : Fin n) :
    ∫ ω, (Θ.bwd c).Y k ω ∂μ
        = invRic (κ + abar) R Qbar QbarT D.τ N k * ∫ ω, (Θ.fwd c).X k ω ∂μ
      ∧ (Θ.bwd c).Y k =ᵐ[μ] fun ω =>
        invRic κ R Q QT D.τ N k * ((Θ.fwd c).X k ω - ∫ ω, (Θ.fwd c).X k ω ∂μ)
          + invRic (κ + abar) R Qbar QbarT D.τ N k * ∫ ω, (Θ.fwd c).X k ω ∂μ := by
  have hτ0 : 0 ≤ D.τ := D.τ_nonneg
  induction k using Fin.reverseInduction with
  | last =>
    have hXN : Integrable ((Θ.fwd c).X (Fin.last N)) μ :=
      ((Θ.fwd c).memLp_X _).integrable one_le_two
    have hY : (Θ.bwd c).Y (Fin.last N) =ᵐ[μ] fun ω =>
        QT * ((Θ.fwd c).X (Fin.last N) ω - ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ)
          + QbarT * ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ := by
      filter_upwards [(hs.bwd c).terminal] with ω hω
      rw [hω, hf.g c, evalG_inventory]
    rw [invRic_last, invRic_last]
    refine ⟨?_, hY⟩
    rw [integral_congr_ae hY]
    have e : (fun ω => QT * ((Θ.fwd c).X (Fin.last N) ω
        - ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ) + QbarT * ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ)
        = fun ω => QT * (Θ.fwd c).X (Fin.last N) ω + 0 * (Θ.fwd c).X (Fin.last N) ω
          + (QbarT - QT) * ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ := by
      funext ω
      ring
    rw [e, integral_affine_two hXN hXN]
    ring
  | cast i ih =>
    obtain ⟨ihm, ihY⟩ := ih
    set P' := invRic κ R Q QT D.τ N i.succ with hP'
    set Pb' := invRic (κ + abar) R Qbar QbarT D.τ N i.succ with hPb'
    set m' := ∫ ω, (Θ.fwd c).X i.succ ω ∂μ with hm'_def
    set mi := ∫ ω, (Θ.fwd c).X i.castSucc ω ∂μ with hmi_def
    set yi := ∫ ω, (Θ.bwd c).Y i.castSucc ω ∂μ with hyi_def
    have hX : Integrable ((Θ.fwd c).X i.castSucc) μ :=
      ((Θ.fwd c).memLp_X _).integrable one_le_two
    have hYi : Integrable ((Θ.bwd c).Y i.castSucc) μ :=
      ((Θ.bwd c).memLp_Y _).integrable one_le_two
    have hb : (Θ.fwd c).b i = fun ω => -(κ * (Θ.fwd c).X i.castSucc ω) - abar * mi
        - R⁻¹ * (Θ.bwd c).Y i.castSucc ω := by
      rw [hf.b i c]
      funext ω
      exact evalB_inventory i c ω
    have hfd : (Θ.bwd c).f i = fun ω => -(κ * (Θ.bwd c).Y i.castSucc ω) - abar * yi
        + Q * ((Θ.fwd c).X i.castSucc ω - mi) + Qbar * mi := by
      rw [hf.f i c]
      funext ω
      exact evalF_inventory i c ω
    -- the forward mean
    have hm' : m' = mi + D.τ * (-(κ * mi) - abar * mi - R⁻¹ * yi) := by
      rw [hm'_def, HForwardData.integral_X_succ (hs.fwd c) i, hb]
      have e : (fun ω => -(κ * (Θ.fwd c).X i.castSucc ω) - abar * mi
          - R⁻¹ * (Θ.bwd c).Y i.castSucc ω)
          = fun ω => (-κ) * (Θ.fwd c).X i.castSucc ω + (-R⁻¹) * (Θ.bwd c).Y i.castSucc ω
            + (-(abar * mi)) := by
        funext ω
        ring
      rw [e, integral_affine_two hX hYi]
      ring
    -- the mean of the backward step
    have hmean : Pb' * m' = yi - D.τ * (-(κ * yi) - abar * yi + Qbar * mi) := by
      rw [← ihm, HBackwardData.integral_Y_succ (hs.bwd c) i, hfd]
      have e : (fun ω => -(κ * (Θ.bwd c).Y i.castSucc ω) - abar * yi
          + Q * ((Θ.fwd c).X i.castSucc ω - mi) + Qbar * mi)
          = fun ω => Q * (Θ.fwd c).X i.castSucc ω + (-κ) * (Θ.bwd c).Y i.castSucc ω
            + (-(abar * yi) - Q * mi + Qbar * mi) := by
        funext ω
        ring
      rw [e, integral_affine_two hX hYi]
      ring
    -- the one-step decomposition
    have hstep := Y_succ_ae_eq_inventory_step hs i c ihY
    have hA : MemLp (fun ω => P' * ((Θ.fwd c).X i.castSucc ω + D.τ * (Θ.fwd c).b i ω - m')
        + Pb' * m') 2 μ :=
      (((((Θ.fwd c).memLp_X _).add (((Θ.fwd c).memLp_b i).const_mul _)).sub
        (memLp_const _)).const_mul _).add (memLp_const _)
    have hAm : StronglyMeasurable[D.ℱ i.castSucc]
        (fun ω => P' * ((Θ.fwd c).X i.castSucc ω + D.τ * (Θ.fwd c).b i ω - m') + Pb' * m') :=
      (((((Θ.fwd c).adapted_X _).add (((Θ.fwd c).adapted_b i).const_mul _)).sub
        stronglyMeasurable_const).const_mul _).add stronglyMeasurable_const
    obtain ⟨-, hYA⟩ := (Θ.bwd c).dM_ae_eq_zero_of_Y_succ i ((hs.bwd c).backward i) hA hAm _ hstep
    -- the recursions
    have hdP := invRic_mul_denom hR hQ hQT hκ hτ0 i
    have hdPb := invRic_mul_denom hR hQbar hQbarT hκa hτ0 i
    have hP1 := invRic_denom_pos hR hQ hQT hκ hτ0 (N := N) i.succ
    have hPb1 := invRic_denom_pos hR hQbar hQbarT hκa hτ0 (N := N) i.succ
    rw [← hP'] at hdP hP1
    rw [← hPb'] at hdPb hPb1
    have hy : yi = invRic (κ + abar) R Qbar QbarT D.τ N i.castSucc * mi := by
      refine mul_left_cancel₀ hPb1.ne' ?_
      rw [← mul_assoc, hdPb]
      linear_combination (-1 : ℝ) * hmean + Pb' * hm'
    refine ⟨hy, ?_⟩
    filter_upwards [hYA] with ω hω
    simp only [hfd, hb] at hω
    refine mul_left_cancel₀ hP1.ne' ?_
    rw [mul_add, ← mul_assoc, hdP, ← hy]
    linear_combination hω + hmean - P' * hm'

/-- **The centred affine form of an exact solution of the inventory benchmark**: for `R > 0`,
`Q, Q_T ≥ 0` and a step with `1 + κτ > 0`, at every node `k` and on every coordinate,
`Y_k = P_k (X_k − 𝔼X_k) + 𝔼Y_k` almost surely, with `P = invRic κ R Q Q_T τ N`. -/
theorem Yc_ae_eq_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQT : 0 ≤ QT) (hκ : 0 < 1 + κ * D.τ)
    (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (k : Fin (N + 1))
    (c : Fin n) :
    (Θ.bwd c).Y k =ᵐ[μ] fun ω =>
      invRic κ R Q QT D.τ N k * ((Θ.fwd c).X k ω - ∫ ω, (Θ.fwd c).X k ω ∂μ)
        + ∫ ω, (Θ.bwd c).Y k ω ∂μ := by
  have hτ0 : 0 ≤ D.τ := D.τ_nonneg
  induction k using Fin.reverseInduction with
  | last =>
    have hXN : Integrable ((Θ.fwd c).X (Fin.last N)) μ :=
      ((Θ.fwd c).memLp_X _).integrable one_le_two
    have hY : (Θ.bwd c).Y (Fin.last N) =ᵐ[μ] fun ω =>
        QT * ((Θ.fwd c).X (Fin.last N) ω - ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ)
          + QbarT * ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ := by
      filter_upwards [(hs.bwd c).terminal] with ω hω
      rw [hω, hf.g c, evalG_inventory]
    have hI : ∫ ω, (Θ.bwd c).Y (Fin.last N) ω ∂μ
        = QbarT * ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ := by
      rw [integral_congr_ae hY]
      have e : (fun ω => QT * ((Θ.fwd c).X (Fin.last N) ω
          - ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ) + QbarT * ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ)
          = fun ω => QT * (Θ.fwd c).X (Fin.last N) ω + 0 * (Θ.fwd c).X (Fin.last N) ω
            + (QbarT - QT) * ∫ ω, (Θ.fwd c).X (Fin.last N) ω ∂μ := by
        funext ω
        ring
      rw [e, integral_affine_two hXN hXN]
      ring
    rw [invRic_last, hI]
    exact hY
  | cast i ih =>
    set P' := invRic κ R Q QT D.τ N i.succ with hP'
    set y' := ∫ ω, (Θ.bwd c).Y i.succ ω ∂μ with hy'_def
    set m' := ∫ ω, (Θ.fwd c).X i.succ ω ∂μ with hm'_def
    set mi := ∫ ω, (Θ.fwd c).X i.castSucc ω ∂μ with hmi_def
    set yi := ∫ ω, (Θ.bwd c).Y i.castSucc ω ∂μ with hyi_def
    have hX : Integrable ((Θ.fwd c).X i.castSucc) μ :=
      ((Θ.fwd c).memLp_X _).integrable one_le_two
    have hYi : Integrable ((Θ.bwd c).Y i.castSucc) μ :=
      ((Θ.bwd c).memLp_Y _).integrable one_le_two
    have hb : (Θ.fwd c).b i = fun ω => -(κ * (Θ.fwd c).X i.castSucc ω) - abar * mi
        - R⁻¹ * (Θ.bwd c).Y i.castSucc ω := by
      rw [hf.b i c]
      funext ω
      exact evalB_inventory i c ω
    have hfd : (Θ.bwd c).f i = fun ω => -(κ * (Θ.bwd c).Y i.castSucc ω) - abar * yi
        + Q * ((Θ.fwd c).X i.castSucc ω - mi) + Qbar * mi := by
      rw [hf.f i c]
      funext ω
      exact evalF_inventory i c ω
    have hm' : m' = mi + D.τ * (-(κ * mi) - abar * mi - R⁻¹ * yi) := by
      rw [hm'_def, HForwardData.integral_X_succ (hs.fwd c) i, hb]
      have e : (fun ω => -(κ * (Θ.fwd c).X i.castSucc ω) - abar * mi
          - R⁻¹ * (Θ.bwd c).Y i.castSucc ω)
          = fun ω => (-κ) * (Θ.fwd c).X i.castSucc ω + (-R⁻¹) * (Θ.bwd c).Y i.castSucc ω
            + (-(abar * mi)) := by
        funext ω
        ring
      rw [e, integral_affine_two hX hYi]
      ring
    have hmean : y' = yi - D.τ * (-(κ * yi) - abar * yi + Qbar * mi) := by
      rw [hy'_def, HBackwardData.integral_Y_succ (hs.bwd c) i, hfd]
      have e : (fun ω => -(κ * (Θ.bwd c).Y i.castSucc ω) - abar * yi
          + Q * ((Θ.fwd c).X i.castSucc ω - mi) + Qbar * mi)
          = fun ω => Q * (Θ.fwd c).X i.castSucc ω + (-κ) * (Θ.bwd c).Y i.castSucc ω
            + (-(abar * yi) - Q * mi + Qbar * mi) := by
        funext ω
        ring
      rw [e, integral_affine_two hX hYi]
      ring
    have hstep := Y_succ_ae_eq_inventory_step hs i c ih
    have hA : MemLp (fun ω => P' * ((Θ.fwd c).X i.castSucc ω + D.τ * (Θ.fwd c).b i ω - m')
        + y') 2 μ :=
      (((((Θ.fwd c).memLp_X _).add (((Θ.fwd c).memLp_b i).const_mul _)).sub
        (memLp_const _)).const_mul _).add (memLp_const _)
    have hAm : StronglyMeasurable[D.ℱ i.castSucc]
        (fun ω => P' * ((Θ.fwd c).X i.castSucc ω + D.τ * (Θ.fwd c).b i ω - m') + y') :=
      (((((Θ.fwd c).adapted_X _).add (((Θ.fwd c).adapted_b i).const_mul _)).sub
        stronglyMeasurable_const).const_mul _).add stronglyMeasurable_const
    obtain ⟨-, hYA⟩ := (Θ.bwd c).dM_ae_eq_zero_of_Y_succ i ((hs.bwd c).backward i) hA hAm _ hstep
    have hdP := invRic_mul_denom hR hQ hQT hκ hτ0 i
    have hP1 := invRic_denom_pos hR hQ hQT hκ hτ0 (N := N) i.succ
    rw [← hP'] at hdP hP1
    filter_upwards [hYA] with ω hω
    simp only [hfd, hb] at hω
    refine mul_left_cancel₀ hP1.ne' ?_
    rw [mul_add, ← mul_assoc, hdP]
    linear_combination hω + hmean - P' * hm'

/-- **The forward mean recursion of the inventory benchmark**: under the hypotheses of
`Y_ae_eq_inventory`, `m_{i+1} = mᵢ (1 − τ (κ + ā + Πᵢ / R))`, `mᵢ = 𝔼Xᵢ`. -/
theorem integral_X_succ_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQbar : 0 ≤ Qbar) (hQT : 0 ≤ QT)
    (hQbarT : 0 ≤ QbarT) (hκ : 0 < 1 + κ * D.τ) (hκa : 0 < 1 + (κ + abar) * D.τ)
    (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (i : Fin N)
    (c : Fin n) :
    ∫ ω, (Θ.fwd c).X i.succ ω ∂μ = (∫ ω, (Θ.fwd c).X i.castSucc ω ∂μ)
      * (1 - D.τ * (κ + abar + invRic (κ + abar) R Qbar QbarT D.τ N i.castSucc / R)) := by
  have hy := (Y_ae_eq_inventory hR hQ hQbar hQT hQbarT hκ hκa hs hf i.castSucc c).1
  have hX : Integrable ((Θ.fwd c).X i.castSucc) μ := ((Θ.fwd c).memLp_X _).integrable one_le_two
  have hYi : Integrable ((Θ.bwd c).Y i.castSucc) μ := ((Θ.bwd c).memLp_Y _).integrable one_le_two
  rw [HForwardData.integral_X_succ (hs.fwd c) i, hf.b i c]
  have e : Θ.evalB (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T i c
      = fun ω => (-κ) * (Θ.fwd c).X i.castSucc ω + (-R⁻¹) * (Θ.bwd c).Y i.castSucc ω
        + (-(abar * ∫ ω, (Θ.fwd c).X i.castSucc ω ∂μ)) := by
    funext ω
    rw [evalB_inventory]
    ring
  rw [e, integral_affine_two hX hYi, hy]
  ring

/-- **The one-step decomposition of the inventory benchmark**: under the hypotheses of
`Yc_ae_eq_inventory`, `Y_{i+1}` is an `ℱᵢ`-measurable square-integrable variable plus the
increment of `P_{i+1} sᵢ`. -/
theorem exists_Y_succ_ae_eq_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQT : 0 ≤ QT)
    (hκ : 0 < 1 + κ * D.τ) (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (i : Fin N)
    (c : Fin n) :
    ∃ A : Ω → ℝ, MemLp A 2 μ ∧ StronglyMeasurable[D.ℱ i.castSucc] A
      ∧ (Θ.bwd c).Y i.succ =ᵐ[μ] fun ω =>
        A ω + (D.step i).incrFun (invRic κ R Q QT D.τ N i.succ • (Θ.fwd c).sv i) ω := by
  have ihY := Yc_ae_eq_inventory hR hQ hQT hκ hs hf i.succ c
  exact ⟨_, (((((Θ.fwd c).memLp_X _).add (((Θ.fwd c).memLp_b i).const_mul _)).sub
      (memLp_const _)).const_mul _).add (memLp_const _),
    (((((Θ.fwd c).adapted_X _).add (((Θ.fwd c).adapted_b i).const_mul _)).sub
      stronglyMeasurable_const).const_mul _).add stronglyMeasurable_const,
    Y_succ_ae_eq_inventory_step hs i c ihY⟩

/-- **The integrands of the inventory benchmark**: under the hypotheses of `Yc_ae_eq_inventory`,
the integrand of the backward coordinate `c` at the step `i` is `P_{i+1}` times the forward
integrand `(σ₀_{c·}, h₀_c)`, almost surely. -/
theorem Z_ae_eq_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQT : 0 ≤ QT) (hκ : 0 < 1 + κ * D.τ)
    (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (i : Fin N)
    (c : Fin n) :
    (Θ.bwd c).Z i =ᵐ[μ] fun _ =>
      invRic κ R Q QT D.τ N i.succ • integrandCoordEquiv ν (Fin n) (Fin d) (toLp 2 (σ₀, h₀)) c := by
  obtain ⟨A, hA, hAm, hY⟩ :=
    exists_Y_succ_ae_eq_inventory hR hQ hQT hκ hs hf i c
  have hZ := (Θ.bwd c).Zv_eq_of_Y_succ i ((hs.bwd c).backward i) hA hAm _ hY
  simp only [HBackwardData.Zv, HForwardData.sv] at hZ
  have h2 := congrArg Subtype.val hZ
  simp only [coe_toLpMeas, Submodule.coe_smul] at h2
  filter_upwards [((Θ.bwd c).memLp_Z i).coeFn_toLp, ((Θ.fwd c).memLp_s i).coeFn_toLp,
    Lp.coeFn_smul (invRic κ R Q QT D.τ N i.succ) (((Θ.fwd c).memLp_s i).toLp _)]
    with ω h3 h4 h5
  rw [← h3, h2, h5, Pi.smul_apply, h4, hf.s i c]
  rfl

/-- **The orthogonal martingale of the inventory benchmark vanishes**: under the hypotheses of
`Yc_ae_eq_inventory`, `M ≡ 0` almost surely, on every coordinate and at every node. -/
theorem M_ae_eq_zero_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQT : 0 ≤ QT) (hκ : 0 < 1 + κ * D.τ)
    (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (c : Fin n)
    (k : Fin (N + 1)) : (Θ.bwd c).M k =ᵐ[μ] 0 := by
  have hΔ : ∀ i : Fin N,
      (fun ω => (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω) =ᵐ[μ] 0 := fun i => by
    obtain ⟨A, hA, hAm, hY⟩ :=
      exists_Y_succ_ae_eq_inventory hR hQ hQT hκ hs hf i c
    exact ((Θ.bwd c).dM_ae_eq_zero_of_Y_succ i ((hs.bwd c).backward i) hA hAm _ hY).1
  filter_upwards [(Θ.bwd c).M_zero, ae_all_iff.mpr hΔ] with ω h0 hω
  have e := cum_telescope (fun k => (Θ.bwd c).M k ω) k
  have hz : cum (fun j : Fin N => (Θ.bwd c).M j.succ ω - (Θ.bwd c).M j.castSucc ω) k = 0 := by
    unfold cum
    exact Finset.sum_eq_zero fun j _ => hω _
  rw [hz] at e
  simp only [Pi.zero_apply] at h0 ⊢
  linarith

/-- **The integrands of the inventory benchmark in coordinates**: under the hypotheses of
`Yc_ae_eq_inventory`, almost surely `Z_{c j, i} = P_{i+1} σ₀(c, j)` for every `j` and
`U_{c, i}(e) = P_{i+1} h₀(e)_c` for `ν`-almost every mark `e`. -/
theorem Z_apply_ae_inventory (hR : 0 < R) (hQ : 0 ≤ Q) (hQT : 0 ≤ QT) (hκ : 0 < 1 + κ * D.τ)
    (hs : Θ.IsScheme)
    (hf : Θ.Follows (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) T) (i : Fin N)
    (c : Fin n) :
    ∀ᵐ ω ∂μ, (∀ j, ((Θ.bwd c).Z i ω).fst j = invRic κ R Q QT D.τ N i.succ * σ₀ (c, j))
      ∧ ∀ᵐ e ∂ν, ((Θ.bwd c).Z i ω).snd e = invRic κ R Q QT D.τ N i.succ * h₀ e c := by
  filter_upwards [Z_ae_eq_inventory hR hQ hQT hκ hs hf i c] with ω hω
  rw [hω]
  refine ⟨fun j => ?_, ?_⟩
  · rw [WithLp.smul_fst, PiLp.smul_apply, integrandCoordEquiv_apply, toLp_fst, rowsEquiv_apply,
      smul_eq_mul]
    rfl
  · rw [WithLp.smul_snd, integrandCoordEquiv_apply, toLp_snd,
      show (toLp 2 (σ₀, h₀)).snd = h₀ from rfl]
    filter_upwards [Lp.coeFn_smul (invRic κ R Q QT D.τ N i.succ) (lpCoord ν c h₀),
      coeFn_lpCoord c h₀] with e h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]

end HVecTuple

end APosteriori.CoupledFBSDEJ
