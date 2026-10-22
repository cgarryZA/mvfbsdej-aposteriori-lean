/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Analysis.GronwallIntegral
import APosteriori.AffineBSDEJMean
import APosteriori.BenchmarkInventory
import APosteriori.Preamble

/-!
# The continuous two-Riccati reference of the inventory benchmark

For the mean-field inventory benchmark of §8.2.4 of the a-posteriori paper (`inventoryCoeffs`),
coordinate by coordinate on `ℝⁿ`,

`b = −κ X − ā m − R⁻¹ Y`, `σ = σ₀`, `h = h₀`, `f = −κ Y − ā 𝔼 Y + Q (X − m) + Q̄ m`,
`g = Q_T (X_T − m_T) + Q̄_T m_T`, `m = 𝔼 X`,

let `P` and `Π` solve on `[0, T]` the scalar Riccati equations

`P' = 2κ P + P² / R − Q`, `P(T) = Q_T`, `Π' = 2(κ + ā) Π + Π² / R − Q̄`, `Π(T) = Q̄_T`.

Every solution `(X, Y, Z, U)` of the benchmark in the class `𝒮` has the affine form

`Y_t = P_t (X_t − m_t) + Π_t m_t`,   `Z_t = P_t σ₀`,   `U_t = P_t h₀`,   `m_t = 𝔼 X_t`.

By the product rule for the deterministic weight `P`, `V = Y_k − P X_k` solves a linear backward
equation with the deterministic terminal value `(Q̄_T − Q_T) m_{k,T}` and the drift
`−(κ + P / R) V − ā 𝔼 Y_k + (Q̄ − Q − ā P) m_k`, affine in `V` with deterministic bounded
coefficients, by the Riccati equation of `P`. Its integrands `Z_k − P σ₀` and `U_k − P h₀` vanish,
and `V` is deterministic
(`MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.ae_forall_eq_integral_of_affine`). By the
product rule for `Π`, the mean `W = 𝔼 Y_k − Π m_k` of `Y_k − Π X_k` satisfies `W(t) = ∫_t^T G` with
`G = −(κ + ā + Π / R) W` at almost every time, by the Riccati equation of `Π`, and `W(T) = 0`;
the backward Grönwall inequality gives `W = 0`.

The Pontryagin principle that produces the system from the control problem is not part of this
file.

## Main statements

* `eq_zero_of_eq_setIntegral_Icc` — a backward Grönwall inequality.
* `inventory_f_add_apply` — the driver plus a weighted state and drift, along a tuple.
* `fst_tupleMean_lawP2_tupleAt_apply`, `snd_fst_tupleMean_lawP2_tupleAt_apply`,
  `barycentre_lawP2_apply` — the means of the law of a square-integrable tuple or state.
* `Solves.inventory_sub_mul` — `Y_k − p X_k` solves a linear backward equation.
* `Solves.inventory_feedback` — the integrands, and `Y − P X` is deterministic.
* `Solves.inventory_mean` — `𝔼 Y_t = Π_t 𝔼 X_t`.
* `SolutionS.inventory_reference`, `SolutionSEnl.inventory_reference` — the continuous
  reference.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.Stability APosteriori.WellPosedness.Stability
    MVFBSDEJ.WellPosedness.BrownianPoisson APosteriori.WellPosedness.BrownianPoisson
        MVFBSDEJ.WellPosedness.Enlarged LevyStochCalc

/-! ### A backward Grönwall inequality -/

/-- **A backward Grönwall inequality.** If `W(t) = ∫_t^T G` on `[0, T]` for an integrable `G`
with `|G| ≤ K |W|` almost everywhere on `[0, T]`, then `W = 0` on `[0, T]`. -/
theorem eq_zero_of_eq_setIntegral_Icc {T K : ℝ} (hK : 0 ≤ K) {W G : ℝ → ℝ}
    (hG : IntegrableOn G (Set.Icc 0 T))
    (hW : ∀ t ∈ Set.Icc (0 : ℝ) T, W t = ∫ s in Set.Icc t T, G s)
    (hGW : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), |G s| ≤ K * |W s|) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, W t = 0 := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  -- `W` is continuous on `[0, T]`
  have hWi : ∀ t ∈ Set.Icc (0 : ℝ) T, W t = ∫ s in t..T, G s := fun t ht => by
    rw [hW t ht, intervalIntegral.integral_of_le ht.2, integral_Icc_eq_integral_Ioc]
  have hWc : ContinuousOn W (Set.Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := 0) (b := T)
      (f := G) (by rwa [Set.uIcc_of_le hT])
    rw [Set.uIcc_of_le hT] at h
    exact h.congr hWi
  -- the time-reversed `|W|`
  have hmaps : Set.MapsTo (fun u => T - u) (Set.Icc 0 T) (Set.Icc 0 T) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hfc : ContinuousOn (fun u => |W (T - u)|) (Set.Icc 0 T) :=
    (hWc.comp (continuousOn_const.sub continuousOn_id) hmaps).abs
  have hG' : ∀ u ∈ Set.Icc (0 : ℝ) T, |W (T - u)| ≤ ∫ s in Set.Icc (T - u) T, |G s| :=
    fun u hu => by
    rw [hW _ (hmaps hu)]
    exact abs_integral_le_integral_abs
  have hsub : ∀ u ∈ Set.Icc (0 : ℝ) T, Set.Icc (T - u) T ⊆ Set.Icc 0 T := fun u hu =>
    Set.Icc_subset_Icc (hmaps hu).1 le_rfl
  have h0 := LevyStochCalc.Analysis.eq_zero_of_le_mul_setIntegral (a := 0) (b := T) hK
    (f := fun u => |W (T - u)|) (B := ∫ s in Set.Icc 0 T, |G s|)
    (hfc.aestronglyMeasurable measurableSet_Icc) (fun _ => abs_nonneg _)
    (fun u hu => (hG' u hu).trans (setIntegral_mono_set hG.abs
      (Eventually.of_forall fun _ => abs_nonneg _) (hsub u hu).eventuallyLE)) ?_
  · have h := h0 (T - t₀) (hmaps ht₀)
    simpa using h
  intro u hu
  have hWu : IntegrableOn (fun s => K * |W s|) (Set.Icc (T - u) T) :=
    ((hWc.mono (hsub u hu)).abs.const_smul K).integrableOn_Icc
  calc |W (T - u)| ≤ ∫ s in Set.Icc (T - u) T, |G s| := hG' u hu
    _ ≤ ∫ s in Set.Icc (T - u) T, K * |W s| :=
        setIntegral_mono_ae_restrict (hG.mono_set (hsub u hu)).abs hWu
          (ae_restrict_of_ae_restrict_of_subset (hsub u hu) hGW)
    _ = K * ∫ v in Set.Ioc 0 u, |W (T - v)| := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [hu.1] : T - u ≤ T),
          ← intervalIntegral.integral_of_le hu.1]
        have h := intervalIntegral.integral_comp_sub_left (fun s => |W s|) T (a := 0) (b := u)
        rw [sub_zero] at h
        rw [h]

/-! ### The coefficients along a tuple -/

section Coefficients

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n d : ℕ}
  {κ abar R Q Qbar QT QbarT : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- The driver plus a weighted state and drift of the inventory benchmark: for a weight `p` with
derivative `p'`, `f_k + p' x_k + p b_k = −(κ + p / R) y_k + (p' + Q − κ p) x_k
  − ā m_Y(μ)_k + (Q̄ − Q − ā p) m_X(μ)_k`. -/
theorem inventory_f_add_apply (θ : TupleH ν n n d) (μ : P2 (TupleH ν n n d)) (s p p' : ℝ)
    (k : Fin n) :
    (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).f s θ μ k
      + (p' * θ.1 k + p * (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀).b s θ μ k)
      = -(κ + p / R) * θ.2.1 k + (p' + Q - κ * p) * θ.1 k
        + (-abar * (tupleMean μ).2.1 k + (Qbar - Q - abar * p) * (tupleMean μ).1 k) := by
  simp only [inventoryCoeffs, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg,
    WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Coefficients

/-! ### The means of the law -/

section Means

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {P : Measure Ω}
  [IsProbabilityMeasure P] {n m d : ℕ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}

/-- Along a square-integrable tuple, the state mean of its law is the mean of the state. -/
theorem fst_tupleMean_lawP2_tupleAt_apply {s : ℝ} (h : MemLp (tupleAt ν X Y Z U s) 2 P)
    (i : Fin n) : (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1 i = ∫ ω, X i s ω ∂P := by
  have hi := h.integrable one_le_two
  rw [tupleMean_lawP2 h, fst_integral hi]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi.fst).symm

/-- Along a square-integrable tuple, the value mean of its law is the mean of the value. -/
theorem snd_fst_tupleMean_lawP2_tupleAt_apply {s : ℝ} (h : MemLp (tupleAt ν X Y Z U s) 2 P)
    (k : Fin m) : (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).2.1 k = ∫ ω, Y k s ω ∂P := by
  have hi := h.integrable one_le_two
  rw [tupleMean_lawP2 h, snd_integral hi, fst_integral hi.snd]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hi.snd.fst).symm

/-- The barycentre of the law of a square-integrable state is its mean, coordinatewise. -/
theorem barycentre_lawP2_apply {x : Fin n → Ω → ℝ} (h : ∀ i, MemLp (x i) 2 P) (i : Fin n) :
    barycentre (lawP2 P fun ω => (WithLp.toLp 2 fun i => x i ω : EuclideanSpace ℝ (Fin n))) i
      = ∫ ω, x i ω ∂P := by
  have hm : MemLp (fun ω => (WithLp.toLp 2 fun i => x i ω : EuclideanSpace ℝ (Fin n))) 2 P :=
    memLp_piLp_iff.mpr h
  rw [barycentre_lawP2 hm]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hm.integrable one_le_two)).symm

end Means

/-! ### The weighted processes of a solution -/

section Solution

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}
  {κ abar R Q Qbar QT QbarT : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin n → ℝ → Ω → ℝ}
  {Z : Fin n → ℝ → Ω → Fin d → ℝ} {U : Fin n → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **`Y − p X` for the inventory benchmark.** For a solution of the inventory benchmark and a
weight `p` with derivative `p'` continuous on `[0, T]`, `Y_k − p X_k` solves the linear backward
equation with terminal value `g_k(X_T, Law X_T) − p(T) X_{k,T}`, drift
`−(κ + p / R) Y_k + (p' + Q − κ p) X_k − ā m_Y(μ_s)_k + (Q̄ − Q − ā p) m_X(μ_s)_k` on `[0, T]`
and integrands `Z_k − p σ_k`, `U_k − p γ_k`, the weight read at the time clamped to `[0, T]`. -/
theorem Solves.inventory_sub_mul
    (hs : Solves D ℱ hℱW hℱN T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) ξ₀ X Y Z U γ)
    (hT : 0 ≤ T) {p p' : ℝ → ℝ}
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt p (p' t) (Set.Icc 0 T) t)
    (hp' : ContinuousOn p' (Set.Icc 0 T)) (k : Fin n) :
    LinearBSDEJ D ℱ hℱW hℱN T
      (fun ω => terminalVal P T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) X k ω
        - p T * X k T ω)
      (fun ω s => (Set.Icc 0 T).indicator (fun s => -(κ + p s / R) * Y k s ω
        + (p' s + Q - κ * p s) * X k s ω
        + (-abar * (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).2.1 k
          + (Qbar - Q - abar * p s) * (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1 k)) s)
      (fun t ω => Y k t ω - p (clampTime T t) * X k t ω)
      (fun s ω j => Z k s ω j - p (clampTime T s)
        * diffusionProc P T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) X Y Z U k s ω j)
      (fun s ω e => U k s ω e - p (clampTime T s) * jumpProc T γ k s ω e) := by
  have h := (hs.linearBSDEJ k).sub_sum_mul (ι := Unit) (fun _ => hs.linearFSDEJ k) hT
    (q := fun _ => p) (q' := fun _ => p') (fun _ => hp) (fun _ => hp')
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  convert h using 1
  funext ω s
  by_cases hs' : s ∈ Set.Icc (0 : ℝ) T
  · rw [Set.indicator_of_mem hs', Set.indicator_of_mem hs', driverProc_of_mem (P := P) hs',
      driftProc_of_mem (P := P) hs']
    exact (inventory_f_add_apply (QT := QT) (QbarT := QbarT) (σ₀ := σ₀) (h₀ := h₀)
      (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s)) s (p s) (p' s) k).symm
  · rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs',
      driverProc_of_notMem (P := P) hs', add_zero]

/-- **The integrands and the backward state of a solution of the inventory benchmark.** Let `p`
solve `p' = 2κ p + p² / R − Q` on `[0, T]` with `p(T) = Q_T`, and let `(X, Y, Z, U)` solve the
inventory benchmark over a filtration whose null sets lie in its time-`0` field, whose
right-continuation is constant before `0` and which admits a cross witness, for `T > 0`. Then
`Z_{k,s} = p(s) σ₀(k, ·)` and `U_{k,s} = p(s) h₀(·)_k` at almost every time, almost surely, and
almost surely `Y_{k,t} − p(t) X_{k,t} = 𝔼 Y_{k,t} − p(t) 𝔼 X_{k,t}` for every `t ∈ [0, T]`. -/
theorem Solves.inventory_feedback
    (hs : Solves D ℱ hℱW hℱN T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) ξ₀ X Y Z U γ)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    {p : ℝ → ℝ} (hpT : p T = QT)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt p (2 * κ * p t + p t ^ 2 / R - Q) (Set.Icc 0 T) t) :
    (∀ c, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
      (∀ j, Z c s ω j = p s * σ₀ (c, j)) ∧ ∀ᵐ e ∂ν, U c s ω e = p s * h₀ e c)
    ∧ ∀ c, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Y c t ω - p t * X c t ω = ∫ ω', Y c t ω' ∂P - p t * ∫ ω', X c t ω' ∂P := by
  have hpc : ContinuousOn p (Set.Icc 0 T) := fun t ht => (hp t ht).continuousWithinAt
  have hd : ContinuousOn (fun t => 2 * κ * p t + p t ^ 2 / R - Q) (Set.Icc 0 T) :=
    ((continuousOn_const.mul hpc).add ((hpc.pow 2).div_const R)).sub continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM T ⟨hT.le, le_rfl⟩)
  have hV := fun k => Solves.inventory_sub_mul hs hT.le hp hd k
  -- the terminal value of `Y − p X` is deterministic
  have hξ : ∀ k, (fun ω => terminalVal P T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) X k ω
      - p T * X k T ω) =ᵐ[P] fun _ => (QbarT - QT) * barycentre
        (lawP2 P fun ω => (WithLp.toLp 2 fun i => X i T ω : EuclideanSpace ℝ (Fin n))) k :=
    fun k => Eventually.of_forall fun ω => by
      simp only [terminalVal, inventoryCoeffs, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpT]
      ring
  -- the drift of `Y − p X` is affine in it, with a deterministic bounded coefficient
  have hL : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k j,
      |(Matrix.diagonal fun _ : Fin n => -(κ + p s / R)) k j| ≤ |κ| + M / |R| := by
    intro s hs' k j
    rw [Matrix.diagonal_apply]
    split_ifs
    · rw [abs_neg]
      calc |κ + p s / R| ≤ |κ| + |p s / R| := abs_add_le _ _
        _ ≤ |κ| + M / |R| := by
          rw [abs_div]
          gcongr
          exact hM s hs'
    · rw [abs_zero]
      positivity
  have hφ : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P, ∀ k,
      (Set.Icc 0 T).indicator (fun s => -(κ + p s / R) * Y k s ω
        + ((2 * κ * p s + p s ^ 2 / R - Q) + Q - κ * p s) * X k s ω
        + (-abar * (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).2.1 k
          + (Qbar - Q - abar * p s) * (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1 k)) s
        = ∑ j, (Matrix.diagonal fun _ : Fin n => -(κ + p s / R)) k j
            * (Y j s ω - p (clampTime T s) * X j s ω)
          + (-abar * (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).2.1 k
            + (Qbar - Q - abar * p s) * (tupleMean (lawP2 P (tupleAt ν X Y Z U s))).1 k) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    refine Eventually.of_forall fun ω k => ?_
    simp only [Set.indicator_of_mem hs', clampTime_of_mem hs', Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  obtain ⟨hZ, hU⟩ := LinearBSDEJ.energy_eq_zero_of_affine hV 𝒲 hT hξ hL hφ
  have hYa := LinearBSDEJ.ae_forall_eq_integral_of_affine hV 𝒲 hℱ0 hnull hT hξ hL hφ
  refine ⟨fun c => ?_, fun c => ?_⟩
  · -- the integrands
    have hZ1 := ae_ae_swap_of_ae_prod (ae_all_iff.2 fun j =>
      ae_eq_zero_of_energy_eq_zero ((hV c).Z_meas j) (hZ c j))
    have hU1 := ae_ae_swap_of_ae_prod
      (ae_ae_eq_zero_of_markedEnergy_eq_zero (hV c).U_meas (hU c))
    filter_upwards [ae_restrict_mem measurableSet_Icc, hZ1, hU1, hs.jump_rep] with s hs' hZs hUs
      hrep
    filter_upwards [hZs, hUs, hrep] with ω hZω hUω hrepω
    refine ⟨fun j => ?_, ?_⟩
    · have h := sub_eq_zero.1 (hZω j)
      rwa [clampTime_of_mem hs', diffusionProc_of_mem (P := P) hs'] at h
    · filter_upwards [hUω, hrepω] with e he hre
      rw [clampTime_of_mem hs', jumpProc_of_mem hs'] at he
      have hγ : γ c s ω e = h₀ e c :=
        congrArg (fun v : EuclideanSpace ℝ (Fin n) => v c) hre
      rw [← hγ]
      exact sub_eq_zero.1 he
  · -- the backward state
    have hYi : ∀ t ∈ Set.Icc (0 : ℝ) T, Integrable (Y c t) P := fun t ht =>
      ((hs.linearBSDEJ c).memLp_of_mem_Icc 𝒲 hℱ0 hnull hT ht).integrable one_le_two
    have hXi : ∀ t ∈ Set.Icc (0 : ℝ) T, Integrable (X c t) P := fun t ht =>
      (((hs.linearFSDEJ c).linearBSDEJ hT.le).memLp_of_mem_Icc 𝒲 hℱ0 hnull hT ht).integrable
        one_le_two
    filter_upwards [hYa c] with ω hω t ht
    have h := hω t ht
    rw [clampTime_of_mem ht, integral_sub (hYi t ht) ((hXi t ht).const_mul _),
      integral_const_mul] at h
    exact h

/-- **The value mean of a solution of the inventory benchmark.** Let `π` solve
`π' = 2(κ + ā) π + π² / R − Q̄` on `[0, T]` with `π(T) = Q̄_T`, and let `(X, Y, Z, U)` solve the
inventory benchmark over a filtration whose null sets lie in its time-`0` field, whose
right-continuation is constant before `0` and which admits a cross witness, for `T > 0`. Then
`𝔼 Y_{k,t} = π(t) 𝔼 X_{k,t}` for every `t ∈ [0, T]`. -/
theorem Solves.inventory_mean
    (hs : Solves D ℱ hℱW hℱN T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) ξ₀ X Y Z U γ)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    {π : ℝ → ℝ} (hπT : π T = QbarT)
    (hπ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt π (2 * (κ + abar) * π t + π t ^ 2 / R - Qbar) (Set.Icc 0 T) t)
    (c : Fin n) : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ ω, Y c t ω ∂P = π t * ∫ ω, X c t ω ∂P := by
  have hπc : ContinuousOn π (Set.Icc 0 T) := fun t ht => (hπ t ht).continuousWithinAt
  have hd : ContinuousOn (fun t => 2 * (κ + abar) * π t + π t ^ 2 / R - Qbar) (Set.Icc 0 T) :=
    ((continuousOn_const.mul hπc).add ((hπc.pow 2).div_const R)).sub continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hπc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM T ⟨hT.le, le_rfl⟩)
  have hW := Solves.inventory_sub_mul hs hT.le hπ hd c
  have hTm : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hYi : ∀ t ∈ Set.Icc (0 : ℝ) T, Integrable (Y c t) P := fun t ht =>
    ((hs.linearBSDEJ c).memLp_of_mem_Icc 𝒲 hℱ0 hnull hT ht).integrable one_le_two
  have hXm : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, MemLp (X i t) 2 P := fun i t ht =>
    ((hs.linearFSDEJ i).linearBSDEJ hT.le).memLp_of_mem_Icc 𝒲 hℱ0 hnull hT ht
  have hXi : ∀ t ∈ Set.Icc (0 : ℝ) T, Integrable (X c t) P := fun t ht =>
    (hXm c t ht).integrable one_le_two
  -- the mean drift is integrable on the horizon
  have hL := Brownian.Ito.memLp_of_energy_ne_top hW.φ_meas hW.φ_sq
  unfold Brownian.Ito.energyMeasure at hL
  have hG := (hL.integrable one_le_two).integral_prod_right
  have hK : 0 ≤ |κ + abar| + M / |R| := by positivity
  refine fun t ht => sub_eq_zero.1 (eq_zero_of_eq_setIntegral_Icc hK hG
    (W := fun t => ∫ ω, Y c t ω ∂P - π t * ∫ ω, X c t ω ∂P) ?_ ?_ t ht)
  · -- `𝔼 (Y − π X)_t = ∫_t^T 𝔼 φ`, the terminal mean vanishing
    intro t ht
    have h := hW.integral_eq ht
    rw [clampTime_of_mem ht, integral_sub (hYi t ht) ((hXi t ht).const_mul _),
      integral_const_mul] at h
    have hb := barycentre_lawP2_apply (fun i => hXm i T hTm) c
    have e : (fun ω => terminalVal P T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) X c ω
        - π T * X c T ω) = fun ω => (QT - QbarT) * X c T ω + (QbarT - QT) * barycentre
          (lawP2 P fun ω => (WithLp.toLp 2 fun i => X i T ω : EuclideanSpace ℝ (Fin n))) c := by
      funext ω
      simp only [terminalVal, inventoryCoeffs, WithLp.ofLp_add, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hπT]
      ring
    rw [e, integral_add ((hXi T hTm).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hb] at h
    rw [h]
    ring
  · -- `𝔼 φ_s = −(κ + ā + π(s) / R) (𝔼 Y_s − π(s) 𝔼 X_s)` at almost every time
    filter_upwards [ae_restrict_mem measurableSet_Icc, hs.ae_memLp_tupleAt 𝒲 hℱ0 hnull hT]
      with s hs' htup
    simp only [Set.indicator_of_mem hs']
    have hi : Integrable (fun ω => -(κ + π s / R) * Y c s ω
        + (2 * (κ + abar) * π s + π s ^ 2 / R - Qbar + Q - κ * π s) * X c s ω) P :=
      ((hYi s hs').const_mul _).add ((hXi s hs').const_mul _)
    rw [integral_add hi (integrable_const _),
      integral_add ((hYi s hs').const_mul _) ((hXi s hs').const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      snd_fst_tupleMean_lawP2_tupleAt_apply htup, fst_tupleMean_lawP2_tupleAt_apply htup]
    have e : -(κ + π s / R) * ∫ ω, Y c s ω ∂P
        + (2 * (κ + abar) * π s + π s ^ 2 / R - Qbar + Q - κ * π s) * ∫ ω, X c s ω ∂P
        + (-abar * ∫ ω, Y c s ω ∂P + (Qbar - Q - abar * π s) * ∫ ω, X c s ω ∂P)
        = -(κ + abar + π s / R) * (∫ ω, Y c s ω ∂P - π s * ∫ ω, X c s ω ∂P) := by
      ring
    rw [e, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |κ + abar + π s / R| ≤ |κ + abar| + |π s / R| := abs_add_le _ _
      _ ≤ |κ + abar| + M / |R| := by
        rw [abs_div]
        gcongr
        exact hM s hs'

/-- **The continuous reference of the inventory benchmark**, in the class `𝒮`. Let `p` and `π`
solve, on `[0, T]`, the Riccati equations `p' = 2κ p + p² / R − Q`, `p(T) = Q_T` and
`π' = 2(κ + ā) π + π² / R − Q̄`, `π(T) = Q̄_T`, and let `(X, Y, Z, U)` be a solution of the
inventory benchmark in `𝒮` over a filtration whose null sets lie in its time-`0` field, whose
right-continuation is constant before `0` and which admits a cross witness, for `T > 0`. With
`m_t = 𝔼 X_t`, almost surely `Y_t = p(t) (X_t − m_t) + π(t) m_t` for every `t ∈ [0, T]`, and at
almost every time, almost surely, `Z_t = p(t) σ₀` and `U_t = p(t) h₀`, coordinatewise. -/
theorem SolutionS.inventory_reference
    (hsol : SolutionS D ℱ hℱW hℱN T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) ξ₀ X Y Z U
      γ)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    {p π : ℝ → ℝ} (hpT : p T = QT)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt p (2 * κ * p t + p t ^ 2 / R - Q) (Set.Icc 0 T) t)
    (hπT : π T = QbarT)
    (hπ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt π (2 * (κ + abar) * π t + π t ^ 2 / R - Qbar) (Set.Icc 0 T) t) :
    (∀ c, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Y c t ω = p t * (X c t ω - ∫ ω', X c t ω' ∂P) + π t * ∫ ω', X c t ω' ∂P)
    ∧ ∀ c, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
      (∀ j, Z c s ω j = p s * σ₀ (c, j)) ∧ ∀ᵐ e ∂ν, U c s ω e = p s * h₀ e c := by
  obtain ⟨X', Y', hXe, hYe, hs⟩ := hsol.toPaperWeakSolution.exists_solves hT
  obtain ⟨hZU, hY⟩ := Solves.inventory_feedback hs 𝒲 hℱ0 hnull hT hpT hp
  have hm := Solves.inventory_mean hs 𝒲 hℱ0 hnull hT hπT hπ
  refine ⟨fun c => ?_, hZU⟩
  filter_upwards [hY c] with ω hω t ht
  have h1 := hω t ht
  have h2 := hm c t ht
  rw [hXe c t ht, hYe c t ht] at h1 h2
  linear_combination h1 + h2

/-- **The continuous reference of the inventory benchmark over the initially enlarged
filtration.** With `p`, `π` solving the Riccati equations of `SolutionS.inventory_reference` on
`[0, T]` and `(X, Y, Z, U)` a solution of the inventory benchmark in `𝒮` over
`enlJoint 𝒢₀ D h𝒢₀`, for `T > 0`: almost surely `Y_t = p(t) (X_t − m_t) + π(t) m_t` for every
`t ∈ [0, T]`, with `m_t = 𝔼 X_t`, and at almost every time, almost surely, `Z_t = p(t) σ₀` and
`U_t = p(t) h₀`, coordinatewise. -/
theorem SolutionSEnl.inventory_reference {h𝒢₀ : 𝒢₀ ≤ mΩ}
    {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}
    (hsol : SolutionSEnl D h𝒢₀ hind₀ T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) ξ₀ X Y
      Z U γ) (hT : 0 < T) {p π : ℝ → ℝ} (hpT : p T = QT)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt p (2 * κ * p t + p t ^ 2 / R - Q) (Set.Icc 0 T) t)
    (hπT : π T = QbarT)
    (hπ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt π (2 * (κ + abar) * π t + π t ^ 2 / R - Qbar) (Set.Icc 0 T) t) :
    (∀ c, ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Y c t ω = p t * (X c t ω - ∫ ω', X c t ω' ∂P) + π t * ∫ ω', X c t ω' ∂P)
    ∧ ∀ c, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ᵐ ω ∂P,
      (∀ j, Z c s ω j = p s * σ₀ (c, j)) ∧ ∀ᵐ e ∂ν, U c s ω e = p s * h₀ e c :=
  SolutionS.inventory_reference hsol (crossWitnessEnl D h𝒢₀ hind₀) (hF0_enlJoint D h𝒢₀)
    (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT hpT hp hπT hπ

end Solution

end APosteriori
