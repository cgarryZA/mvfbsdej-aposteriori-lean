/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.ChainResidual

/-!
# The estimator of the zero candidate

The estimator of the candidate with zero states, integrands and martingales is bounded by
`E|ξ₀|² + (1 + 2 T + 3 T²) K₀` when the coefficients have squared norms at most `K₀` at the origin,
on every grid. The discrete error against the exact solution controls its node energies.

## Main definitions

* `zeroCand` — the zero candidate.

## Main statements

* `Epi_zeroCand_le` — the bound of the estimator.
* `HVecCand.sum_integral_X_sub_sq_le_Dpi` and its analogues — the terms of the discrete error.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module MVFBSDEJ.Law MVFBSDEJ.WellPosedness
open scoped ENNReal

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.System

section Terms

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {N n m : ℕ} {𝒟 : HGridDrivers P N H} (Θ Θ' : HVecCand 𝒟 n m)

theorem HVecCand.dpi_terms_nonneg :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P) ∧
    0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P) ∧
    (∀ i, 0 ≤ 𝒟.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P) ∧
    0 ≤ ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P :=
  ⟨Finset.le_sup'_of_le _ (Finset.mem_univ 0)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _),
    Finset.le_sup'_of_le _ (Finset.mem_univ 0)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _),
    fun _ => mul_nonneg 𝒟.τ_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      sq_nonneg _),
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _⟩

/-- `E|δX_k|² ≤ Dπ`. -/
theorem HVecCand.sum_integral_X_sub_sq_le_Dpi (k : Fin (N + 1)) :
    ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P ≤ Θ.Dpi Θ' := by
  obtain ⟨h1, h2, h3, h4⟩ := HVecCand.dpi_terms_nonneg Θ Θ'
  have h := Finset.le_sup' (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P) (Finset.mem_univ k)
  have h5 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h3 i
  unfold HVecCand.Dpi
  linarith

/-- `E|δY_k|² ≤ Dπ`. -/
theorem HVecCand.sum_integral_Y_sub_sq_le_Dpi (k : Fin (N + 1)) :
    ∑ a, ∫ ω, (Θ.Y a k ω - Θ'.Y a k ω) ^ 2 ∂P ≤ Θ.Dpi Θ' := by
  obtain ⟨h1, h2, h3, h4⟩ := HVecCand.dpi_terms_nonneg Θ Θ'
  have h := Finset.le_sup' (fun k => ∑ a, ∫ ω, (Θ.Y a k ω - Θ'.Y a k ω) ^ 2 ∂P) (Finset.mem_univ k)
  have h5 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h3 i
  unfold HVecCand.Dpi
  linarith

/-- `τ E‖δZ_i‖² ≤ Dπ`. -/
theorem HVecCand.mul_sum_integral_Z_sub_sq_le_Dpi (i : Fin N) :
    𝒟.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P ≤ Θ.Dpi Θ' := by
  obtain ⟨h1, h2, h3, h4⟩ := HVecCand.dpi_terms_nonneg Θ Θ'
  have h5 := Finset.single_le_sum (fun i _ => h3 i) (Finset.mem_univ i)
  unfold HVecCand.Dpi
  linarith

/-- `E|δM_N|² ≤ Dπ`. -/
theorem HVecCand.sum_integral_M_sub_sq_le_Dpi :
    ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P ≤ Θ.Dpi Θ' := by
  obtain ⟨h1, h2, h3, h4⟩ := HVecCand.dpi_terms_nonneg Θ Θ'
  have h5 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h3 i
  unfold HVecCand.Dpi
  linarith

/-- The zero candidate. -/
def zeroCand (𝒟 : HGridDrivers P N H) (n m : ℕ) : HVecCand 𝒟 n m where
  X _ _ _ := 0
  Y _ _ _ := 0
  Z _ _ _ := 0
  M _ _ _ := 0
  memLp_X _ _ := MemLp.zero
  adapted_X _ _ := stronglyMeasurable_const
  memLp_Y _ _ := MemLp.zero
  adapted_Y _ _ := stronglyMeasurable_const
  memLp_Z _ _ := MemLp.zero
  adapted_Z _ _ := stronglyMeasurable_const
  memLp_M _ _ := MemLp.zero
  adapted_M _ _ := stronglyMeasurable_const
  M_zero _ := ae_of_all _ fun _ => rfl
  M_mart _ _ := by
    simp only [sub_self]
    rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, condExp_zero]
  M_orth _ _ _ := by rw [sub_self, inner_zero_right]

/-- The energy of a sum of increments of constant integrands. -/
theorem integral_cum_incr_const_sq [IsProbabilityMeasure P] [CompleteSpace H] (h : Fin N → H)
    (i : Fin (N + 1)) :
    MemLp (fun ω => cum (fun j => 𝒟.incr j (fun _ => h j) ω) i) 2 P ∧
    ∫ ω, (cum (fun j => 𝒟.incr j (fun _ => h j) ω) i) ^ 2 ∂P
      = cum (fun j => 𝒟.τ * ‖h j‖ ^ 2) i := by
  set U : ∀ j : Fin N, lpMeas H ℝ (𝒟.ℱ j.castSucc) 2 P := fun j =>
    toLpMeas _ (memLp_const (h j)) stronglyMeasurable_const with hU
  have h1 := (𝒟.isNodeMartingaleDifference_I U).norm_cum_sq 𝒟.mono i
  have h2 : ∀ j, ‖(𝒟.step j).I (U j)‖ ^ 2 = 𝒟.τ * ‖h j‖ ^ 2 := fun j => by
    rw [hU, L2IncrementStep.norm_I_toLpMeas_sq]
    simp
  simp only [h2] at h1
  have h3 : (cum (fun j => (𝒟.step j).I (U j)) i : Lp ℝ 2 P)
      =ᵐ[P] fun ω => cum (fun j => 𝒟.incr j (fun _ => h j) ω) i := by
    unfold cum
    have h4 : ∀ᵐ ω ∂P, ∀ j, (𝒟.step j).I (U j) ω = 𝒟.incr j (fun _ => h j) ω :=
      ae_all_iff.2 fun j => by
        rw [𝒟.incr_eq j (memLp_const (h j)) stronglyMeasurable_const]
        exact (𝒟.step j).coeFn_I_ae_eq_incrFun _
    filter_upwards [h4, Lp.coeFn_fun_finsetSum Finset.univ fun j : Fin (i : ℕ) =>
      (𝒟.step ⟨j, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩).I (U _)] with ω h5 h6
    rw [h6]
    exact Finset.sum_congr rfl fun j _ => h5 _
  refine ⟨(Lp.memLp _).ae_eq h3, ?_⟩
  rw [← h1]
  exact (norm_sq_eq_integral_of_coeFn h3).symm

end Terms

section Epi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ} [NeZero N]
  (𝒟 : HGridDrivers P N (LevyL2Integrand d ν)) {C : Coeffs ν n m d} {T K₀ : ℝ}

/-- **The estimator of the zero candidate.** -/
theorem Epi_zeroCand_le (hC : LawFree C) (hNτ : N * 𝒟.τ = T)
    (h0 : ∀ i < N, ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2
      + ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 + ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2
      + ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₀)
    (hg0 : ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀) (ξ₀ : Fin n → Ω → ℝ) :
    (zeroCand 𝒟 n m).Epi C T ξ₀ ≤ ∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂P + (1 + 2 * T + 3 * T ^ 2) * K₀ := by
  have hτ := 𝒟.τ_nonneg
  have hK : 0 ≤ K₀ := (sq_nonneg _).trans hg0
  have hns : ∀ i ω, (zeroCand 𝒟 n m).toTuple.nodeState i ω = 0 := fun i ω => by
    have e : (zeroCand 𝒟 n m).toTuple.zuAt i ω = 0 := by
      unfold HVecTuple.zuAt
      exact map_zero (integrandCoordEquiv ν (Fin m) (Fin d)).symm
    rw [HVecTuple.nodeState, e]
    rfl
  set t := fun i : Fin N => gridPt T N i
  have eB : ∀ i a ω, (zeroCand 𝒟 n m).toTuple.evalB C T i a ω = C.b (t i) 0 (P2.dirac 0) a :=
    fun i a ω => by rw [HVecTuple.evalB, hns, hC.b _ _ _ (P2.dirac 0)]
  have eF : ∀ i a ω, (zeroCand 𝒟 n m).toTuple.evalF C T i a ω = C.f (t i) 0 (P2.dirac 0) a :=
    fun i a ω => by rw [HVecTuple.evalF, hns, hC.f _ _ _ (P2.dirac 0)]
  set s := fun i : Fin N => (toLp 2 (C.σ (t i) 0 (P2.dirac 0), C.h (t i) 0 (P2.dirac 0)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν)) with hs
  have eS : ∀ i a, (zeroCand 𝒟 n m).toTuple.evalS C T i a
      = fun _ => integrandCoordEquiv ν (Fin n) (Fin d) (s i) a := fun i a => by
    funext ω
    rw [HVecTuple.evalS, hns, hC.σ _ _ _ (P2.dirac 0), hC.h _ _ _ (P2.dirac 0)]
  have hsn : ∀ i, ‖s i‖ ^ 2 ≤ K₀ := fun i => by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have := h0 i i.isLt
    change ‖C.σ (t i) 0 (P2.dirac 0)‖ ^ 2 + ‖C.h (t i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₀
    linarith [sq_nonneg ‖C.b (t i) 0 (P2.dirac 0)‖, sq_nonneg ‖C.f (t i) 0 (P2.dirac 0)‖]
  have hbn : ∀ i : Fin N, ‖C.b (t i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₀ := fun i => by
    have := h0 i i.isLt
    linarith [sq_nonneg ‖C.σ (t i) 0 (P2.dirac 0)‖, sq_nonneg ‖C.f (t i) 0 (P2.dirac 0)‖,
      sq_nonneg ‖C.h (t i) 0 (P2.dirac 0)‖]
  have hfn : ∀ i : Fin N, ‖C.f (t i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₀ := fun i => by
    have := h0 i i.isLt
    linarith [sq_nonneg ‖C.σ (t i) 0 (P2.dirac 0)‖, sq_nonneg ‖C.b (t i) 0 (P2.dirac 0)‖,
      sq_nonneg ‖C.h (t i) 0 (P2.dirac 0)‖]
  -- the sums of the drifts
  have hsum : ∀ {q : ℕ} (F : Fin N → EuclideanSpace ℝ (Fin q)) (i : Fin (N + 1)),
      (∀ j, ‖F j‖ ^ 2 ≤ K₀) → ∑ a, (cum (fun j => 𝒟.τ * F j a) i) ^ 2 ≤ T ^ 2 * K₀ := by
    intro q F i hF
    have e : ∀ a, cum (fun j => 𝒟.τ * F j a) i = (cum (fun j => 𝒟.τ • F j) i) a := fun a => by
      simp only [cum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [e]
    rw [← EuclideanSpace.real_norm_sq_eq]
    refine (norm_cum_sq_le_card_mul _ i).trans ?_
    have h1 : cum (fun j => ‖𝒟.τ • F j‖ ^ 2) i ≤ N * (𝒟.τ ^ 2 * K₀) := by
      refine (cum_le_sum (fun j => sq_nonneg _) i).trans ((Finset.sum_le_sum (g := fun _ =>
        𝒟.τ ^ 2 * K₀) fun j _ => ?_).trans (by simp))
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left (hF j) (sq_nonneg _)
    have h2 : ((i : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.le_of_lt_succ i.isLt)
    calc _ ≤ (N : ℝ) * (N * (𝒟.τ ^ 2 * K₀)) :=
          mul_le_mul h2 h1 (cum_nonneg (fun j => sq_nonneg _) i) (Nat.cast_nonneg _)
      _ = T ^ 2 * K₀ := by rw [← hNτ]; ring
  have h1 : ∀ i, ∑ a, ∫ ω, (zeroCand 𝒟 n m).resX C T i a ω ^ 2 ∂P ≤ 2 * (T ^ 2 + T) * K₀ := by
    intro i
    have h3 := fun a : Fin n => integral_cum_incr_const_sq (𝒟 := 𝒟)
      (fun j => integrandCoordEquiv ν (Fin n) (Fin d) (s j) a) i.succ
    have h4 : ∀ a, ∫ ω, (zeroCand 𝒟 n m).resX C T i a ω ^ 2 ∂P
        ≤ 2 * (cum (fun j => 𝒟.τ * C.b (t j) 0 (P2.dirac 0) a) i.succ) ^ 2
          + 2 * cum (fun j => 𝒟.τ * ‖integrandCoordEquiv ν (Fin n) (Fin d) (s j) a‖ ^ 2)
            i.succ := by
      intro a
      set A := cum (fun j => 𝒟.τ * C.b (t j) 0 (P2.dirac 0) a) i.succ
      set V := fun ω => cum (fun j => 𝒟.incr j
        (fun _ => integrandCoordEquiv ν (Fin n) (Fin d) (s j) a) ω) i.succ
      have e : ∀ ω, (zeroCand 𝒟 n m).resX C T i a ω = -(A + V ω) := fun ω => by
        rw [HVecCand.resX]
        simp only [eB, eS]
        rw [cum_add]
        change (0 : ℝ) - 0 - (A + V ω) = _
        ring
      have hV : MemLp V 2 P := (h3 a).1
      simp only [e]
      rw [← (h3 a).2]
      have h5 : ∫ ω, (-(A + V ω)) ^ 2 ∂P ≤ ∫ ω, (2 * A ^ 2 + 2 * V ω ^ 2) ∂P := by
        refine integral_mono ((memLp_const A).add hV).neg.integrable_sq
          ((integrable_const _).add (hV.integrable_sq.const_mul 2)) fun ω => ?_
        change (-(A + V ω)) ^ 2 ≤ 2 * A ^ 2 + 2 * V ω ^ 2
        nlinarith [sq_nonneg (A - V ω)]
      rw [integral_add (integrable_const _) (hV.integrable_sq.const_mul 2)] at h5
      simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at h5
      exact h5
    refine (Finset.sum_le_sum fun a _ => h4 a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 := hsum (fun j => C.b (t j) 0 (P2.dirac 0)) i.succ hbn
    have h6 : ∑ a, cum (fun j => 𝒟.τ * ‖integrandCoordEquiv ν (Fin n) (Fin d) (s j) a‖ ^ 2) i.succ
        ≤ T * K₀ := by
      unfold cum
      rw [Finset.sum_comm]
      have h7 : ∀ j : Fin N, ∑ a, 𝒟.τ * ‖integrandCoordEquiv ν (Fin n) (Fin d) (s j) a‖ ^ 2
          ≤ 𝒟.τ * K₀ := fun j => by
        rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left (hsn j) hτ
      refine (Finset.sum_le_sum fun j _ => h7 _).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hNτ, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 i.isLt) (mul_nonneg hτ hK)
    linarith
  have h2 : ∀ i, ∑ a, ∫ ω, (zeroCand 𝒟 n m).resY C T i a ω ^ 2 ∂P ≤ T ^ 2 * K₀ := by
    intro i
    have hz := fun a : Fin m => (integral_cum_incr_const_sq (𝒟 := 𝒟) (fun _ => 0) i.succ)
    have e : ∀ a, ∫ ω, (zeroCand 𝒟 n m).resY C T i a ω ^ 2 ∂P
        = (cum (fun j => 𝒟.τ * C.f (t j) 0 (P2.dirac 0) a) i.succ) ^ 2 := fun a => by
      have h3 : ∀ᵐ ω ∂P, cum (fun j => 𝒟.incr j (fun _ => 0) ω) i.succ = 0 := by
        have h4 : ∫ ω, (cum (fun j => 𝒟.incr j (fun _ => 0) ω) i.succ) ^ 2 ∂P = 0 := by
          rw [(hz a).2]; simp [cum]
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (hz a).1.integrable_sq).1 h4] with ω h5
        exact pow_eq_zero_iff two_ne_zero |>.1 h5
      refine (integral_congr_ae (g := fun _ => (cum (fun j => 𝒟.τ
        * C.f (t j) 0 (P2.dirac 0) a) i.succ) ^ 2) ?_).trans (by simp)
      filter_upwards [h3] with ω h5
      rw [HVecCand.resY]
      simp only [eF]
      rw [cum_sub]
      have h6 : cum (fun j => 𝒟.incr j ((zeroCand 𝒟 n m).Z a j) ω) i.succ = 0 := h5
      rw [h6]
      change ((0 : ℝ) - 0 + (_ - 0) - 0) ^ 2 = _
      ring
    simp only [e]
    exact hsum _ i.succ hfn
  have h3 : ∑ c, ∫ ω, ((zeroCand 𝒟 n m).Y c (Fin.last N) ω
      - (zeroCand 𝒟 n m).toTuple.evalG C c ω) ^ 2 ∂P ≤ K₀ := by
    have e : ∀ c ω, (zeroCand 𝒟 n m).Y c (Fin.last N) ω - (zeroCand 𝒟 n m).toTuple.evalG C c ω
        = -(C.g 0 (P2.dirac 0) c) := fun c ω => by
      rw [HVecTuple.evalG, hC.g _ _ (P2.dirac 0)]
      change (0 : ℝ) - C.g 0 _ c = _
      ring
    simp only [e, neg_sq, integral_const, probReal_univ, one_smul]
    rwa [← EuclideanSpace.real_norm_sq_eq]
  have h4 : ∑ a, ∫ ω, ((zeroCand 𝒟 n m).X a 0 ω - ξ₀ a ω) ^ 2 ∂P = ∑ a, ∫ ω, ξ₀ a ω ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ((0 : ℝ) - ξ₀ a ω) ^ 2 = _
    ring
  unfold HVecCand.Epi
  rw [h4]
  have h5 := Finset.sup'_le Finset.univ_nonempty _ fun i _ => h1 i
  have h6 := Finset.sup'_le Finset.univ_nonempty _ fun i _ => h2 i
  nlinarith

end Epi

end APosteriori.OneStep
