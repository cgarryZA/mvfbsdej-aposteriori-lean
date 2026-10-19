/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppA
import Dissertation.Aposteriori.HVecLinearBaseUnique
import Dissertation.Aposteriori.HVecRiccati
import Dissertation.Aposteriori.HVecCandSub
import Dissertation.Aposteriori.HVecEnlTheorems
import Dissertation.CoupledFBSDEJ.HGridVectorReliabilityUniqueness

/-!
# The linear base case of Appendix A.3(ii) for every coupling matrix

The scheme of the linear generator `C_lin = (−β₁ Gᵀy, −β₁ Gᵀz, −β₁ Gᵀu, β₂ Gx, Gx)`, `β₁, β₂ ≥ 0`,
has at most one solution for a given source and initial value, for every `G`, without a rank
condition. The difference of two solutions solves the scheme with zero source and zero initial
value. Along it the backward state is decoupled by the matrix Riccati iterates, `Yᵢ = Pᵢ Xᵢ`:
taking conditional expectations of the two Euler relations gives
`(I + β₁τ P_{i+1} Gᵀ) Yᵢ = (P_{i+1} + β₂τ G) Xᵢ` with an invertible left factor. The martingale
parts then give `Iᵢ((I + β₁ P_{i+1} Gᵀ) Zᵢ) + ΔMᵢ = 0` with `ΔMᵢ` orthogonal to the increments,
so `ΔMᵢ = 0` and, `I + β₁ P_{i+1} Gᵀ` being invertible, `Zᵢ = 0`; the forward relation then
propagates `X₀ = 0` to every node. With the existence and the bound of the Riccati construction
this is Appendix A.3(ii).

## Main statements

* `Dissertation.Acceptance.B.riccati_solve` — solving the Riccati step for the backward state.
* `Dissertation.Acceptance.B.isUnit_one_add_smul_riccatiMat` — `I + c Pᵢ Gᵀ` is invertible for
  `c ≥ 0`.
* `Dissertation.Acceptance.B.eq_zero_of_incrFun_add_eq_zero` — an increment and an orthogonal
  variable with zero sum both vanish.
* `Dissertation.Acceptance.B.bwd_eq_riccati` — the Riccati decoupling `Yᵢ = Pᵢ Xᵢ`.
* `Dissertation.Acceptance.B.eq_zero_of_solves_zero` — uniqueness for the linear scheme.
* `Dissertation.Acceptance.B.app_wp_linear_base` — Appendix A.3(ii).
-/

open MeasureTheory ProbabilityTheory Filter Matrix

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.CoupledFBSDEJ Dissertation.Aposteriori Dissertation.OneStep

/-- From `y − τβ₂ G x = P' (x − τβ₁ Gᵀ y)` and the invertibility of `I + β₁τ P' Gᵀ`,
`y = (I + β₁τ P' Gᵀ)⁻¹ (P' + β₂τ G) x`. -/
theorem riccati_solve {n m : ℕ} (G P' : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ τ : ℝ)
    (hB : IsUnit (1 + (β₁ * τ) • (P' * Gᵀ))) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (h : ∀ c, y c - τ * β₂ * ∑ a, G c a * x a
      = ∑ a, P' c a * (x a - τ * β₁ * ∑ c', G c' a * y c')) :
    y = ((1 + (β₁ * τ) • (P' * Gᵀ))⁻¹ * (P' + (β₂ * τ) • G)) *ᵥ x := by
  have hB' : (1 + (β₁ * τ) • (P' * Gᵀ)) *ᵥ y = (P' + (β₂ * τ) • G) *ᵥ x := by
    ext c
    have hc := h c
    have e2 : ∑ a, P' c a * (x a - τ * β₁ * ∑ c', G c' a * y c')
        = ∑ a, P' c a * x a - τ * β₁ * ∑ a, P' c a * ∑ c', G c' a * y c' := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    rw [e2] at hc
    linarith
  have hdet : IsUnit (1 + (β₁ * τ) • (P' * Gᵀ)).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  rw [← Matrix.mulVec_mulVec, ← hB', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- `I + c Pᵢ Gᵀ` is invertible for every `c ≥ 0`, with `Pᵢ` the matrix Riccati iterates. -/
theorem isUnit_one_add_smul_riccatiMat {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ}
    (D : HGridDrivers μ N H) {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ c : ℝ} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) (hc : 0 ≤ c) (i : Fin (N + 1)) :
    IsUnit (1 + c • (riccatiMat G β₁ β₂ D.τ N i * Gᵀ)) := by
  obtain ⟨E⟩ := exists_eigenData G
  set a : Fin m → ℝ := fun k => 1 + c * (HLinearBase.P D (β₁ * E.lam k) β₂ i * E.lam k)
  have ha : ∀ k, a k ≠ 0 := fun k => by
    have := mul_nonneg hc (mul_nonneg
      (HLinearBase.P_nonneg D (mul_nonneg hβ₁ (E.lam_nonneg k)) hβ₂ i) (E.lam_nonneg k))
    exact (by simp only [a]; linarith : (0 : ℝ) < a k).ne'
  rw [HLinearBase.riccatiMat_eq D E hβ₁ hβ₂, E.conj_mul_transpose, E.one_add_smul_conj]
  haveI := invertibleOfLeftInverse _ _ (E.conj_inv_mul a ha)
  exact isUnit_of_invertible _

/-- A family killed by an invertible matrix vanishes: `∑_{c'} B_{cc'} v_{c'} = 0` for every `c`
gives `v = 0`. -/
theorem eq_zero_of_isUnit_sum_smul {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : Matrix (Fin m) (Fin m) ℝ) (hB : IsUnit B) (v : Fin m → V)
    (h : ∀ c, ∑ c', B c c' • v c' = 0) : v = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
  funext c''
  have key : ∑ c, B⁻¹ c'' c • ∑ c', B c c' • v c' = v c'' := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul B hdet,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  rw [← key]
  simp [h]

section Increments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m m' : MeasurableSpace Ω} {τ : ℝ}
  (S : L2IncrementStep μ H m m' τ)

/-- The representative of the increment of `U − ∑ₐ wₐ Vₐ`. -/
theorem incrFun_sub_sum {k : ℕ} (U : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) (w : Fin k → ℝ)
    (V : Fin k → @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) :
    S.incrFun (U - ∑ a, w a • V a) =ᵐ[μ]
      fun ω => S.incrFun U ω - ∑ a, w a * S.incrFun (V a) ω := by
  have hI : S.I (U - ∑ a, w a • V a) = S.I U - ∑ a, w a • S.I (V a) := by
    rw [map_sub, map_sum]
    simp only [map_smul]
  have hsm : ∀ a, ⇑(w a • S.I (V a)) =ᵐ[μ] fun ω => w a * S.incrFun (V a) ω := fun a => by
    filter_upwards [Lp.coeFn_smul (w a) (S.I (V a)), S.coeFn_I_ae_eq_incrFun (V a)]
      with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [(S.coeFn_I_ae_eq_incrFun (U - ∑ a, w a • V a)).symm,
    Lp.coeFn_sub (S.I U) (∑ a, w a • S.I (V a)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun a => w a • S.I (V a)), ae_all_iff.mpr hsm,
    S.coeFn_I_ae_eq_incrFun U] with ω e1 e2 e3 e4 e5
  rw [e1, hI, e2, Pi.sub_apply, e3, e5]
  simp only [e4]

/-- An increment and an orthogonal square-integrable variable with zero sum both vanish. -/
theorem eq_zero_of_incrFun_add_eq_zero (hτ : 0 < τ) (W : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ)
    {A : Ω → ℝ}
    (hA : MemLp A 2 μ) (horth : inner ℝ (S.I W) (hA.toLp A) = 0)
    (h : ∀ᵐ ω ∂μ, S.incrFun W ω + A ω = 0) : W = 0 ∧ A =ᵐ[μ] 0 := by
  have hsum : S.I W + hA.toLp A = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [Lp.coeFn_add (S.I W) (hA.toLp A), S.coeFn_I_ae_eq_incrFun W,
      hA.coeFn_toLp, h] with ω e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, e3, e4, Pi.zero_apply]
  have hIW : S.I W = 0 := by
    have hm : hA.toLp A = -S.I W := eq_neg_of_add_eq_zero_right hsum
    have h0 : ‖S.I W‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have := horth
      rw [hm, inner_neg_right, neg_eq_zero] at this
      exact this
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
  refine ⟨?_, ?_⟩
  · have hn := S.norm_I W
    rw [hIW, norm_zero] at hn
    have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg W])
  · rw [hIW, zero_add] at hsum
    have h1 := hA.coeFn_toLp
    rw [hsum] at h1
    exact h1.symm.trans (Lp.coeFn_zero _ _ _)

end Increments

/-- An `lpMeas` element equal almost everywhere to `r ∑_c w_c Z_c` is that combination of the
classes of the `Z_c`. -/
theorem lpMeas_eq_smul_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : MeasurableSpace Ω} {k : ℕ}
    (S : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) (r : ℝ) (w : Fin k → ℝ) (Z : Fin k → Ω → H)
    (hZ : ∀ c, MemLp (Z c) 2 μ) (hZm : ∀ c, StronglyMeasurable[m] (Z c))
    (hS : ((S : Lp H 2 μ) : Ω → H) =ᵐ[μ] fun ω => r • ∑ c, w c • Z c ω) :
    S = r • ∑ c, w c • toLpMeas m (hZ c) (hZm c) := by
  refine Subtype.ext (Lp.ext ?_)
  have hc : ∀ c, ⇑(w c • (toLpMeas m (hZ c) (hZm c) : Lp H 2 μ)) =ᵐ[μ] fun ω => w c • Z c ω :=
    fun c => by
      filter_upwards [Lp.coeFn_smul (w c) (toLpMeas m (hZ c) (hZm c) : Lp H 2 μ),
        (hZ c).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, coe_toLpMeas, h2]
  have e : ((r • ∑ c, w c • toLpMeas m (hZ c) (hZm c) : @lpMeas Ω H ℝ _ _ _ m mΩ 2 μ) : Lp H 2 μ)
      = r • ∑ c, w c • (toLpMeas m (hZ c) (hZm c) : Lp H 2 μ) := by
    simp
  rw [e]
  filter_upwards [hS, Lp.coeFn_smul r (∑ c, w c • (toLpMeas m (hZ c) (hZm c) : Lp H 2 μ)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun c => w c • (toLpMeas m (hZ c) (hZm c) : Lp H 2 μ)),
    ae_all_iff.mpr hc] with ω e1 e2 e3 e4
  rw [e1, e2, Pi.smul_apply, e3]
  simp only [e4]

/-- `Z_c − ∑ₐ P_{ca} (−β₁ ∑_{c'} G_{c'a} Z_{c'}) = ∑_{c'} (I + β₁ P Gᵀ)_{cc'} Z_{c'}`. -/
theorem sub_sum_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (G P : Matrix (Fin m) (Fin n) ℝ) (β₁ : ℝ) (Z : Fin m → V) (c : Fin m) :
    Z c - ∑ a, P c a • (-β₁ • ∑ c', G c' a • Z c')
      = ∑ c', ((1 : Matrix (Fin m) (Fin m) ℝ) + β₁ • (P * Gᵀ)) c c' • Z c' := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, add_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c' _ => ?_
  calc -∑ a, (P c a * (-β₁ * G c' a)) • Z c'
      = ∑ a, (-(P c a * (-β₁ * G c' a))) • Z c' := by
        simp only [neg_smul, Finset.sum_neg_distrib]
    _ = (∑ a, -(P c a * (-β₁ * G c' a))) • Z c' := (Finset.sum_smul ..).symm
    _ = (β₁ * ∑ a, P c a * G c' a) • Z c' := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

section LinearUnique

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The conditional expectation of a real linear combination. -/
theorem condExp_lincomb {k : ℕ} (w : Fin k → ℝ) (f : Fin k → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (m : MeasurableSpace Ω) :
    μ[fun ω => ∑ j, w j * f j ω | m] =ᵐ[μ] fun ω => ∑ j, w j * μ[f j | m] ω := by
  have e : (fun ω => ∑ j, w j * f j ω) = ∑ j, w j • f j := by
    funext ω
    simp [Finset.sum_apply]
  rw [e]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun j _ => (hf j).smul (w j)) m,
    ae_all_iff.mpr fun j => condExp_smul (μ := μ) (w j) (f j) m] with ω h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [h2 j]; rfl

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ T : ℝ} {Θ : HVecTuple D n m}

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The integrand defects of the zero source vanish. -/
theorem zero_γv (a : Fin n) (i : Fin N) :
    ((HVecPert.zero : HVecPert D n m).fwd a).γv i = 0 := by
  refine Subtype.ext ?_
  change MemLp.toLp (0 : Ω → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) MemLp.zero = 0
  exact MemLp.toLp_zero _

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The increments are conditionally centred. -/
theorem condExp_incrFun (i : Fin N) (U) :
    μ[(D.step i).incrFun U | D.ℱ i.castSucc] =ᵐ[μ] 0 :=
  (condExp_congr_ae ((D.step i).coeFn_I_ae_eq_incrFun U).symm).trans
    ((D.step i).condExp_I_eq_zero U (D.le_ambient _))

variable (h : Θ.Solves (linearGenerator G β₁ β₂) T HVecPert.zero)
include h

/-- The forward relation of the linear scheme with zero source. -/
theorem fwd_eq (i : Fin N) (a : Fin n) :
    ∃ S : lpMeas (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) ℝ (D.ℱ i.castSucc) 2 μ,
      ((S : Lp (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) 2 μ) : Ω → _) =ᵐ[μ]
        (fun ω => -β₁ • ∑ c, G c a • (Θ.bwd c).Z i ω) ∧
      (Θ.fwd a).X i.succ =ᵐ[μ] fun ω => (Θ.fwd a).X i.castSucc ω
        - D.τ * β₁ * ∑ c, G c a * (Θ.bwd c).Y i.castSucc ω + (D.step i).incrFun S ω := by
  obtain ⟨S, hS, hX⟩ := h.forward i a
  refine ⟨S, hS.trans (Eventually.of_forall fun ω =>
    HVecTuple.evalS_linearGenerator Θ G β₁ β₂ T i a ω), ?_⟩
  have hγ : ((HVecPert.zero : HVecPert D n m).fwd a).γv i = 0 := zero_γv a i
  have hχ : ((HVecPert.zero : HVecPert D n m).fwd a).χ i = 0 := rfl
  filter_upwards [hX] with ω hω
  rw [hω, hγ, add_zero, HVecTuple.evalB_linearGenerator, hχ, Pi.zero_apply, add_zero]
  ring

/-- The backward relation of the linear scheme with zero source. -/
theorem bwd_eq (i : Fin N) (c : Fin m) :
    (Θ.bwd c).Y i.succ =ᵐ[μ] fun ω => (Θ.bwd c).Y i.castSucc ω
      - D.τ * β₂ * ∑ a, G c a * (Θ.fwd a).X i.castSucc ω + (D.step i).incrFun ((Θ.bwd c).Zv i) ω
      + ((Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω) := by
  have hφ : ((HVecPert.zero : HVecPert D n m).bwd c).φ i = 0 := rfl
  filter_upwards [h.backward i c] with ω hω
  rw [hω, HVecTuple.evalF_linearGenerator, hφ, Pi.zero_apply, sub_zero]
  ring

/-- The forward conditional expectation of the linear scheme with zero source:
`E[X_{a,i+1} | ℱᵢ] = X_{a,i} − τ β₁ (Gᵀ Yᵢ)_a`. -/
theorem fwd_condExp (i : Fin N) (a : Fin n) :
    μ[(Θ.fwd a).X i.succ | D.ℱ i.castSucc] =ᵐ[μ]
      fun ω => (Θ.fwd a).X i.castSucc ω - D.τ * β₁ * ∑ c, G c a * (Θ.bwd c).Y i.castSucc ω := by
  obtain ⟨S, -, hX⟩ := fwd_eq h i a
  set A : Ω → ℝ := fun ω => (Θ.fwd a).X i.castSucc ω
    - D.τ * β₁ * ∑ c, G c a * (Θ.bwd c).Y i.castSucc ω with hA
  have hAm : StronglyMeasurable[D.ℱ i.castSucc] A :=
    ((Θ.fwd a).adapted_X _).sub ((Finset.stronglyMeasurable_fun_sum _ fun c _ =>
      ((Θ.bwd c).adapted_Y _).const_mul (G c a)).const_mul (D.τ * β₁))
  have hAi : Integrable A μ :=
    (((Θ.fwd a).memLp_X _).integrable one_le_two).sub ((integrable_finsetSum _ fun c _ =>
      (((Θ.bwd c).memLp_Y _).integrable one_le_two).const_mul (G c a)).const_mul (D.τ * β₁))
  have hsum : (Θ.fwd a).X i.succ =ᵐ[μ] A + (D.step i).incrFun S := hX
  filter_upwards [condExp_congr_ae (m := D.ℱ i.castSucc) hsum,
    condExp_add hAi (((D.step i).memLp_incrFun S).integrable one_le_two) (D.ℱ i.castSucc),
    condExp_incrFun i S] with ω h1 h2 h3
  rw [h1, h2, Pi.add_apply, condExp_of_stronglyMeasurable (D.le_ambient _) hAm hAi, h3,
    Pi.zero_apply, add_zero]

/-- The backward conditional expectation of the linear scheme with zero source:
`E[Y_{c,i+1} | ℱᵢ] = Y_{c,i} − τ β₂ (G Xᵢ)_c`. -/
theorem bwd_condExp (i : Fin N) (c : Fin m) :
    μ[(Θ.bwd c).Y i.succ | D.ℱ i.castSucc] =ᵐ[μ]
      fun ω => (Θ.bwd c).Y i.castSucc ω - D.τ * β₂ * ∑ a, G c a * (Θ.fwd a).X i.castSucc ω := by
  set A : Ω → ℝ := fun ω => (Θ.bwd c).Y i.castSucc ω
    - D.τ * β₂ * ∑ a, G c a * (Θ.fwd a).X i.castSucc ω with hA
  have hAm : StronglyMeasurable[D.ℱ i.castSucc] A :=
    ((Θ.bwd c).adapted_Y _).sub ((Finset.stronglyMeasurable_fun_sum _ fun a _ =>
      ((Θ.fwd a).adapted_X _).const_mul (G c a)).const_mul (D.τ * β₂))
  have hAi : Integrable A μ :=
    (((Θ.bwd c).memLp_Y _).integrable one_le_two).sub ((integrable_finsetSum _ fun a _ =>
      (((Θ.fwd a).memLp_X _).integrable one_le_two).const_mul (G c a)).const_mul (D.τ * β₂))
  have hIi := ((D.step i).memLp_incrFun ((Θ.bwd c).Zv i)).integrable one_le_two
  have hMi : Integrable (fun ω => (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω) μ :=
    (((Θ.bwd c).memLp_M _).integrable one_le_two).sub
      (((Θ.bwd c).memLp_M _).integrable one_le_two)
  have hsum : (Θ.bwd c).Y i.succ =ᵐ[μ] A + (D.step i).incrFun ((Θ.bwd c).Zv i)
      + fun ω => (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω := bwd_eq h i c
  filter_upwards [condExp_congr_ae (m := D.ℱ i.castSucc) hsum,
    condExp_add (hAi.add hIi) hMi (D.ℱ i.castSucc), condExp_add hAi hIi (D.ℱ i.castSucc),
    condExp_incrFun i ((Θ.bwd c).Zv i), (Θ.bwd c).M_mart i] with ω h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.add_apply,
    condExp_of_stronglyMeasurable (D.le_ambient _) hAm hAi, h4, h5]
  simp

/-- **The Riccati decoupling of the linear scheme with zero source**: `Yᵢ = Pᵢ Xᵢ` almost
surely at every node, with `Pᵢ` the matrix Riccati iterates. -/
theorem bwd_eq_riccati (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin (N + 1)) (c : Fin m) :
    (Θ.bwd c).Y i =ᵐ[μ] fun ω => ∑ a, riccatiMat G β₁ β₂ D.τ N i c a * (Θ.fwd a).X i ω := by
  induction i using Fin.reverseInduction generalizing c with
  | last =>
    have hζ : ((HVecPert.zero : HVecPert D n m).bwd c).ζ = 0 := rfl
    filter_upwards [h.terminal c] with ω hω
    rw [hω, HVecTuple.evalG_linearGenerator, riccatiMat_last, hζ, Pi.zero_apply, add_zero]
  | cast i ih =>
    set P' := riccatiMat G β₁ β₂ D.τ N i.succ with hP'
    have e1 : ∀ c, μ[(Θ.bwd c).Y i.succ | D.ℱ i.castSucc] =ᵐ[μ] fun ω => ∑ a, P' c a *
        ((Θ.fwd a).X i.castSucc ω - D.τ * β₁ * ∑ c', G c' a * (Θ.bwd c').Y i.castSucc ω) :=
      fun c => by
        refine (condExp_congr_ae (ih c)).trans ((condExp_lincomb (fun a => P' c a)
          (fun a => (Θ.fwd a).X i.succ) (fun a => ((Θ.fwd a).memLp_X _).integrable one_le_two)
          _).trans ?_)
        filter_upwards [ae_all_iff.mpr fun a => fwd_condExp h i a] with ω hω
        exact Finset.sum_congr rfl fun a _ => by rw [hω a]
    have hall : ∀ᵐ ω ∂μ, (fun c => (Θ.bwd c).Y i.castSucc ω)
        = riccatiMat G β₁ β₂ D.τ N i.castSucc *ᵥ fun a => (Θ.fwd a).X i.castSucc ω := by
      filter_upwards [ae_all_iff.mpr e1, ae_all_iff.mpr fun c => bwd_condExp h i c]
        with ω h1 h2
      rw [riccatiMat_castSucc]
      exact riccati_solve G P' β₁ β₂ D.τ (HLinearBase.isUnit_one_add_riccatiMat D hβ₁ hβ₂ i.succ)
        _ _ fun c => (h2 c).symm.trans (h1 c)
    filter_upwards [hall] with ω hω
    have := congrFun hω c
    simpa [Matrix.mulVec, dotProduct] using this

/-- **The integrands and the martingale increments of the linear scheme with zero source
vanish**. -/
theorem Zv_dM_eq_zero (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (i : Fin N) :
    (∀ c, (Θ.bwd c).Zv i = 0)
      ∧ ∀ c, (fun ω => (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω) =ᵐ[μ] 0 := by
  choose S hS hX using fun a => fwd_eq h i a
  have hfm : ∀ a, ∀ᵐ ω ∂μ, (Θ.fwd a).X i.succ ω
      - μ[(Θ.fwd a).X i.succ | D.ℱ i.castSucc] ω = (D.step i).incrFun (S a) ω := fun a => by
    filter_upwards [hX a, fwd_condExp h i a] with ω h1 h2
    rw [h1, h2]
    ring
  have hbm : ∀ c, ∀ᵐ ω ∂μ, (D.step i).incrFun ((Θ.bwd c).Zv i) ω
      + ((Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω)
      = ∑ a, riccatiMat G β₁ β₂ D.τ N i.succ c a * (D.step i).incrFun (S a) ω := fun c => by
    have hY := bwd_eq_riccati h hβ₁ hβ₂ i.succ c
    have hc := (condExp_congr_ae (m := D.ℱ i.castSucc) hY).trans (condExp_lincomb
      (fun a => riccatiMat G β₁ β₂ D.τ N i.succ c a) (fun a => (Θ.fwd a).X i.succ)
      (fun a => ((Θ.fwd a).memLp_X _).integrable one_le_two) _)
    filter_upwards [hY, hc, ae_all_iff.mpr hfm, bwd_eq h i c, bwd_condExp h i c]
      with ω h1 h2 h3 h4 h5
    have e : (D.step i).incrFun ((Θ.bwd c).Zv i) ω
        + ((Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω)
        = (Θ.bwd c).Y i.succ ω - μ[(Θ.bwd c).Y i.succ | D.ℱ i.castSucc] ω := by
      rw [h4, h5]
      ring
    rw [e, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_sub, h3 a]
  have hW : ∀ c, (Θ.bwd c).Zv i - ∑ a, riccatiMat G β₁ β₂ D.τ N i.succ c a • S a = 0
      ∧ (fun ω => (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω) =ᵐ[μ] 0 := fun c => by
    have hMd : MemLp (fun ω => (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω) 2 μ :=
      ((Θ.bwd c).memLp_M _).sub ((Θ.bwd c).memLp_M _)
    have hsub : hMd.toLp _ = ((Θ.bwd c).memLp_M i.succ).toLp _
        - ((Θ.bwd c).memLp_M i.castSucc).toLp _ := MemLp.toLp_sub _ _
    refine eq_zero_of_incrFun_add_eq_zero (D.step i) D.τ_pos _ hMd ?_ ?_
    · rw [hsub]
      exact (Θ.bwd c).M_orth i _
    · filter_upwards [incrFun_sub_sum (D.step i) ((Θ.bwd c).Zv i)
        (fun a => riccatiMat G β₁ β₂ D.τ N i.succ c a) S, hbm c] with ω e1 e2
      rw [e1]
      linarith
  have hSa : ∀ a, S a = -β₁ • ∑ c', G c' a • (Θ.bwd c').Zv i := fun a =>
    lpMeas_eq_smul_sum (S a) (-β₁) (fun c' => G c' a) (fun c' => (Θ.bwd c').Z i)
      (fun c' => (Θ.bwd c').memLp_Z i) (fun c' => (Θ.bwd c').adapted_Z i) (hS a)
  refine ⟨fun c => ?_, fun c => (hW c).2⟩
  have hz := eq_zero_of_isUnit_sum_smul
    ((1 : Matrix (Fin m) (Fin m) ℝ) + β₁ • (riccatiMat G β₁ β₂ D.τ N i.succ * Gᵀ))
    (isUnit_one_add_smul_riccatiMat D hβ₁ hβ₂ hβ₁ i.succ) (fun c => (Θ.bwd c).Zv i)
    fun c => by
      rw [← sub_sum_smul_eq G (riccatiMat G β₁ β₂ D.τ N i.succ) β₁ (fun c => (Θ.bwd c).Zv i) c]
      simp only [← hSa]
      exact (hW c).1
  exact congrFun hz c

/-- The forward states of the linear scheme with zero source and zero initial value vanish. -/
theorem X_eq_zero (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (h0 : ∀ a, (Θ.fwd a).X 0 =ᵐ[μ] 0)
    (k : Fin (N + 1)) (a : Fin n) : (Θ.fwd a).X k =ᵐ[μ] 0 := by
  induction k using Fin.induction generalizing a with
  | zero => exact h0 a
  | succ i ih =>
    obtain ⟨S, hS, hX⟩ := fwd_eq h i a
    have hS0 : S = 0 := by
      rw [lpMeas_eq_smul_sum S (-β₁) (fun c' => G c' a) (fun c' => (Θ.bwd c').Z i)
        (fun c' => (Θ.bwd c').memLp_Z i) (fun c' => (Θ.bwd c').adapted_Z i) hS]
      have hz := (Zv_dM_eq_zero h hβ₁ hβ₂ i).1
      change -β₁ • ∑ c', G c' a • (Θ.bwd c').Zv i = 0
      simp [hz]
    have hI0 : (D.step i).incrFun S =ᵐ[μ] 0 := by
      rw [hS0]
      filter_upwards [((D.step i).coeFn_I_ae_eq_incrFun 0).symm,
        Lp.coeFn_zero ℝ 2 μ] with ω e1 e2
      rw [e1, map_zero, e2]
    filter_upwards [hX, ae_all_iff.mpr ih, ae_all_iff.mpr fun c =>
      bwd_eq_riccati h hβ₁ hβ₂ i.castSucc c, hI0] with ω e1 e2 e3 e4
    rw [e1, e4]
    simp only [e3, e2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]

/-- **Uniqueness for the linear scheme with zero source**: with zero initial value, every
component vanishes almost surely. -/
theorem eq_zero_of_solves_zero (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (h0 : ∀ a, (Θ.fwd a).X 0 =ᵐ[μ] 0) :
    (∀ a k, (Θ.fwd a).X k =ᵐ[μ] 0) ∧ (∀ c k, (Θ.bwd c).Y k =ᵐ[μ] 0)
      ∧ (∀ c i, (Θ.bwd c).Z i =ᵐ[μ] 0) ∧ ∀ c k, (Θ.bwd c).M k =ᵐ[μ] 0 := by
  have hX := fun a k => X_eq_zero h hβ₁ hβ₂ h0 k a
  refine ⟨hX, fun c k => ?_, fun c i => ?_, fun c k => ?_⟩
  · filter_upwards [bwd_eq_riccati h hβ₁ hβ₂ k c, ae_all_iff.mpr fun a => hX a k] with ω e1 e2
    rw [e1]
    simp [e2]
  · have hz := ((Zv_dM_eq_zero h hβ₁ hβ₂ i).1 c)
    have h1 := ((Θ.bwd c).memLp_Z i).coeFn_toLp
    change ((((Θ.bwd c).Zv i : lpMeas _ ℝ _ 2 μ) : Lp _ 2 μ) : Ω → _) =ᵐ[μ] (Θ.bwd c).Z i at h1
    rw [hz] at h1
    exact h1.symm.trans (Lp.coeFn_zero _ _ _)
  · induction k using Fin.induction with
    | zero => exact (Θ.bwd c).M_zero
    | succ i ih =>
      filter_upwards [ih, (Zv_dM_eq_zero h hβ₁ hβ₂ i).2 c] with ω e1 e2
      have : (Θ.bwd c).M i.succ ω - (Θ.bwd c).M i.castSucc ω = 0 := e2
      rw [Pi.zero_apply] at e1 ⊢
      linarith

end LinearUnique

/-- Two tuples with almost everywhere equal states, integrands and terminal martingale values
are at `Dπ`-distance zero. -/
theorem cand_Dpi_eq_zero_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ}
    {D : HGridDrivers μ N H} {Θ Θ' : HVecTuple D n m}
    (hX : ∀ a k, (Θ.fwd a).X k =ᵐ[μ] (Θ'.fwd a).X k)
    (hY : ∀ c k, (Θ.bwd c).Y k =ᵐ[μ] (Θ'.bwd c).Y k)
    (hZ : ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θ'.bwd c).Z i)
    (hM : ∀ c, (Θ.bwd c).M (Fin.last N) =ᵐ[μ] (Θ'.bwd c).M (Fin.last N)) :
    Θ.cand.Dpi Θ'.cand = 0 := by
  have eX : ∀ a k, ∫ ω, ((Θ.fwd a).X k ω - (Θ'.fwd a).X k ω) ^ 2 ∂μ = 0 := fun a k => by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ((hX a k).mono fun ω hω => by simp [hω])]
    simp
  have eY : ∀ c k, ∫ ω, ((Θ.bwd c).Y k ω - (Θ'.bwd c).Y k ω) ^ 2 ∂μ = 0 := fun c k => by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ((hY c k).mono fun ω hω => by simp [hω])]
    simp
  have eZ : ∀ c i, ∫ ω, ‖(Θ.bwd c).Z i ω - (Θ'.bwd c).Z i ω‖ ^ 2 ∂μ = 0 := fun c i => by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ((hZ c i).mono fun ω hω => by simp [hω])]
    simp
  have eM : ∀ c, ∫ ω, ((Θ.bwd c).M (Fin.last N) ω - (Θ'.bwd c).M (Fin.last N) ω) ^ 2 ∂μ = 0 :=
    fun c => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ((hM c).mono fun ω hω => by simp [hω])]
      simp
  unfold HVecCand.Dpi
  simp only [HVecTuple.cand, eX, eY, eZ, eM, Finset.sum_const_zero, mul_zero,
    Finset.sup'_const, add_zero]

universe u v w

/-- Appendix A.3(ii): for every coupling matrix and `β₁, β₂ ≥ 0`, on every grid with `τ ≤ 1` and
`τ ‖G‖ (β₁ β₂)^{1/2} ≤ 1`, the scheme of the linear generator is well posed for every source and
every initial datum, and every solution satisfies the source/datum bound uniform in the mesh. -/
theorem app_wp_linear_base : PaperSpec.B.app_wp_linear_base.{u, v, w} := by
  refine ⟨fun g β₁ β₂ T => max 1 (linBaseConst g β₁ β₂ T), ?_⟩
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT G β₁ β₂ hβ₁ hβ₂
  refine ⟨one_pos.trans_le (le_max_left _ _), ?_⟩
  intro N _ hτ hτ1 hmesh
  have hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le
  have huniq : ∀ (s : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
      (Θ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
      Θ.Solves (linearGenerator G β₁ β₂ : Coeffs ν n m d) T s →
      Θ'.Solves (linearGenerator G β₁ β₂ : Coeffs ν n m d) T s →
      (∀ a, (Θ.fwd a).X 0 =ᵐ[P] (Θ'.fwd a).X 0) →
      (∀ a k, (Θ.fwd a).X k =ᵐ[P] (Θ'.fwd a).X k) ∧ (∀ c k, (Θ.bwd c).Y k =ᵐ[P] (Θ'.bwd c).Y k)
        ∧ (∀ c i, (Θ.bwd c).Z i =ᵐ[P] (Θ'.bwd c).Z i)
        ∧ ∀ c k, (Θ.bwd c).M k =ᵐ[P] (Θ'.bwd c).M k := by
    intro s Θ Θ' h h' h0
    have hs : (s - s).AEEq HVecPert.zero :=
      ⟨fun a i => Eventually.of_forall fun ω => by simp [HVecPert.zero, HFwdPert.zero],
        fun a i => Eventually.of_forall fun ω => by simp [HVecPert.zero, HFwdPert.zero],
        fun c i => Eventually.of_forall fun ω => by simp [HVecPert.zero, HBwdPert.zero],
        fun c => Eventually.of_forall fun ω => by simp [HVecPert.zero, HBwdPert.zero]⟩
    have hz := (HVecTuple.solves_sub_linearGenerator h h').congr_source hs
    obtain ⟨hX, hY, hZ, hM⟩ := eq_zero_of_solves_zero hz hβ₁ hβ₂ fun a => by
      filter_upwards [h0 a] with ω hω
      change (Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω = 0
      rw [hω, sub_self]
    refine ⟨fun a k => ?_, fun c k => ?_, fun c i => ?_, fun c k => ?_⟩
    · filter_upwards [hX a k] with ω hω
      exact sub_eq_zero.mp hω
    · filter_upwards [hY c k] with ω hω
      exact sub_eq_zero.mp hω
    · filter_upwards [hZ c i] with ω hω
      exact sub_eq_zero.mp hω
    · filter_upwards [hM c k] with ω hω
      exact sub_eq_zero.mp hω
  refine ⟨fun s ξ h2 hξm => ?_, fun s Θ h => ?_⟩
  · obtain ⟨Θ, hΘ, -, h0⟩ := HVecTuple.exists_solves_linearGenerator G T hβ₁ hβ₂ s h2 hξm
    refine ⟨Θ, hΘ, fun a => Filter.EventuallyEq.of_eq (h0 a), fun Θ' hΘ' h0' => ?_⟩
    obtain ⟨hX, hY, hZ, hM⟩ := huniq s Θ Θ' hΘ hΘ'
      fun a => (Filter.EventuallyEq.of_eq (h0 a)).trans (h0' a).symm
    exact cand_Dpi_eq_zero_of_ae hX hY hZ fun c => hM c _
  · obtain ⟨Θ₀, hs₀, -, h0₀, hbd⟩ := HVecTuple.exists_solves_linearGenerator_le G hβ₁ hβ₂ s
      (fun a => (Θ.fwd a).memLp_X 0) (fun a => (Θ.fwd a).adapted_X 0) hτ1 hmesh hNT
    obtain ⟨hX, hY, hZ, hM⟩ := huniq s Θ Θ₀ h hs₀ fun a => Filter.EventuallyEq.of_eq (h0₀ a).symm
    have eX : (fun k => ∑ a, ∫ ω, (Θ.fwd a).X k ω ^ 2 ∂P)
        = fun k => ∑ a, ∫ ω, (Θ₀.fwd a).X k ω ^ 2 ∂P := funext fun k =>
      Finset.sum_congr rfl fun a _ => integral_congr_ae ((hX a k).fun_comp (· ^ 2))
    have eY : (fun k => ∑ c, ∫ ω, (Θ.bwd c).Y k ω ^ 2 ∂P)
        = fun k => ∑ c, ∫ ω, (Θ₀.bwd c).Y k ω ^ 2 ∂P := funext fun k =>
      Finset.sum_congr rfl fun c _ => integral_congr_ae ((hY c k).fun_comp (· ^ 2))
    have eZ : ∀ i, ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂P = ∑ c, ∫ ω, ‖(Θ₀.bwd c).Z i ω‖ ^ 2 ∂P :=
      fun i => Finset.sum_congr rfl fun c _ =>
        integral_congr_ae ((hZ c i).fun_comp fun z => ‖z‖ ^ 2)
    have eM : ∑ c, ∫ ω, (Θ.bwd c).M (Fin.last N) ω ^ 2 ∂P
        = ∑ c, ∫ ω, (Θ₀.bwd c).M (Fin.last N) ω ^ 2 ∂P :=
      Finset.sum_congr rfl fun c _ => integral_congr_ae ((hM c _).fun_comp (· ^ 2))
    have hdata : 0 ≤ ∑ a, ∫ ω, (Θ.fwd a).X 0 ω ^ 2 ∂P + s.pζ + s.normSq :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (HVecPert.normSq_nonneg _)
    rw [eX, eY, eM]
    simp only [eZ]
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdata)

end Dissertation.Acceptance.B
