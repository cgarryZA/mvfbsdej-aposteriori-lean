/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppDRemarkFullLaw
import APosteriori.Acceptance.AppD

/-!
# The pairing of the full-tuple-law benchmark, Appendix D of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.rem_fulllaw_pairing` — the pairing identity of Remark D.2 and its
  bound by the smallest eigenvalue `(38 − √17) / 40`.
* `APosteriori.Acceptance.rem_fulllaw_assumption25` — (A4) with `α = 1`, `β₁ = β₂ = 0.84`.
* `APosteriori.Acceptance.rem_fulllaw_hypotheses` — the hypotheses of both hold on the
  single-mark space with two Gaussian inputs.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.Law APosteriori.Law
open scoped Matrix

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness APosteriori.WellPosedness
        MVFBSDEJ.WellPosedness.Existence APosteriori.WellPosedness.Existence
            APosteriori.CoupledFBSDEJ.Dissipation APosteriori APosteriori.Spec

universe u v

/-- `E‖f − c‖² = E‖f‖² − 2 ⟨E f, c⟩ + ‖c‖²` for a square-integrable `f` with values in a
Hilbert space, under a probability measure. -/
theorem integral_norm_sub_const_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : Ω → F} (hf : MemLp f 2 P) (c : F) :
    ∫ ω, ‖f ω - c‖ ^ 2 ∂P = ∫ ω, ‖f ω‖ ^ 2 ∂P - 2 * inner ℝ (∫ ω, f ω ∂P) c + ‖c‖ ^ 2 := by
  have i1 : Integrable (fun ω => ‖f ω‖ ^ 2) P := hf.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun ω => inner ℝ (f ω) c) P := (hf.integrable one_le_two).inner_const c
  have e : (fun ω => ‖f ω - c‖ ^ 2)
      = fun ω => (‖f ω‖ ^ 2 - 2 * inner ℝ (f ω) c) + ‖c‖ ^ 2 := by
    funext ω
    rw [norm_sub_sq_real]
  have i3 : Integrable (fun ω => ‖f ω‖ ^ 2 - 2 * inner ℝ (f ω) c) P := i1.sub (i2.const_mul 2)
  rw [e, integral_add i3 (integrable_const _),
    integral_sub i1 (i2.const_mul 2), integral_const_mul, integral_const, probReal_univ,
    one_smul]
  have h := integral_inner (𝕜 := ℝ) (hf.integrable one_le_two) c
  simp only [real_inner_comm c]
  rw [h]

theorem norm_sq_fin_one_prod (z : EuclideanSpace ℝ (Fin 1 × Fin 1)) : ‖z‖ ^ 2 = z (0, 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]

theorem inner_fin_one (a b : EuclideanSpace ℝ (Fin 1)) : inner ℝ a b = a 0 * b 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_fin_one_prod (a b : EuclideanSpace ℝ (Fin 1 × Fin 1)) :
    inner ℝ a b = a (0, 0) * b (0, 0) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one,
    RCLike.inner_apply, conj_trivial, mul_comm]

/-- The quadratic form of the dissipation matrix at the parameters of §6.1.2. -/
theorem dotProduct_fulllawDissipation (a b c e : ℝ) :
    ![a, b, c, e] ⬝ᵥ (APosteriori.PaperSpec.fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06
        *ᵥ ![a, b, c, e])
      = a ^ 2 - 0.15 * a * b + 0.9 * b ^ 2 - 0.08 * b * c - 0.06 * b * e + c ^ 2 + e ^ 2 := by
  simp [APosteriori.PaperSpec.fulllawDissipation, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- The form dominates `(38 − √17) / 40` times the squared Euclidean norm. -/
theorem fulllaw_form_floor (a b c e : ℝ) :
    (38 - Real.sqrt 17) / 40 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2)
      ≤ a ^ 2 - 0.15 * a * b + 0.9 * b ^ 2 - 0.08 * b * c - 0.06 * b * e + c ^ 2 + e ^ 2 := by
  set s := Real.sqrt 17 with hs
  have h17 : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set A := (2 + s) / 40 with hA
  have hA0 : 0 < A := by positivity
  have key : A * ((a ^ 2 - 0.15 * a * b + 0.9 * b ^ 2 - 0.08 * b * c - 0.06 * b * e + c ^ 2
      + e ^ 2) - (38 - s) / 40 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2))
      = (A * a - 0.075 * b) ^ 2 + (A * c - 0.04 * b) ^ 2 + (A * e - 0.03 * b) ^ 2 := by
    rw [hA]
    linear_combination (b ^ 2 / 1600) * h17
  have h0 : 0 ≤ A * ((a ^ 2 - 0.15 * a * b + 0.9 * b ^ 2 - 0.08 * b * c - 0.06 * b * e + c ^ 2
      + e ^ 2) - (38 - s) / 40 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2)) := by
    rw [key]; positivity
  linarith [(mul_nonneg_iff_of_pos_left hA0).mp h0]


theorem integral_Lp_const {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    (w : EuclideanSpace ℝ (Fin 1)) : ∫ e, (Lp.const 2 ν w) e ∂ν = ν.real Set.univ • w := by
  rw [integral_congr_ae (Lp.coeFn_const (p := 2) (μ := ν) w)]
  simp only [Function.const_apply, integral_const]

/-- Remark D.2, the pairing identity at the parameters of §6.1.2. -/
theorem rem_fulllaw_pairing : APosteriori.PaperSpec.rem_fulllaw_pairing.{u, v} := by
  intro Ω _ P _ E _ ν _ _ σ₀ h₀ t Θ Θ' hν hΘ hΘ' C μ μ' x y z w vv pairing
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hdi : Integrable (fun ω => Θ ω - Θ' ω) P := hd.integrable one_le_two
  have hX : MemLp (fun ω => (Θ ω - Θ' ω).1) 2 P := hd.fst
  have hY : MemLp (fun ω => (Θ ω - Θ' ω).2.1) 2 P := hd.snd.fst
  have hZ : MemLp (fun ω => (Θ ω - Θ' ω).2.2.1) 2 P := hd.snd.snd.fst
  have hU : MemLp (fun ω => (Θ ω - Θ' ω).2.2.2) 2 P := hd.snd.snd.snd
  set I := ∫ e, (∫ ω, (Θ ω - Θ' ω).2.2.2 ∂P) e ∂ν with hI
  have hw : w = I := by simp only [w, hν, inv_one, one_smul, I]
  have hMx : (∫ ω, (Θ ω - Θ' ω) ∂P).1 = x := fst_integral hdi
  have hMy : (∫ ω, (Θ ω - Θ' ω) ∂P).2.1 = y := by
    rw [snd_integral hdi, fst_integral hdi.snd]
  have hMz : (∫ ω, (Θ ω - Θ' ω) ∂P).2.2.1 = z := by
    rw [snd_integral hdi, snd_integral hdi.snd, fst_integral hdi.snd.snd]
  have hMu : (∫ ω, (Θ ω - Θ' ω) ∂P).2.2.2 = ∫ ω, (Θ ω - Θ' ω).2.2.2 ∂P := by
    rw [snd_integral hdi, snd_integral hdi.snd, snd_integral hdi.snd.snd]
  -- the pairing through the dissipation and the mean-field term
  have hpair : pairing = (-1 * (∫ ω, ‖(Θ ω - Θ' ω).2.1‖ ^ 2 ∂P
        + ∫ ω, ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2 ∂P + ∫ ω, ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2 ∂P)
        - 1 * ∫ ω, ‖(Θ ω - Θ' ω).1‖ ^ 2 ∂P)
      + inner ℝ (correctedFullTupleStat ν 0.15 0.10 0.08 0.06 (∫ ω, (Θ ω - Θ' ω) ∂P))
          (∫ ω, (Θ ω - Θ' ω) ∂P).2.1 := by
    have h1 := integral_interiorPairing_correctedFullTuple (ν := ν) (β₁ := 1) (β₂ := 1)
      (lX := 0.15) (lY := 0.10) (lZ := 0.08) (lU := 0.06) (σ₀ := σ₀) (h₀ := h₀) hΘ hΘ' t
    rw [integral_dissipation_correctedFullTuple hΘ hΘ' t 1 1] at h1
    rw [← h1]
    simp only [pairing]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [interiorPairing, diagDiff, C, μ, μ', GX_one, GZ_one, GU_one,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, inner_neg_left,
      Prod.fst_sub, Prod.snd_sub]
    ring
  have hstat : inner ℝ (correctedFullTupleStat ν 0.15 0.10 0.08 0.06 (∫ ω, (Θ ω - Θ' ω) ∂P))
        (∫ ω, (Θ ω - Θ' ω) ∂P).2.1
      = (0.15 * x 0 + 0.10 * y 0 + 0.08 * z (0, 0) + 0.06 * w 0) * y 0 := by
    rw [correctedFullTupleStat_apply, hMx, hMy, hMz, hMu, inner_fin_one, hw]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matOneEquiv_apply, I]
  -- the centred energies
  have cX : ∫ ω, ‖(Θ ω - Θ' ω).1 - x‖ ^ 2 ∂P = ∫ ω, ‖(Θ ω - Θ' ω).1‖ ^ 2 ∂P - x 0 ^ 2 := by
    rw [integral_norm_sub_const_sq hX x, real_inner_self_eq_norm_sq, norm_sq_fin_one]
    ring
  have cY : ∫ ω, ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2 ∂P
      = ∫ ω, ‖(Θ ω - Θ' ω).2.1‖ ^ 2 ∂P - y 0 ^ 2 := by
    rw [integral_norm_sub_const_sq hY y, real_inner_self_eq_norm_sq, norm_sq_fin_one]
    ring
  have cZ : ∫ ω, ‖(Θ ω - Θ' ω).2.2.1 - z‖ ^ 2 ∂P
      = ∫ ω, ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2 ∂P - z (0, 0) ^ 2 := by
    rw [integral_norm_sub_const_sq hZ z, real_inner_self_eq_norm_sq, norm_sq_fin_one_prod]
    ring
  have cU : ∫ ω, ‖(Θ ω - Θ' ω).2.2.2 - Lp.const 2 ν w‖ ^ 2 ∂P
      = ∫ ω, ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2 ∂P - w 0 ^ 2 := by
    have e1 : inner ℝ (∫ ω, (Θ ω - Θ' ω).2.2.2 ∂P) (Lp.const 2 ν w) = w 0 ^ 2 := by
      rw [real_inner_comm, ← inner_integral_eq_inner_const, ← hI, ← hw, inner_fin_one]
      ring
    have e2 : ‖(Lp.const 2 ν w : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)‖ ^ 2 = w 0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_integral_eq_inner_const, integral_Lp_const, hν,
        one_smul, inner_fin_one]
      ring
    rw [integral_norm_sub_const_sq hU, e1, e2]
    ring
  have iX : Integrable (fun ω => ‖(Θ ω - Θ' ω).1 - x‖ ^ 2) P :=
    (hX.sub (memLp_const x)).integrable_norm_pow two_ne_zero
  have iY : Integrable (fun ω => ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2) P :=
    (hY.sub (memLp_const y)).integrable_norm_pow two_ne_zero
  have iZ : Integrable (fun ω => ‖(Θ ω - Θ' ω).2.2.1 - z‖ ^ 2) P :=
    (hZ.sub (memLp_const z)).integrable_norm_pow two_ne_zero
  have iU : Integrable (fun ω => ‖(Θ ω - Θ' ω).2.2.2 - Lp.const 2 ν w‖ ^ 2) P :=
    (hU.sub (memLp_const (Lp.const 2 ν w))).integrable_norm_pow two_ne_zero
  have jX : Integrable (fun ω => ‖(Θ ω - Θ' ω).1‖ ^ 2) P := hX.integrable_norm_pow two_ne_zero
  have jY : Integrable (fun ω => ‖(Θ ω - Θ' ω).2.1‖ ^ 2) P := hY.integrable_norm_pow two_ne_zero
  have jZ : Integrable (fun ω => ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2) P :=
    hZ.integrable_norm_pow two_ne_zero
  have jU : Integrable (fun ω => ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2) P :=
    hU.integrable_norm_pow two_ne_zero
  have iXY : Integrable (fun ω => ‖(Θ ω - Θ' ω).1 - x‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2) P :=
    iX.add iY
  have iXYZ : Integrable (fun ω => ‖(Θ ω - Θ' ω).1 - x‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2
      + ‖(Θ ω - Θ' ω).2.2.1 - z‖ ^ 2) P := iXY.add iZ
  have jXY : Integrable (fun ω => ‖(Θ ω - Θ' ω).1‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1‖ ^ 2) P :=
    jX.add jY
  have jXYZ : Integrable (fun ω => ‖(Θ ω - Θ' ω).1‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1‖ ^ 2
      + ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2) P := jXY.add jZ
  have hcent : ∫ ω, (‖(Θ ω - Θ' ω).1 - x‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2
        + ‖(Θ ω - Θ' ω).2.2.1 - z‖ ^ 2 + ‖(Θ ω - Θ' ω).2.2.2 - Lp.const 2 ν w‖ ^ 2) ∂P
      = ∫ ω, ‖(Θ ω - Θ' ω).1 - x‖ ^ 2 ∂P + ∫ ω, ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2 ∂P
        + ∫ ω, ‖(Θ ω - Θ' ω).2.2.1 - z‖ ^ 2 ∂P
        + ∫ ω, ‖(Θ ω - Θ' ω).2.2.2 - Lp.const 2 ν w‖ ^ 2 ∂P := by
    rw [integral_add iXYZ iU, integral_add iXY iZ, integral_add iX iY]
  have htot : ∫ ω, (‖(Θ ω - Θ' ω).1‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1‖ ^ 2
        + ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2 + ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2) ∂P
      = ∫ ω, ‖(Θ ω - Θ' ω).1‖ ^ 2 ∂P + ∫ ω, ‖(Θ ω - Θ' ω).2.1‖ ^ 2 ∂P
        + ∫ ω, ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2 ∂P + ∫ ω, ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2 ∂P := by
    rw [integral_add jXYZ jU, integral_add jXY jZ, integral_add jX jY]
  have hform : vv ⬝ᵥ (APosteriori.PaperSpec.fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06 *ᵥ vv)
      = x 0 ^ 2 - 0.15 * x 0 * y 0 + 0.9 * y 0 ^ 2 - 0.08 * y 0 * z (0, 0)
        - 0.06 * y 0 * w 0 + z (0, 0) ^ 2 + w 0 ^ 2 := dotProduct_fulllawDissipation _ _ _ _
  have hid : pairing = -(∫ ω, (‖(Θ ω - Θ' ω).1 - x‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2
        + ‖(Θ ω - Θ' ω).2.2.1 - z‖ ^ 2 + ‖(Θ ω - Θ' ω).2.2.2 - Lp.const 2 ν w‖ ^ 2) ∂P)
      - vv ⬝ᵥ (APosteriori.PaperSpec.fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06 *ᵥ vv) := by
    rw [hpair, hstat, hcent, cX, cY, cZ, cU, hform]
    ring
  refine ⟨hid, fun lam hlam => ?_⟩
  have hlam' : lam = (38 - Real.sqrt 17) / 40 :=
    hlam.unique rem_fulllaw_dissipation_min_corr.1
  have hle : lam ≤ 1 := by
    rw [hlam']
    have := Real.sqrt_nonneg 17
    linarith
  have hfl := fulllaw_form_floor (x 0) (y 0) (z (0, 0)) (w 0)
  rw [← hlam'] at hfl
  have hc0 : 0 ≤ ∫ ω, (‖(Θ ω - Θ' ω).1 - x‖ ^ 2 + ‖(Θ ω - Θ' ω).2.1 - y‖ ^ 2
        + ‖(Θ ω - Θ' ω).2.2.1 - z‖ ^ 2 + ‖(Θ ω - Θ' ω).2.2.2 - Lp.const 2 ν w‖ ^ 2) ∂P :=
    integral_nonneg fun ω => by positivity
  rw [hid, htot, hform]
  rw [hcent, cX, cY, cZ, cU] at hc0
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) hc0]

/-- Remark D.2, (A4) with `α = 1`, `β₁ = β₂ = 0.84` at the parameters of §6.1.2. -/
theorem rem_fulllaw_assumption25 : APosteriori.PaperSpec.rem_fulllaw_assumption25.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T σ₀ h₀ hν
  have hνE : 0 < ν.real Set.univ := by rw [hν]; norm_num
  have hJ := Spec.jointBorel_correctedFullTuple (ν := ν) (β₁ := 1) (β₂ := 1) (lX := 0.15)
    (lY := 0.10) (lZ := 0.08) (lU := 0.06) (σ₀ := σ₀) (h₀ := h₀) T
  have h23 : Assumption23 ℱ P T (correctedFullTupleLip ν 1 1 0.15 0.10 0.08 0.06)
      (correctedFullTupleCoeffs ν 1 1 0.15 0.10 0.08 0.06 σ₀ h₀) :=
    assumption23_iff.mpr ⟨zero_le_one.trans (le_max_right _ _),
      diagonalLipschitzH_correctedFullTuple (le_max_left _ _),
      terminalLipschitz_correctedFullTuple (le_max_right _ _)⟩
  have hconst := constants_correctedFullTuple (β₁ := (1 : ℝ)) (β₂ := 1) one_pos zero_le_one
    (by norm_num : (0 : ℝ) < 0.84)
  rw [min_eq_right (by norm_num)] at hconst
  have hS : (0.15 : ℝ) ^ 2 * 1 ^ 2 / 4
      < (1 - 0.84) * schur2 (1 - 0.84) (ν.real Set.univ) 0.10 0.08 0.06 := by
    rw [hν, schur2]
    norm_num
  have hM := diagonalMonotone_correctedFullTuple_of_schur (ℱ := ℱ) (P := P) (T := T)
    (σ₀ := σ₀) (h₀ := h₀) (by norm_num : (0.84 : ℝ) < 1) (by norm_num) hνE hS
  have hMT := terminalMonotone_correctedFullTuple (ℱ := ℱ) (P := P) (T := T) (ν := ν)
    (β₁ := 1) (β₂ := 1) (lX := 0.15) (lY := 0.10) (lZ := 0.08) (lU := 0.06) (σ₀ := σ₀) (h₀ := h₀)
  exact Assumption25.of_monotone hJ h23 hconst hM hMT

/-- **The hypotheses of both clauses hold** on the single-mark space `E = {∗}`, `ν = δ_∗`, where
`ν(E) = 1`, with the two square-integrable inputs `Θ = Θ' = 0` on the one-point probability
space. -/
theorem rem_fulllaw_hypotheses :
    (Measure.dirac ()).real (Set.univ : Set Unit) = 1
      ∧ MemLp (fun _ : Unit => (0 : TupleH (Measure.dirac ()) 1 1 1)) 2 (Measure.dirac ()) :=
  ⟨by simp, memLp_const 0⟩

end APosteriori.Acceptance
