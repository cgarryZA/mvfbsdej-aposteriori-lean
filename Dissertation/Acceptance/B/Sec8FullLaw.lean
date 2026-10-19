/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec8FullLaw
import Dissertation.Aposteriori.FullTupleReference
import Dissertation.Aposteriori.HVecEnlTheorems
import Dissertation.Aposteriori.Spec.FullTuple
import Dissertation.Aposteriori.Spec.Remark32

/-!
# §8.1.2 of the a-posteriori paper: proofs for the full-tuple-law variant

## Main statements

* `Dissertation.Acceptance.B.sec8_fulllaw_reference` — the exact discrete reference.
* `Dissertation.Acceptance.B.sec8_fulllaw_reference_hypotheses` — at the Table 6 values on the
  single-mark space, an exact discrete solution exists on a grid, with `A > 0` at every node, so
  the feedbacks `Zᵢ = κ_{i+1} σ₀` are nonzero.
-/

open MeasureTheory ProbabilityTheory Filter

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.Aposteriori LevyStochCalc.Driver

universe u v w

/-- §8.1.2, the exact discrete reference of the full-tuple-law variant. -/
theorem sec8_fulllaw_reference : PaperSpec.B.sec8_fulllaw_reference.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T N hτ β₁ β₂ lX lY lZ lU σ₀ h₀ A Θ hβ₁ hβ₂ hlast hrec
    hs hf
  have hA : ∀ k, 0 ≤ A k := fullRic_nonneg hτ.le hβ₁ hβ₂ hlast hrec
  have hY := fun k => HVecTuple.Y_ae_eq_fullTuple hβ₁ hβ₂ hs hf hlast hrec k
  set C := Θ.fullOffset lX lY lZ lU β₁ A with hC
  have hEY : ∀ k, ∫ ω, (Θ.bwd 0).Y k ω ∂P = A k * ∫ ω, (Θ.fwd 0).X k ω ∂P + C k := fun k => by
    have hX : Integrable ((Θ.fwd 0).X k) P := ((Θ.fwd 0).memLp_X _).integrable one_le_two
    rw [integral_congr_ae (hY k), integral_add (hX.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  refine ⟨fun i => ⟨?_, ?_⟩, C, Θ.fullOffset_last A, hY, fun i => ?_,
    fun k => HVecTuple.M_ae_eq_zero_fullTuple hβ₁ hβ₂ hs hf hlast hrec k,
    fun x hx m hm i => ?_⟩
  · have := mul_nonneg (mul_nonneg hτ.le hβ₁) (hA i.succ)
    linarith
  · have := mul_nonneg hβ₁ (hA i.succ)
    linarith
  · filter_upwards [HVecTuple.Z_ae_eq_fullTuple hβ₁ hβ₂ hs hf hlast hrec i] with ω hω
    refine ⟨?_, ?_⟩
    · rw [hω]
      rfl
    · have hsnd : ((Θ.bwd 0).Z i ω).snd
          = (A i.succ / (1 + β₁ * A i.succ)) • lpCoord ν 0 h₀ := by
        rw [hω]
        rfl
      filter_upwards [Lp.coeFn_smul (A i.succ / (1 + β₁ * A i.succ)) (lpCoord ν 0 h₀),
        coeFn_lpCoord (0 : Fin 1) h₀] with e e1 e2
      rw [hsnd, e1, Pi.smul_apply, e2, smul_eq_mul]
  · have hstat : Θ.fullStat lX lY lZ lU i = m i := by
      rw [HVecTuple.fullStat_eq hβ₁ hβ₂ hs hf hlast hrec i, hEY, hm i]
      simp only [hx]
    have hden : 0 < 1 + T / N * β₁ * A i.succ := by
      have := mul_nonneg (mul_nonneg hτ.le hβ₁) (hA i.succ)
      linarith
    refine ⟨?_, ?_⟩
    · rw [hx, hx, HVecTuple.integral_X_succ_fullTuple hβ₁ hβ₂ hs hf hlast hrec i, hstat]
      rfl
    · have h := Θ.fullOffset_castSucc (lX := lX) (lY := lY) (lZ := lZ) (lU := lU) (β₁ := β₁) A i
      rw [← hC, hstat] at h
      change C i.castSucc = (C i.succ + T / N * A i.succ * m i) / (1 + T / N * β₁ * A i.succ)
        at h
      rw [h, mul_div_assoc', div_eq_iff hden.ne']
      ring

/-! ### The Table 6 instance -/

/-- The scalar Riccati recursion `A_N = 1`, `Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})`. -/
noncomputable def fullRicRec (τ β₁ β₂ : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  Fin.reverseInduction 1 fun _ a => (a + τ * β₂) / (1 + τ * β₁ * a)

theorem fullRicRec_pos {τ β₁ β₂ : ℝ} (hτ : 0 ≤ τ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {N : ℕ}
    (k : Fin (N + 1)) : 0 < fullRicRec τ β₁ β₂ N k := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [fullRicRec, Fin.reverseInduction_last]
    exact one_pos
  | cast i ih =>
    rw [fullRicRec, Fin.reverseInduction_castSucc]
    rw [fullRicRec] at ih
    exact div_pos (by positivity) (by positivity)

/-- **The hypotheses of the reference hold at the Table 6 values.** On the single-mark space
`E = {∗}`, `ν = δ_∗`, with `β₁ = β₂ = 1`, `(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`,
`σ₀ = h₀ = 0.5`, `T = 1`, over a probability space carrying a Lévy driver with `𝒢₀ = ⊥`: on some
grid an exact discrete solution started at `X₀ = 0` exists, and the scalar Riccati recursion is
positive at every node. -/
theorem sec8_fulllaw_reference_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac ()))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P) (N : ℕ) (_ : NeZero N)
      (hτ : 0 < (1 : ℝ) / N) (A : Fin (N + 1) → ℝ)
      (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
      A (Fin.last N) = 1
      ∧ (∀ i : Fin N, A i.castSucc = (A i.succ + 1 / N * 1) / (1 + 1 / N * 1 * A i.succ))
      ∧ Θ.IsScheme
      ∧ Θ.Follows (correctedFullTupleCoeffs (Measure.dirac ()) 1 1 (3 / 20) (1 / 10) (2 / 25)
          (3 / 50) (EuclideanSpace.single (0, 0) (1 / 2))
          (Lp.const 2 (Measure.dirac ()) (EuclideanSpace.single 0 (1 / 2)))) 1
      ∧ (∀ a, (Θ.fwd a).X 0 = fun _ => 0)
      ∧ ∀ k, 0 < A k := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 Unit (Measure.dirac ())
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨hJ, -, h23, hrk, h25, -, hreg, -⟩ := Spec.correctedFullTuple_assumptionsB_singleMark
    (ℱ := Dissertation.WellPosedness.Enlarged.enlJoint ⊥ D bot_le) (P := P)
    (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0)
  have hc := h25.constants
  have hN := Spec.nodeHyps_of_assumptions one_pos hJ h23 h25 hreg
  have hmesh := apostMesh_pos (L := correctedFullTupleLip (Measure.dirac ()) 1 1 (3 / 20)
    (1 / 10) (2 / 25) (3 / 50)) hrk.1 one_ne_zero one_ne_zero zero_le_one hc
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (correctedFullTupleLip (Measure.dirac ()) 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50)) 1 1
    (21 / 25) (21 / 25))
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hmesh).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hmesh hNpos).mp hN').le
  obtain ⟨Θ, hs, hf, h0, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl ⊥ D bot_le
    hind₀ hτ hrk.1 one_ne_zero one_ne_zero hc (hN N) hJ hτs (ξ₀ := fun _ _ => (0 : ℝ))
    (fun _ => memLp_const 0) (fun _ => stronglyMeasurable_const)
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, N, inferInstance, hτ,
    fullRicRec (1 / N) 1 1 N, Θ, ?_, fun i => ?_, hs, hf, h0,
    fullRicRec_pos hτ.le zero_le_one zero_le_one⟩
  · rw [fullRicRec, Fin.reverseInduction_last]
  · simp only [fullRicRec, Fin.reverseInduction_castSucc]

end Dissertation.Acceptance.B
