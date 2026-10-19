/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppDBenchAdmiss
import Dissertation.Acceptance.B.AppDAdmissibility

/-!
# Joint admissibility of the full-tuple-law and sine-terminal benchmarks: proofs

## Main statements

* `Dissertation.Acceptance.B.sec8_fulllaw_admiss` — a positive definite `4 × 4` certificate gives
  one set of data serving every standing, nodewise and scoring hypothesis of the full-tuple-law
  variant, with `ω ≡ 0`.
* `Dissertation.Acceptance.B.sec8_fulllaw_admiss_hypotheses` — the hypotheses hold at the Table 6
  values on the single-mark space, with a standard Gaussian initial datum.
* `Dissertation.Acceptance.B.sec8_sine_admiss` — the positive terminal slope gives one set of
  data serving every standing, nodewise and scoring hypothesis of the sine-terminal benchmark,
  with `ω ≡ 0`.
* `Dissertation.Acceptance.B.sec8_sine_admiss_hypotheses` — the hypotheses hold at `α = 2/5`,
  `β₂ = 1/2`, with a standard Gaussian initial datum.
* `Dissertation.Acceptance.B.benchAdmiss_gaussian_initial` — the standard Gaussian initial datum
  on `(ℝ, 𝒩(0, 1))` is `ℱ₀`-measurable and square integrable.
-/

open MeasureTheory Filter ProbabilityTheory

namespace Dissertation.Acceptance.B

open Dissertation.WellPosedness.Spec Dissertation.Aposteriori Dissertation.WellPosedness.System
  Dissertation.WellPosedness.Existence Dissertation.Aposteriori.Spec

universe u v

/-- §8.1.2 with Convention 3.1 and Assumption C.1, one set of data serves every hypothesis of
the full-tuple-law variant. -/
theorem sec8_fulllaw_admiss : PaperSpec.B.sec8_fulllaw_admiss.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T β₁ β₂ lX lY lZ lU σ₀ h₀ ξ₀ hT hβ₁ hβ₂ hνE hPD hξm hξ
  obtain ⟨b₁, b₂, hb₁, hb₂, h25⟩ :=
    fulllaw_certificate_assumption25 ℱ P ν T β₁ β₂ lX lY lZ lU σ₀ h₀ hβ₁ hβ₂ hνE hPD
  have hL : correctedFullTupleLip ν β₁ β₂ lX lY lZ lU
      = max (β₁ + β₂ + (|lX| + |lY| + |lZ| + |lU| * √(ν.real Set.univ))) 1 := by
    unfold correctedFullTupleLip correctedFullTupleLawLip
    rw [abs_of_pos hβ₁, abs_of_pos hβ₂]
  have hJ := jointBorel_correctedFullTuple (ν := ν) (β₁ := β₁) (β₂ := β₂) (lX := lX)
    (lY := lY) (lZ := lZ) (lU := lU) (σ₀ := σ₀) (h₀ := h₀) T
  have h23 : Assumption23 ℱ P T (correctedFullTupleLip ν β₁ β₂ lX lY lZ lU)
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
    assumption23_iff.mpr ⟨zero_le_one.trans (le_max_right _ _),
      diagonalLipschitzH_correctedFullTuple (le_max_left _ _),
      terminalLipschitz_correctedFullTuple (le_max_right _ _)⟩
  have hreg := coeffTimeRegular_correctedFullTuple (ν := ν) (β₁ := β₁) (β₂ := β₂) (lX := lX)
    (lY := lY) (lZ := lZ) (lU := lU) (σ₀ := σ₀) (h₀ := h₀) T
  have h31 := convention31_of_assumptions hT hJ h23 h25 hreg
  have hLμ : correctedFullTupleLawLip ν lX lY lZ lU ≤ correctedFullTupleLip ν β₁ β₂ lX lY lZ lU :=
    le_max_of_le_left (by linarith [abs_nonneg β₁, abs_nonneg β₂])
  have hC1 := (assumptionC1_correctedFullTuple (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀)
    T).mono hLμ
  rw [hL] at h23 h31 hC1
  exact ⟨hJ, ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr (coeffOrigin_correctedFullTuple T)⟩,
    h23, ⟨b₁, b₂, hb₁, hb₂, h25, h31⟩, hC1,
    fun τ => timeModulus_eq_zero_of_timeIndependent (timeIndependent_correctedFullTuple T) τ⟩

/-- §8.1.3 with Convention 3.1 and Assumption C.1, one set of data serves every hypothesis of
the sine-terminal benchmark. -/
theorem sec8_sine_admiss : PaperSpec.B.sec8_sine_admiss.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T β₂ a ε k σ₀ h₀ ξ₀ hT hε hk hα hβ₂ hξm hξ
  have hεk : |ε| * |k| = ε * k := by rw [abs_of_nonneg hε, abs_of_nonneg hk]
  have ha : 0 < a := by nlinarith [mul_nonneg hε hk]
  have hL : max |β₂| (sineLipT a ε k) = max β₂ (a + ε * k) := by
    unfold sineLipT
    rw [abs_of_pos hβ₂, abs_of_pos ha, hεk]
  obtain ⟨hJ, h22, h23, h25, h31, -, hC1⟩ := sine_assumptionsB (ℱ := ℱ) (P := P) (ν := ν)
    (σ₀ := σ₀) (h₀ := h₀) hT (by rwa [hεk]) hβ₂ hξm hξ
  rw [hL] at h23 h31 hC1
  rw [hεk] at h25
  exact ⟨hJ, h22, h23, h25, h31, hC1,
    fun τ => timeModulus_eq_zero_of_timeIndependent (timeIndependent_sine T) τ⟩

/-- **A standard Gaussian initial datum**: on `ℝ` with the law `𝒩(0, 1)` and the constant Borel
filtration, `ξ₀(x) = x ∈ ℝ¹` has the law `𝒩(0, 1)`, is `ℱ₀`-measurable and square integrable. -/
theorem benchAdmiss_gaussian_initial :
    HasLaw (fun x : ℝ => (EuclideanSpace.single (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)) 0)
        (gaussianReal 0 1) (gaussianReal 0 1)
      ∧ StronglyMeasurable[Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl 0]
        (fun x : ℝ => (EuclideanSpace.single (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)))
      ∧ MemLp (fun x : ℝ => (EuclideanSpace.single (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)))
        2 (gaussianReal 0 1) := by
  have hcoord : ∀ (a : Fin 1) (x : ℝ),
      (EuclideanSpace.single (0 : Fin 1) x : EuclideanSpace ℝ (Fin 1)) a = x := fun a x => by
    fin_cases a
    simp
  refine ⟨?_, stronglyMeasurable_iff_forall_coord.mpr fun a => ?_,
    memLp_iff_forall_coord.mpr fun a => ?_⟩
  · simp only [hcoord]
    exact HasLaw.id
  · simp only [hcoord]
    exact (measurable_id : Measurable fun x : ℝ => x)
  · simp only [hcoord]
    exact memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 ENNReal.ofNat_ne_top

/-- **The hypotheses of the full-tuple-law admissibility hold at the Table 6 values.** On the
single-mark space `E = {∗}`, `ν = δ_∗`, at `T = 1`, `β₁ = β₂ = 1` and
`(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`: `ν(E) = 1`, the `4 × 4` dissipation matrix at
`c_G = 1` is positive definite, and the initial datum of law `𝒩(0, 1)` on `(ℝ, 𝒩(0, 1))` with the
constant Borel filtration is `ℱ₀`-measurable and square integrable. -/
theorem sec8_fulllaw_admiss_hypotheses :
    ∃ ξ₀ : ℝ → EuclideanSpace ℝ (Fin 1),
      HasLaw (fun x => ξ₀ x 0) (gaussianReal 0 1) (gaussianReal 0 1)
      ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 0 < (Measure.dirac ()).real Set.univ
      ∧ (PaperSpec.B.fulllawDissipation 1 1 ((Measure.dirac ()).real Set.univ) 1 (3 / 20)
        (1 / 10) (2 / 25) (3 / 50)).PosDef
      ∧ StronglyMeasurable[Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl 0] ξ₀
      ∧ MemLp ξ₀ 2 (gaussianReal 0 1) := by
  obtain ⟨hlaw, hm, h2⟩ := benchAdmiss_gaussian_initial
  obtain ⟨-, -, hν, hPD⟩ := fulllaw_certificate_assumption25_hypotheses
  exact ⟨_, hlaw, one_pos, one_pos, one_pos, hν, hPD, hm, h2⟩

/-- **The hypotheses of the sine-terminal admissibility hold at the printed `α` and `β₂`.** At
`T = 1`, `a = 1`, `ε = 3/10`, `k = 2`, which give the printed `α = a − εk = 2/5`, and the printed
`β₂ = 1/2`, with the initial datum of law `𝒩(0, 1)` on `(ℝ, 𝒩(0, 1))` with the constant Borel
filtration. -/
theorem sec8_sine_admiss_hypotheses :
    ∃ ξ₀ : ℝ → EuclideanSpace ℝ (Fin 1),
      HasLaw (fun x => ξ₀ x 0) (gaussianReal 0 1) (gaussianReal 0 1)
      ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 3 / 10 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 - 3 / 10 * 2
      ∧ (1 - 3 / 10 * 2 : ℝ) = 2 / 5 ∧ (0 : ℝ) < 1 / 2
      ∧ StronglyMeasurable[Filtration.const ℝ (inferInstance : MeasurableSpace ℝ) le_rfl 0] ξ₀
      ∧ MemLp ξ₀ 2 (gaussianReal 0 1) := by
  obtain ⟨hlaw, hm, h2⟩ := benchAdmiss_gaussian_initial
  exact ⟨_, hlaw, one_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hm, h2⟩

end Dissertation.Acceptance.B
