/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Rem68
import APosteriori.BenchmarkReg
import APosteriori.Spec.Examples

/-!
# The first-order continuous-time estimate at the linear benchmark

The linear benchmark of §6.1.1,

`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h = h₀ − β₁ Gᵀ U`,
`f = β₂ G X + c̄ G 𝔼X`, `g = G X + Ḡ G 𝔼X`,

under the hypotheses of Remark D.1 — `G` of full rank, `β₁ > 0`, `β₂ ≥ 0` with `β₂ > 0` when
`m > n`, `Ḡ ≥ 0` and `ā² c_G / 4 < (β₂ + c̄) β₁`, `c_G = s_min(G)⁻²` — satisfies the joint Borel
measurability of §2.2 and Assumptions 2.2–2.5 over the enlarged filtration, with the constants
`L = max(benchLip, benchLipT)`, `α = 1` and `min(β₁, λ), min(β₂, λ)`, `λ = benchFloor > 0`, in every
rank regime, for every initial datum in `L²(Ω, ℱ₀; ℝⁿ)`. Its coefficients are time-independent, so
`ω ≡ 0` and Assumption 5.4 holds with `ω(τ) ≤ 0 · τ^{1/2}`. Every solution in `𝒮` has
`Reg(T / N) ≤ K_R T / N` for all `N` (the first clause of Proposition 6.2). Theorem 5.6 then gives
(5.6): with `c = thm67LowConst L T` and
`C' = rem68Const (thm67Const G L T 1 β₁' β₂' M) 0 K_R`, `M` the moment constant of the solution,
for every `N` with `T / N ≤ τ₀ = apostMesh G L T 1 β₁' β₂'` and every bare candidate `Θ̂` over the
grid drivers `levyL2GridDriversEnl`,

`(c Eπ(Θ̂) − C' T / N)₊ ≤ Dc(Θ̂) ≤ C' (Eπ(Θ̂) + T / N)`,

the second clause of Proposition 6.2. The constants `c, C', τ₀` do not depend on `N`.

## Main definitions

* `benchRateLip`, `benchRateMesh`, `benchRateConst` — the Lipschitz constant `L`, the threshold
  `τ₀` and the constant `C'` at the benchmark.

## Main statements

* `sMin_one` — `s_min(I) = 1`.
* `Spec.benchRateMesh_pos` — `τ₀ > 0` under the hypotheses of Remark D.1.
* `Spec.bench_contRate` — (5.6) at the benchmark.
-/

open MeasureTheory ProbabilityTheory Filter Matrix MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec APosteriori.CoupledFBSDEJ LevyStochCalc
                LevyStochCalc.Driver
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

/-- **`s_min(I) = 1`** for the identity matrix of size `n ≥ 1`: every eigenvalue of `Iᵀ I = I`
lies in the spectrum `{1}`. -/
theorem sMin_one {n : ℕ} [NeZero n] : sMin (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h : ∀ i,
      (isHermitian_conjTranspose_mul_self (1 : Matrix (Fin n) (Fin n) ℝ)).eigenvalues i = 1 := by
    intro i
    have hs : spectrum ℝ ((1 : Matrix (Fin n) (Fin n) ℝ)ᴴ * 1) = {1} := by
      rw [conjTranspose_one, one_mul, spectrum.one_eq]
    have hi := (isHermitian_conjTranspose_mul_self
      (1 : Matrix (Fin n) (Fin n) ℝ)).eigenvalues_mem_spectrum_real i
    rw [hs] at hi
    exact hi
  rw [sMin, if_pos le_rfl]
  simp only [h, ciInf_const, Real.sqrt_one]

section Constants

variable {E : Type v} [MeasurableSpace E] (ν : Measure E) {n m : ℕ} (d : ℕ)
  (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ T : ℝ)

/-- The Lipschitz constant `L = max(benchLip, benchLipT)` of the benchmark in Assumption 2.3. -/
noncomputable def benchRateLip : ℝ :=
  max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar)

/-- The threshold `τ₀ = apostMesh G L T 1 β₁' β₂'` at the benchmark, with
`β₁' = min(β₁, λ)`, `β₂' = min(β₂, λ)`, `λ = benchFloor`. -/
noncomputable def benchRateMesh : ℝ :=
  apostMesh G (benchRateLip ν d G abar cbar Gbar β₁ β₂) T 1
    (min β₁ (benchFloor G abar cbar β₁ β₂)) (min β₂ (benchFloor G abar cbar β₁ β₂))

/-- The constant `C' = rem68Const (thm67Const G L T 1 β₁' β₂' M) 0 K_R` of (5.6) at the
benchmark, for the moment constant `M` of a solution and the rate constant `K_R` of its
path-regularity modulus. -/
noncomputable def benchRateConst (M : ℝ≥0∞) (KR : ℝ) : ℝ≥0∞ :=
  rem68Const (thm67Const G (benchRateLip ν d G abar cbar Gbar β₁ β₂) T 1
    (min β₁ (benchFloor G abar cbar β₁ β₂)) (min β₂ (benchFloor G abar cbar β₁ β₂)) M) 0 KR

end Constants

namespace Spec
open MVFBSDEJ APosteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {T : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {abar cbar Gbar β₁ β₂ : ℝ} {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν} {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The threshold of the benchmark is positive** under the hypotheses of Remark D.1. -/
theorem benchRateMesh_pos (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 ≤ T) (hG : G.rank = min m n)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hβ₂m : n < m → 0 < β₂)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁) :
    0 < benchRateMesh ν d G abar cbar Gbar β₁ β₂ T :=
  apostMesh_pos hG hm hn hT (constants_bench hβ₁ hβ₂ hβ₂m
    (detFloor_pos hβ₁ (det_inv_sMin_iff.mpr hdet)))

/-- **(5.6) at the linear benchmark** (the second clause of Proposition 6.2). Let `D`
be a Lévy driver, `𝒢₀` an initial σ-algebra independent of it, `T > 0`, `m, n ≥ 1`, and let the
benchmark data satisfy the hypotheses of Remark D.1: `G` of full rank, `β₁ > 0`, `β₂ ≥ 0` with
`β₂ > 0` when `m > n`, `Ḡ ≥ 0` and `ā² c_G / 4 < (β₂ + c̄) β₁`. Let `ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)` and let
`Θ = (X, Y, Z, U)` be a solution of the benchmark in `𝒮` over the enlarged filtration with
initial datum `ξ₀`. Then there is `K_R ≥ 0` with `Reg(T / N) ≤ K_R T / N` for every `N`, and with
`c = thm67LowConst L T`, `C' = benchRateConst ν d G ā c̄ Ḡ β₁ β₂ T M K_R`, `M` the moment constant
of the solution: `c ≤ C' < ∞`, and for every `N` with `T / N ≤ τ₀ = benchRateMesh` every bare
candidate `Θ̂` over the grid drivers satisfies
`(c Eπ(Θ̂) − C' T / N)₊ ≤ Dc(Θ̂) ≤ C' (Eπ(Θ̂) + T / N)`. -/
theorem bench_contRate (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 < T)
    (hG : G.rank = min m n) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hβ₂m : n < m → 0 < β₂)
    (hGbar : 0 ≤ Gbar) (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁)
    (hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀) (hξ : MemLp ξ₀ 2 P)
    (h : SolutionSEnl D h𝒢₀ hind₀ T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      (fun i ω => ξ₀ ω i) X Y Z U γ) :
    ∃ KR : ℝ, 0 ≤ KR
      ∧ (∀ N : ℕ, reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ ENNReal.ofReal (KR * (T / N)))
      ∧ thm67LowConst (benchRateLip ν d G abar cbar Gbar β₁ β₂) T
          ≤ benchRateConst ν d G abar cbar Gbar β₁ β₂ T (freezeMoment P ν T X Y Z U) KR
      ∧ benchRateConst ν d G abar cbar Gbar β₁ β₂ T (freezeMoment P ν T X Y Z U) KR < ⊤
      ∧ ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N ≤ benchRateMesh ν d G abar cbar Gbar β₁ β₂ T →
        ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
          thm67LowConst (benchRateLip ν d G abar cbar Gbar β₁ β₂) T
              * ENNReal.ofReal (Θ.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T
                fun i ω => ξ₀ ω i)
              - benchRateConst ν d G abar cbar Gbar β₁ β₂ T (freezeMoment P ν T X Y Z U) KR
                * ENNReal.ofReal (T / N)
            ≤ contErr T X Y Z U Θ
          ∧ contErr T X Y Z U Θ
            ≤ benchRateConst ν d G abar cbar Gbar β₁ β₂ T (freezeMoment P ν T X Y Z U) KR
              * (ENNReal.ofReal (Θ.Epi (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) T
                  fun i ω => ξ₀ ω i) + ENNReal.ofReal (T / N)) := by
  obtain ⟨hJ, -, h23, h25, -, h64, -⟩ := bench_assumptionsB (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P)
    (σ₀ := σ₀) (h₀ := h₀) hT hG hβ₁ hβ₂ hβ₂m hGbar hdet 0
  have h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ξ₀ := ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr (coeffOrigin_bench T)⟩
  obtain ⟨CR, hCR, hreg⟩ := SolutionSEnl.reg_bench_le hβ₁.le hβ₂ h hT
  have hreg' : ∀ N : ℕ, reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
      ≤ ENNReal.ofReal (CR.toReal * (T / N)) := fun N => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCR]
    exact hreg N
  refine ⟨CR.toReal, ENNReal.toReal_nonneg, hreg', ?_, ?_, fun N _ hτ hτs Θ => ?_⟩
  · exact (thm67LowConst_le_thm67Const G _ 1 _ _ hT.le _).trans
      (le_rem68Const _ ENNReal.toReal_nonneg)
  · exact rem68Const_lt_top (thm67Const_lt_top G _ T 1 _ _ (freezeMoment_lt_top h)) _ _
  · have hω : timeModulus T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) (T / N)
        ≤ ENNReal.ofReal (0 * (T / N) ^ (1 / 2 : ℝ)) := by
      rw [timeModulus_eq_zero_of_timeIndependent (timeIndependent_bench T)]
      exact zero_le
    obtain ⟨-, -, hmain⟩ := rem68 D h𝒢₀ hind₀ hm hn hτ hJ h22 h23 hG h25 h64 h hτs le_rfl
      ENNReal.toReal_nonneg hω (hreg' N)
    exact hmain Θ

end Spec

end APosteriori
