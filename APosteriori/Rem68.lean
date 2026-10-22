/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Thm67

/-!
# Theorem 5.6: the first-order remainder

If at the step `τ = T / N` the coefficient time modulus and the path-regularity modulus satisfy
`ω(τ) ≤ K_ω τ^{1/2}` and `Reg(τ) ≤ K_R τ` with `K_ω, K_R ≥ 0`, then
`ω(τ)² + Reg(τ) ≤ (K_ω² + K_R + 1) τ`, and the estimate of Theorem 5.6 becomes

`(c Eπ − C' τ)₊ ≤ Dc ≤ C' (Eπ + τ)`,   `C' = C (K_ω² + K_R + 1)`,

with `c` and `C` the constants of Theorem 5.6. Growth-weighted `½`-Hölder coefficients give the
first bound for `τ ≤ 1` (`timeModulus_le_sqrt_of_growthHolder`).

## Main definitions

* `rem68Const` — the constant `C' = C (K_ω² + K_R + 1)`.

## Main statements

* `remainder_le_of_rate` — `ω(τ)² + r ≤ (K_ω² + K_R + 1) τ` under the two rate bounds.
* `Spec.rem68` — Theorem 5.6 under the printed assumptions of Theorem 5.6.
-/

open MeasureTheory ProbabilityTheory Filter Topology MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec APosteriori.CoupledFBSDEJ LevyStochCalc
                LevyStochCalc.Driver
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

/-- The constant `C' = C (K_ω² + K_R + 1)` of Theorem 5.6. -/
noncomputable def rem68Const (Cc : ℝ≥0∞) (Kω KR : ℝ) : ℝ≥0∞ :=
  Cc * ENNReal.ofReal (Kω ^ 2 + KR + 1)

theorem rem68Const_lt_top {Cc : ℝ≥0∞} (hC : Cc < ⊤) (Kω KR : ℝ) : rem68Const Cc Kω KR < ⊤ :=
  ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top

theorem le_rem68Const (Cc : ℝ≥0∞) {Kω KR : ℝ} (hKR : 0 ≤ KR) : Cc ≤ rem68Const Cc Kω KR := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Kω ^ 2 + KR + 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg Kω])
  calc Cc = Cc * 1 := (mul_one Cc).symm
    _ ≤ rem68Const Cc Kω KR := by
        rw [rem68Const]
        gcongr

/-- **The remainder at a first-order rate**: if `ω(τ) ≤ K_ω τ^{1/2}` and `r ≤ K_R τ` with
`K_ω, K_R, τ ≥ 0`, then `ω(τ)² + r ≤ (K_ω² + K_R + 1) τ`. -/
theorem remainder_le_of_rate {d n m : ℕ} {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {C : Coeffs ν n m d} {T τ Kω KR : ℝ}
    (hτ : 0 ≤ τ) (hKω : 0 ≤ Kω) (hKR : 0 ≤ KR)
    (hω : timeModulus T C τ ≤ ENNReal.ofReal (Kω * τ ^ (1 / 2 : ℝ))) {r : ℝ≥0∞}
    (hr : r ≤ ENNReal.ofReal (KR * τ)) :
    timeModulus T C τ ^ 2 + r ≤ ENNReal.ofReal (Kω ^ 2 + KR + 1) * ENNReal.ofReal τ := by
  have hsq : (Kω * τ ^ (1 / 2 : ℝ)) ^ 2 = Kω ^ 2 * τ := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hτ]
  have hω2 : timeModulus T C τ ^ 2 ≤ ENNReal.ofReal (Kω ^ 2 * τ) := by
    calc timeModulus T C τ ^ 2 ≤ ENNReal.ofReal (Kω * τ ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = ENNReal.ofReal (Kω ^ 2 * τ) := by
          rw [← ENNReal.ofReal_pow (mul_nonneg hKω (Real.rpow_nonneg hτ _)), hsq]
  calc timeModulus T C τ ^ 2 + r ≤ ENNReal.ofReal (Kω ^ 2 * τ) + ENNReal.ofReal (KR * τ) :=
        add_le_add hω2 hr
    _ = ENNReal.ofReal (Kω ^ 2 * τ + KR * τ) :=
        (ENNReal.ofReal_add (by positivity) (mul_nonneg hKR hτ)).symm
    _ ≤ ENNReal.ofReal ((Kω ^ 2 + KR + 1) * τ) := ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = _ := ENNReal.ofReal_mul (by positivity)

end APosteriori

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open APosteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {T L α β₁ β₂ : ℝ} {N : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **Theorem 5.6 (the first-order remainder) under the printed assumptions.** Under the
hypotheses of Theorem 5.6 (`thm67`), if moreover at the step `τ = T / N` the coefficient time
modulus and the path-regularity modulus satisfy `ω(τ) ≤ K_ω τ^{1/2}` and `Reg(τ) ≤ K_R τ` with
`K_ω, K_R ≥ 0`, then with `c = thm67LowConst L T` and `C' = rem68Const C K_ω K_R`,
`C = thm67Const G L T α β₁ β₂ M`: `c ≤ C' < ∞`, and every bare candidate `Θ̂` over the grid
drivers satisfies `(c Eπ(Θ̂) − C' τ)₊ ≤ Dc(Θ̂) ≤ C' (Eπ(Θ̂) + τ)`. -/
theorem rem68 (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hm : m ≠ 0) (hn : n ≠ 0) [NeZero N]
    (hτ : 0 < T / N) (hJ : JointBorel T C) (h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (h64 : CoeffTimeRegular T C)
    (h : SolutionSEnl D h𝒢₀ hind₀ T C (fun i ω => ξ₀ ω i) X Y Z U γ)
    (hτs : T / N ≤ apostMesh G L T α β₁ β₂) {Kω KR : ℝ} (hKω : 0 ≤ Kω) (hKR : 0 ≤ KR)
    (hω : timeModulus T C (T / N) ≤ ENNReal.ofReal (Kω * (T / N) ^ (1 / 2 : ℝ)))
    (hreg : reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ ENNReal.ofReal (KR * (T / N))) :
    thm67LowConst L T
        ≤ rem68Const (thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)) Kω KR
      ∧ rem68Const (thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)) Kω KR < ⊤
      ∧ ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        thm67LowConst L T * ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i)
            - rem68Const (thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)) Kω KR
              * ENNReal.ofReal (T / N)
          ≤ contErr T X Y Z U Θ
        ∧ contErr T X Y Z U Θ
          ≤ rem68Const (thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)) Kω KR
            * (ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i) + ENNReal.ofReal (T / N)) := by
  obtain ⟨-, hcC, hCtop, -, hmain⟩ :=
    thm67 D h𝒢₀ hind₀ hm hn hτ hJ h22 h23 hG h25 h64 h hτs
  set Cc := thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U) with hCc
  set F := ENNReal.ofReal (Kω ^ 2 + KR + 1) with hF
  have hF1 : 1 ≤ F := by
    rw [hF, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg Kω])
  have hR := remainder_le_of_rate hτ.le hKω hKR hω hreg
  have hCR : Cc * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)
      ≤ rem68Const Cc Kω KR * ENNReal.ofReal (T / N) := by
    rw [rem68Const, mul_assoc]
    gcongr
  refine ⟨hcC.trans (le_rem68Const Cc hKR), rem68Const_lt_top hCtop Kω KR, fun Θ => ⟨?_, ?_⟩⟩
  · exact (tsub_le_tsub_left hCR _).trans (hmain Θ).1
  · refine (hmain Θ).2.trans ?_
    rw [rem68Const, mul_assoc]
    gcongr
    calc ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i)
          + (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)
        ≤ F * ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i) + F * ENNReal.ofReal (T / N) := by
          gcongr
          calc ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i)
              = 1 * ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i) := (one_mul _).symm
            _ ≤ _ := by gcongr
      _ = _ := (mul_add _ _ _).symm

end APosteriori.Spec
