/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Preamble
import APosteriori.WellPosedness.Spec.AssumptionsShift
import LevyStochCalc.Driver.Shift.Germ
import MVFBSDEJ.WellPosedness.Existence.CoeffBorel

/-!
# Restarting a solution over the initially enlarged filtration

Let `(X, Y, Z, U)` be a solution of (1.1) on `[0, T]` in the class `𝒮`, over the usual augmentation
`ℱ` of the joint filtration of a Lévy driver enlarged at time `0` by an independent σ-algebra
`𝒢₀`, and let `0 ≤ s < T`. The filtration `ℱ` restarted at `s` is the usual augmentation of the
joint filtration of the driver restarted at `s`, enlarged at time `0` by `ℱ_s`. The solution read
from `s` on is therefore a solution in `𝒮` on `[0, T - s]` for the restarted driver, with the
initial σ-algebra `ℱ_s`, the initial datum `X_s` and the coefficients `C(s + ·)`.

## Main statements

* `shiftFiltration_enlJoint` — the restarted filtration.
* `enlJoint_shift_le` — the filtration of the restarted driver with a smaller initial σ-algebra.
* `SolutionSEnl.restart` — the restarted solution.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
open MVFBSDEJ.WellPosedness.Existence LevyStochCalc LevyStochCalc.Driver.LevyDriver
open LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} {𝒢₀ 𝒢₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] {n m d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {s T : ℝ}

/-- **Restarting the enlarged filtration at `s ≥ 0`** gives the enlarged filtration of the restarted
driver whose initial σ-algebra is the past up to `s`. -/
theorem shiftFiltration_enlJoint (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    (hs : 0 ≤ s) :
    shiftFiltration (enlJoint 𝒢₀ D h𝒢₀) s
      = enlJoint (enlJoint 𝒢₀ D h𝒢₀ s) (D.shift s hs) ((enlJoint 𝒢₀ D h𝒢₀).le s) :=
  shiftFiltration_initialAug hind₀ hs

/-- The past up to `s` of the enlarged filtration is independent of the driver restarted at
`s`. -/
theorem indep_enlJoint_iSup_shift (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    (hs : 0 ≤ s) : Indep (enlJoint 𝒢₀ D h𝒢₀ s) (⨆ t, (D.shift s hs).filtration t) P :=
  indep_initialAug_iSup_shift (h𝒢₀ := h𝒢₀) hind₀ hs

/-- A σ-algebra independent of the driver is independent of the driver restarted at `s`. -/
theorem indep_iSup_shift (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hs : 0 ≤ s) :
    Indep 𝒢₀ (⨆ t, (D.shift s hs).filtration t) P :=
  indep_of_indep_of_le_right hind₀
    ((le_sup_right).trans (D.iSup_filtration_eq_sup_shift hs).ge)

/-- At the nonpositive times the enlarged filtration is the initial σ-algebra up to null sets. -/
theorem enlJoint_of_nonpos (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {t : ℝ}
    (ht : t ≤ 0) : enlJoint 𝒢₀ D h𝒢₀ t = aug 𝒢₀ mΩ P :=
  initialAug_zero (h𝒢₀ := h𝒢₀) hind₀ ht

/-- The enlarged filtration grows with the initial σ-algebra. -/
theorem enlJoint_mono (h𝒢₀ : 𝒢₀ ≤ mΩ) (h𝒢₁ : 𝒢₁ ≤ mΩ) (hle : 𝒢₀ ≤ 𝒢₁)
    (hind₁ : Indep 𝒢₁ (⨆ t, D.filtration t) P) (t : ℝ) :
    enlJoint 𝒢₀ D h𝒢₀ t ≤ enlJoint 𝒢₁ D h𝒢₁ t := by
  have hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P := indep_of_indep_of_le_left hind₁ hle
  rcases le_total t 0 with ht | ht
  · rw [enlJoint_of_nonpos h𝒢₀ hind₀ ht, enlJoint_of_nonpos h𝒢₁ hind₁ ht]
    exact aug_mono hle
  · have h0 : enlJoint 𝒢₀ D h𝒢₀ t = aug (D.filtration t ⊔ 𝒢₀) mΩ P :=
      initialAug_eq_aug (h𝒢₀ := h𝒢₀) hind₀ ht
    have h1 : enlJoint 𝒢₁ D h𝒢₁ t = aug (D.filtration t ⊔ 𝒢₁) mΩ P :=
      initialAug_eq_aug (h𝒢₀ := h𝒢₁) hind₁ ht
    rw [h0, h1]
    exact aug_mono (sup_le_sup_left hle _)

/-- **The filtration of the restarted driver with the original initial σ-algebra** lies in the
restarted filtration. -/
theorem enlJoint_shift_le (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    (hs : 0 ≤ s) (t : ℝ) :
    enlJoint 𝒢₀ (D.shift s hs) h𝒢₀ t ≤ shiftFiltration (enlJoint 𝒢₀ D h𝒢₀) s t := by
  rw [shiftFiltration_enlJoint h𝒢₀ hind₀ hs]
  exact enlJoint_mono h𝒢₀ _ ((le_enlJoint_zero D h𝒢₀).trans ((enlJoint 𝒢₀ D h𝒢₀).mono hs))
    (indep_enlJoint_iSup_shift h𝒢₀ hind₀ hs) t

variable [MeasurableSpace.CountablyGenerated E] {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P}

/-- **Restarting a solution in `𝒮` at `s ∈ [0, T)`.** Let `(X, Y, Z, U)` solve (1.1) on `[0, T]` in
the class `𝒮` with coefficients satisfying the joint measurability (2.3). Then there is a solution
`(X', Y', Z', U')` in `𝒮` on `[0, T - s]` of the system with the coefficients `C(s + ·)` and the
initial datum `X_s`, for the driver restarted at `s` with the past up to `s` as initial σ-algebra,
such that `X'_r = X_{s + r}` and `Y'_r = Y_{s + r}` for every `r ∈ [0, T - s]`, and
`Z'_r = Z_{s + r}`, `U'_r = U_{s + r}` almost everywhere. -/
theorem SolutionSEnl.restart (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ)
    (hJ : JointBorel T C) (hs : 0 ≤ s) (hsT : s < T) :
    ∃ (X' : Fin n → ℝ → Ω → ℝ) (Y' : Fin m → ℝ → Ω → ℝ) (Z' : Fin m → ℝ → Ω → Fin d → ℝ)
      (U' : Fin m → ℝ → Ω → E → ℝ) (γ' : Fin n → ℝ → Ω → E → ℝ),
      SolutionSEnl (D.shift s hs) ((enlJoint 𝒢₀ D h𝒢₀).le s)
        (indep_enlJoint_iSup_shift h𝒢₀ hind₀ hs) (T - s) (C.shift s) (fun i => X i s) X' Y' Z' U' γ'
      ∧ (∀ i, ∀ r ∈ Set.Icc (0 : ℝ) (T - s), X' i r = X i (s + r))
      ∧ (∀ k, ∀ r ∈ Set.Icc (0 : ℝ) (T - s), Y' k r = Y k (s + r))
      ∧ (∀ k j, ∀ᵐ p ∂(Brownian.Ito.energyMeasure P (T - s)),
          Z' k p.2 p.1 j = Z k (s + p.2) p.1 j)
      ∧ ∀ k, ∀ᵐ q ∂(Poisson.Compensated.markedEnergyMeasure P ν (T - s)),
          U' k q.2.1 q.1 q.2.2 = U k (s + q.2.1) q.1 q.2.2 := by
  have hT : 0 < T := hs.trans_lt hsT
  have hTs : 0 < T - s := sub_pos.2 hsT
  have h𝒢 := (enlJoint 𝒢₀ D h𝒢₀).le s
  have hind := indep_enlJoint_iSup_shift h𝒢₀ hind₀ hs
  obtain ⟨X₁, Y₁, hX₁, hY₁, h₁⟩ := h.toPaperWeakSolution.exists_solves hT
  have h₂ := h₁.restart hs hsT.le (shiftFiltration_enlJoint h𝒢₀ hind₀ hs)
    (isBrownianFiltration_enlJoint (D.shift s hs) h𝒢 hind)
    (isPoissonFiltration_enlJoint (D.shift s hs) h𝒢 hind)
  have hC : CoeffBorel (T - s) (C.shift s) := (jointBorel_iff.mp (hJ.shift hs)).1.toCoeffBorel
  obtain ⟨Z', U', hZ, hU, h₃⟩ := h₂.exists_paperSolution (hC.coeffRegular _ P)
    (crossWitnessEnl (D.shift s hs) h𝒢 hind) (hF0_enlJoint (D.shift s hs) h𝒢)
    (fun _ hA h0 => measurableSet_enlJoint_of_null (D.shift s hs) h𝒢 hA h0) hTs
  have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨hs, hsT.le⟩
  have hrI : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) (T - s) → s + r ∈ Set.Icc (0 : ℝ) T := fun hr =>
    ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩
  have hX₀ : (fun i => X₁ i s) = fun i => X i s := funext fun i => hX₁ i s hsI
  rw [hX₀] at h₃
  refine ⟨_, _, Z', U', _, solutionS_of_paperSolution h₃, fun i r hr => ?_, fun k r hr => ?_,
    fun k j => ?_, fun k => ?_⟩
  · rw [shiftState_of_nonneg _ hr.1, hX₁ i _ (hrI hr)]
  · rw [shiftState_of_nonneg _ hr.1, hY₁ k _ (hrI hr)]
  · filter_upwards [hZ k j, Brownian.Ito.ae_mem_Ioc_energyMeasure (P := P) hTs.le] with p hp hp0
    rw [← hp, shiftMart_of_nonneg _ hp0.1.le]
  · filter_upwards [hU k, Poisson.Compensated.ae_mem_Ioc_markedEnergyMeasure (P := P) (ν := ν)
      hTs.le] with q hq hq0
    rw [← hq, shiftMark_of_nonneg _ hq0.1.le]

end APosteriori
