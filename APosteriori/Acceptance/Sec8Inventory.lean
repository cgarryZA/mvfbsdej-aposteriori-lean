/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Inventory
import MVFBSDEJ.Acceptance.Sec3
import MVFBSDEJ.Acceptance.Solution
import APosteriori.InventoryConstruction
import APosteriori.InventoryContinuous
import APosteriori.InventoryRiccatiODE
import APosteriori.Spec.InventoryExamples
import APosteriori.WellPosedness.Existence.PaperAdmissible

/-!
# §8.2.4 of the a-posteriori paper: proofs

Proof of `APosteriori.PaperSpec.sec8_inventory_reference`, and an instance of its hypotheses.

## Main statements

* `APosteriori.Acceptance.sec8_inventory_reference` — the exact discrete reference of the
  inventory benchmark.
* `APosteriori.Acceptance.sec8_inventory_reference_hypotheses` — its hypotheses hold.
* `APosteriori.Acceptance.sec8_inventory_wellposed` — the reference is the unique exact
  discrete solution, and `sec8_inventory_wellposed_hypotheses` — its hypotheses hold at the
  reported costs.
* `APosteriori.Acceptance.sec8_inventory_continuous` — the continuous exact solution, and
  `sec8_inventory_continuous_hypotheses` — its hypotheses hold at the reported costs.
* `APosteriori.Acceptance.sec8_inventory_continuous_wellposed` — the continuous system is
  well posed, and `sec8_inventory_continuous_wellposed_hypotheses` — its hypotheses hold.
-/

open MeasureTheory ProbabilityTheory Filter

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori MVFBSDEJ.Acceptance APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori LevyStochCalc.Driver

universe u v w

/-- §8.2.4, the exact discrete reference of the inventory benchmark. -/
theorem sec8_inventory_reference : APosteriori.PaperSpec.sec8_inventory_reference.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n κ abar R Q Qbar QT QbarT σ₀ h₀ Pr Pb m Θ
    hR hQ hQbar hQT hQbarT hκ hκa hPl hPc hPbl hPbc hs hf hm0 hmc
  obtain rfl := eq_invRic_of_rec hPl hPc
  obtain rfl := eq_invRic_of_rec hPbl hPbc
  have hτ0 : 0 ≤ T / N := hτ.le
  have hmean : ∀ k a, ∫ ω, (Θ.fwd a).X k ω ∂P = m k a := by
    intro k a
    induction k using Fin.induction with
    | zero => exact (hm0 a).symm
    | succ i ih =>
      rw [HVecTuple.integral_X_succ_inventory hR hQ hQbar hQT hQbarT hκ hκa hs hf i a,
        ih, hmc i a]
      rfl
  refine ⟨fun i => ⟨invRic_denom_pos hR hQ hQT hκ hτ0 i.succ,
      invRic_denom_pos hR hQbar hQbarT hκa hτ0 i.succ⟩, hmean, fun k c => ?_,
    fun i c => HVecTuple.Z_apply_ae_inventory hR hQ hQT hκ hs hf i c,
    fun k c => HVecTuple.M_ae_eq_zero_inventory hR hQ hQT hκ hs hf c k⟩
  have h := (HVecTuple.Y_ae_eq_inventory hR hQ hQbar hQT hQbarT hκ hκa hs hf k c).2
  simp only [hmean] at h
  exact h

/-- **The hypotheses of §8.2.4 hold at the reported costs.** Over a probability space carrying a
Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`: the inventory benchmark
at `n = 1`, `κ = 1/2`, `ā = 3/10`, `R = 1`, `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10`,
`σ₀ = h₀ = 1/2` has, on grids of every fineness (all with `1 + κτ > 0` and `1 + (κ + ā)τ > 0`),
an exact discrete solution started at `X₀ = 1`, together with solutions of the three printed
recursions. -/
theorem sec8_inventory_reference_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P),
      ∀ τ₀ > 0, ∃ (N : ℕ) (_ : NeZero N) (hτ : 0 < (1 : ℝ) / N), (1 : ℝ) / N ≤ τ₀
        ∧ 0 < 1 + 1 / 2 * (1 / (N : ℝ)) ∧ 0 < 1 + (1 / 2 + 3 / 10) * (1 / (N : ℝ))
        ∧ ∃ (Pr Pb : Fin (N + 1) → ℝ) (m : Fin (N + 1) → Fin 1 → ℝ)
          (Θ : HVecTuple (levyL2GridDriversEnl ⊥ D bot_le hind₀ hτ N) 1 1),
          Pr (Fin.last N) = 9 / 10
          ∧ (∀ i : Fin N, Pr i.castSucc = ((1 - 1 / 2 * (1 / (N : ℝ))) * Pr i.succ + 1 / N * 1)
              / (1 + 1 / 2 * (1 / (N : ℝ)) + 1 / N * Pr i.succ / 1))
          ∧ Pb (Fin.last N) = 7 / 10
          ∧ (∀ i : Fin N, Pb i.castSucc
              = ((1 - (1 / 2 + 3 / 10) * (1 / (N : ℝ))) * Pb i.succ + 1 / N * (4 / 5))
                / (1 + (1 / 2 + 3 / 10) * (1 / (N : ℝ)) + 1 / N * Pb i.succ / 1))
          ∧ Θ.IsScheme
          ∧ Θ.Follows (inventoryCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) (3 / 10) 1 1 (4 / 5)
              (9 / 10) (7 / 10) (EuclideanSpace.single (0, 0) (1 / 2))
              (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))) 1
          ∧ (∀ a, m 0 a = ∫ ω, (Θ.fwd a).X 0 ω ∂P)
          ∧ (∀ (i : Fin N) a, m i.succ a
              = m i.castSucc a * (1 - 1 / N * (1 / 2 + 3 / 10 + Pb i.castSucc / 1)))
          ∧ ∀ a, (Θ.fwd a).X 0 = fun _ => 1 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  refine ⟨Ω, inferInstance, P, inferInstance, D, hind₀, fun τ₀ hτ₀ => ?_⟩
  have hτ₁0 := Spec.apostMesh_inventory_pos (n := 1) one_pos zero_le_one one_pos
    (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 9 / 10)
    (by norm_num : (0 : ℝ) < 7 / 10)
    (max (inventoryLip (1 / 2) (3 / 10) 1 1 (4 / 5)) (inventoryLipT (9 / 10) (7 / 10)))
  set τ₁ := apostMesh (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (max (inventoryLip (1 / 2) (3 / 10) 1 1 (4 / 5)) (inventoryLipT (9 / 10) (7 / 10))) 1
    (min (9 / 10) (7 / 10)) 0 (min 1 (4 / 5)) with hτ₁
  have hmin : 0 < min τ₀ τ₁ := lt_min hτ₀ hτ₁0
  obtain ⟨N, hN'⟩ := exists_nat_gt (1 / min τ₀ τ₁)
  have hNpos : (0 : ℝ) < N := (one_div_pos.mpr hmin).trans hN'
  haveI : NeZero N := ⟨by exact_mod_cast hNpos.ne'⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  have hτs := ((one_div_lt hmin hNpos).mp hN').le
  obtain ⟨Θ, hs, hf, h0, -, -⟩ := Spec.wellPosed_two_sided_inventory (κ := 1 / 2) (abar := 3 / 10)
    (R := 1) (Q := 1) (Qbar := 4 / 5) (QT := 9 / 10) (QbarT := 7 / 10)
    (σ₀ := EuclideanSpace.single (0, 0) (1 / 2))
    (h₀ := Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
    (ξ₀ := fun _ => WithLp.toLp 2 fun _ => (1 : ℝ)) D bot_le hind₀ one_pos hτ zero_le_one one_pos
    (by norm_num) (by norm_num) (by norm_num) stronglyMeasurable_const (memLp_const _)
    (hτs.trans (min_le_right _ _))
  let m : Fin (N + 1) → Fin 1 → ℝ := fun k =>
    Fin.induction (motive := fun _ => Fin 1 → ℝ) (fun _ => 1)
      (fun i mi a => mi a * (1 - 1 / N * (1 / 2 + 3 / 10
        + invRic (1 / 2 + 3 / 10) 1 (4 / 5) (7 / 10) (1 / (N : ℝ)) N i.castSucc / 1))) k
  refine ⟨N, inferInstance, hτ, hτs.trans (min_le_left _ _), by positivity, by positivity,
    invRic (1 / 2) 1 1 (9 / 10) (1 / (N : ℝ)) N, invRic (1 / 2 + 3 / 10) 1 (4 / 5) (7 / 10)
      (1 / (N : ℝ)) N, m, Θ, invRic_last, fun i => invRic_castSucc i, invRic_last,
    fun i => invRic_castSucc i, hs, hf, fun a => ?_, fun i a => ?_, fun a => ?_⟩
  · rw [show (Θ.fwd a).X 0 = fun _ => (1 : ℝ) from h0 a]
    simp [m]
  · simp only [m, Fin.induction_succ]
  · exact h0 a

/-- §8.2.4, the reference is the unique exact discrete solution. -/
theorem sec8_inventory_wellposed : APosteriori.PaperSpec.sec8_inventory_wellposed.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T N _ hτ n κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hR hQ
    hQbar hQT hQbarT hκ hκa hξ hξm
  have hξm' : ∀ a, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] (ξ₀ a) :=
    fun a => by
      rw [levyL2GridDriversEnl_ℱ_zero]
      exact hξm a
  refine ⟨InventoryRef.tuple _ κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hξ hξm',
    InventoryRef.isScheme_tuple hR hQ hQbar hQT hQbarT hκ hκa hξ hξm',
    InventoryRef.follows_tuple hξ hξm' T, fun a => InventoryRef.tuple_fwd_X_zero hξ hξm' a,
    fun Θ' hs' hf' h0' => ?_⟩
  exact HVecTuple.ae_eq_of_inventory hR hQ hQbar hQT hQbarT hκ hκa
    (InventoryRef.isScheme_tuple hR hQ hQbar hQT hQbarT hκ hκa hξ hξm')
    (InventoryRef.follows_tuple hξ hξm' T) hs' hf' fun a => (h0' a).trans
      (EventuallyEq.of_eq (InventoryRef.tuple_fwd_X_zero hξ hξm' a).symm)

/-- **The hypotheses of the uniqueness hold at the reported costs.** The costs `κ = 1/2`,
`ā = 3/10`, `R = 1`, `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10` meet the sign conditions,
every grid `τ = 1/N` of `T = 1` has `1 + κτ > 0` and `1 + (κ + ā)τ > 0`, and over a probability
space carrying a Lévy driver the initial datum `1` is square integrable and measurable for the
trivial σ-algebra, hence for every `ℱ₀`. -/
theorem sec8_inventory_wellposed_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 4 / 5 ∧ (0 : ℝ) ≤ 9 / 10 ∧ (0 : ℝ) ≤ 7 / 10
      ∧ (∀ N : ℕ, 0 < 1 + 1 / 2 * (1 / (N : ℝ)) ∧ 0 < 1 + (1 / 2 + 3 / 10) * (1 / (N : ℝ)))
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))),
        MemLp (fun _ : Ω => (1 : ℝ)) 2 P ∧ StronglyMeasurable[⊥] (fun _ : Ω => (1 : ℝ)) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun N => ⟨by positivity, by positivity⟩, Ω, inferInstance, P, inferInstance, D, memLp_const 1,
    stronglyMeasurable_const⟩

/-- A solution of the inventory benchmark in `ℍ²`, for `T ≥ 0`, is a solution in the sense of
`WellPosedness.Existence.PaperSolutionEnl`. -/
theorem inventory_paperSolutionEnl_of_solution {Ω : Type u} {𝒢₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P] {d n : ℕ}
    {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
    {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T κ abar R Q Qbar QT QbarT : ℝ}
    {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)} {X Y : Fin n → ℝ → Ω → ℝ}
    {Z : Fin n → ℝ → Ω → Fin d → ℝ} {U : Fin n → ℝ → Ω → E → ℝ} (hT : 0 ≤ T)
    (h : MVFBSDEJ.PaperSpec.Solution D h𝒢₀ hind₀ T
        (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀)
      ξ₀ X Y Z U) :
    ∃ γ : Fin n → ℝ → Ω → E → ℝ,
      MVFBSDEJ.WellPosedness.Existence.PaperSolutionEnl D h𝒢₀ hind₀ T
        (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) (fun i ω => ξ₀ ω i) X Y Z U γ := by
  have h23 : MVFBSDEJ.WellPosedness.Spec.Assumption23
      (MVFBSDEJ.WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀) P T
      (max (inventoryLip κ abar R Q Qbar) (inventoryLipT QT QbarT))
      (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) :=
    MVFBSDEJ.WellPosedness.Spec.assumption23_iff.mpr
      ⟨inventoryLip_nonneg.trans (le_max_left _ _), diagonalLipschitzH_inventory (le_max_left _ _),
        terminalLipschitz_inventory (le_max_right _ _)⟩
  exact (MVFBSDEJ.Acceptance.Solution.paperSolutionEnl hT (Spec.jointBorel_inventory T)
    (MVFBSDEJ.WellPosedness.Spec.originValues_iff_coeffOrigin.mpr (coeffOrigin_inventory T))
    h23 h).1

/-- §8.2.4, the continuous exact solution of the inventory benchmark. -/
theorem sec8_inventory_continuous : APosteriori.PaperSpec.sec8_inventory_continuous.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T n κ abar R Q Qbar QT QbarT σ₀ h₀ hT hR hQ hQbar
    hQT hQbarT
  refine ⟨?_, fun Pr Pb hPrT hPbT hder ξ₀ X Y Z U hsol => ?_⟩
  · obtain ⟨Pr, hPrT, hPr⟩ := exists_riccati (k := κ) (T := T) hR hQ hQT
    obtain ⟨Pb, hPbT, hPb⟩ := exists_riccati (k := κ + abar) (T := T) hR hQbar hQbarT
    exact ⟨Pr, Pb, hPrT, hPbT, fun t ht => ⟨hPr t ht, hPb t ht⟩⟩
  · obtain ⟨γ, hp⟩ := inventory_paperSolutionEnl_of_solution hT.le hsol
    exact SolutionSEnl.inventory_reference (hind₀ := hind₀) (solutionS_of_paperSolution hp) hT hPrT
      (fun t ht => (hder t ht).1) hPbT (fun t ht => (hder t ht).2)

/-- §8.2.4, the continuous inventory system is well posed. -/
theorem sec8_inventory_continuous_wellposed :
    APosteriori.PaperSpec.sec8_inventory_continuous_wellposed.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ d D h𝒢₀ hind₀ T n κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hd hn hT hR
    hQ hQbar hQT hQbarT hξ hξm
  obtain ⟨hJ, h22, h23, h25, -, -, -⟩ := Spec.inventory_assumptionsB
    (ℱ := MVFBSDEJ.WellPosedness.Enlarged.enlJoint 𝒢₀ D h𝒢₀) (P := P) (ν := ν) (κ := κ)
    (abar := abar) (σ₀ := σ₀) (h₀ := h₀) hT hR.le hQ hQbar hQT hQbarT
    (hξm.mono (MVFBSDEJ.WellPosedness.Enlarged.le_enlJoint_zero (𝒢₀ := 𝒢₀) (D := D)
      (h𝒢₀ := h𝒢₀))) hξ
  exact MVFBSDEJ.Acceptance.thm_cwp 𝒢₀ ν n n d P D h𝒢₀ hind₀ hn hn hd T hT _ _ _ _ 1 _ ξ₀ hJ h22 h23
    MVFBSDEJ.WellPosedness.Existence.rank_one_eq_min h25

/-- **The hypotheses of the continuous well-posedness hold.** For `d = n = 1`, `T = 1`, `R = 1`
and the reported costs `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10`, the sign conditions hold,
and over a probability space carrying a Lévy driver with `𝒢₀ = ⊥` the initial datum `1` is square
integrable and `𝒢₀`-measurable. -/
theorem sec8_inventory_continuous_wellposed_hypotheses :
    (0 : ℕ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 / 5 ∧ (0 : ℝ) < 9 / 10
      ∧ (0 : ℝ) < 7 / 10
      ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (_ : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))),
        MemLp (fun _ : Ω => (WithLp.toLp 2 fun _ => (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) 2 P
          ∧ StronglyMeasurable[⊥]
            (fun _ : Ω => (WithLp.toLp 2 fun _ => (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Ω, inferInstance, P, inferInstance, D, memLp_const _, stronglyMeasurable_const⟩

/-- **The hypotheses of the continuous exact solution hold at the reported costs.** Over a
probability space carrying a Lévy driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and
`T = 1`: at `n = 1`, `κ = 1/2`, `ā = 3/10`, `R = 1`, `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`,
`Q̄_T = 7/10`, `σ₀ = h₀ = 1/2`, the sign conditions hold, the two Riccati equations have solutions
on `[0, 1]`, and the inventory benchmark has a solution started at `X₀ = 1`. -/
theorem sec8_inventory_continuous_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P),
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 / 5 ∧ (0 : ℝ) ≤ 9 / 10
      ∧ (0 : ℝ) ≤ 7 / 10
      ∧ ∃ (Pr Pb : ℝ → ℝ) (X Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        Pr 1 = 9 / 10 ∧ Pb 1 = 7 / 10
        ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt Pr (2 * (1 / 2) * Pr t + Pr t ^ 2 / 1 - 1) (Set.Icc 0 1) t
            ∧ HasDerivWithinAt Pb (2 * (1 / 2 + 3 / 10) * Pb t + Pb t ^ 2 / 1 - 4 / 5)
              (Set.Icc 0 1) t)
        ∧ MVFBSDEJ.PaperSpec.Solution D bot_le hind₀ 1
          (inventoryCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) (3 / 10) 1 1 (4 / 5) (9 / 10) (7 / 10)
            (EuclideanSpace.single (0, 0) (1 / 2))
            (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2))))
          (fun _ => WithLp.toLp 2 fun _ => 1) X Y Z U := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨Pr, hPrT, hPr⟩ := exists_riccati (k := 1 / 2) (T := 1) one_pos one_pos
    (by norm_num : (0 : ℝ) ≤ 9 / 10)
  obtain ⟨Pb, hPbT, hPb⟩ := exists_riccati (k := 1 / 2 + 3 / 10) (T := 1) one_pos
    (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) ≤ 7 / 10)
  obtain ⟨⟨X, Y, Z, U, hsol⟩, -⟩ := sec8_inventory_continuous_wellposed ⊥ _ P D bot_le hind₀ 1
    (1 / 2) (3 / 10) 1 1 (4 / 5) (9 / 10) (7 / 10) (EuclideanSpace.single (0, 0) (1 / 2))
    (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
    (fun _ => WithLp.toLp 2 fun _ => 1) one_pos one_pos one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (memLp_const _) stronglyMeasurable_const
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, one_pos, one_pos, one_pos, by norm_num,
    by norm_num, by norm_num, Pr, Pb, X, Y, Z, U, hPrT, hPbT, fun t ht => ⟨hPr t ht, hPb t ht⟩,
    hsol⟩

end APosteriori.Acceptance
