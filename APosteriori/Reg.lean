/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellPythagoras
import APosteriori.Sampling

/-!
# The path-regularity modulus

For a solution `Θ = (X, Y, Z, U)` and the uniform grid `t_i = i τ`, `τ = T / N`, the
path-regularity modulus (6.2) of the a-posteriori paper is

`Reg(τ) = max_{0 ≤ i < N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t − X_{t_i}|² + 𝔼|Y_t − Y_{t_i}|²)`
`       + ∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²_{L²(ν)}) ds`,

with `Ž_i`, `Ǔ_i` the conditional cell averages of Definition 6.2. It is valued in `[0, ∞]`,
indexed by the number of steps `N`, and split into its state part `regState` and its integrand
part `regIntegrand`. The integrand part is the sum of the cell defects
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds` of the two integrand channels.

`Reg` is finite for a solution in the class `𝒮` of the paper, whose states satisfy
`sup_{t ≤ T} 𝔼|X_t|² < ∞`, `sup_{t ≤ T} 𝔼|Y_t|² < ∞`: by Pythagoras each cell defect is at most
the energy of the channel.

## Main definitions

* `cellDefect` — `∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds` for a process `V`.
* `regState`, `regIntegrand`, `reg` — the parts of `Reg(T / N)` and `Reg(T / N)` itself.

## Main statements

* `cellDefect_le` — the cell defect is at most the energy on the horizon.
* `regIntegrand_eq` — the integrand part is the sum of the cell defects of `Z` and `U`.
* `reg_lt_top` — `Reg` is finite for a tuple in `𝒮`.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E] {n m d : ℕ}

/-- The cell defect `∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds` of a process `V` on the
uniform grid with `N` steps on `[0, T]`, with `V̌_i` the conditional cell average. -/
noncomputable def cellDefect {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (T : ℝ) (N : ℕ) (V : Ω → ℝ → H) :
    ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    ‖V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂volume ∂P

/-- The state part `max_{i < N} sup_{t ∈ [t_i, t_{i+1}]} (𝔼|X_t − X_{t_i}|² + 𝔼|Y_t − Y_{t_i}|²)`
of the path-regularity modulus. -/
noncomputable def regState (P : Measure Ω) (T : ℝ) (N : ℕ) (X : Fin n → ℝ → Ω → ℝ)
    (Y : Fin m → ℝ → Ω → ℝ) : ℝ≥0∞ :=
  ⨆ i ∈ Finset.range N, ⨆ t ∈ Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    (∫⁻ ω, ‖stateVec X t ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
      + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P)

/-- The integrand part
`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²_{L²(ν)}) ds` of the path-regularity
modulus. -/
noncomputable def regIntegrand (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (ν : Measure E) (T : ℝ)
    (N : ℕ) (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    (‖zMat Z ω s - zCell ℱ P T N Z i ω‖ₑ ^ 2 + ‖uFib ν U ω s - uCell ℱ P ν T N U i ω‖ₑ ^ 2)
      ∂volume ∂P

/-- **The path-regularity modulus** `Reg(τ)` on the uniform grid with `N` steps, `τ = T / N`, of
the solution `(X, Y, Z, U)`. -/
noncomputable def reg (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (ν : Measure E) (T : ℝ) (N : ℕ)
    (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ) (Z : Fin m → ℝ → Ω → Fin d → ℝ)
    (U : Fin m → ℝ → Ω → E → ℝ) : ℝ≥0∞ :=
  regState P T N X Y + regIntegrand ℱ P ν T N Z U

section CellDefect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ} {N : ℕ} {V : Ω → ℝ → H}

omit [CompleteSpace H] in
/-- The integrand of a cell defect is jointly measurable. -/
theorem measurable_cellDefect_integrand (hV : StronglyMeasurable (Function.uncurry V)) (a b : ℝ) :
    Measurable fun p : Ω × ℝ => ‖V p.1 p.2 - cellAvg ℱ P V a b p.1‖ₑ ^ 2 :=
  ((hV.sub ((stronglyMeasurable_cellAvg.mono (ℱ.le a)).comp_measurable
    measurable_fst)).enorm).pow_const 2

/-- **The cell defect is at most the energy on the horizon**: for `T ≥ 0` and `V` jointly
strongly measurable of finite energy on `[0, T]`,
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ 𝔼 ∫_0^T ‖V_s‖² ds`. -/
theorem cellDefect_le [IsFiniteMeasure P] (hT : 0 ≤ T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    cellDefect ℱ P T N V ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cellDefect]
  have hcell : ∀ i ∈ Finset.range N,
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 ∂volume ∂P := by
    intro i hi
    have h := lintegral_cell_sq_le (ℱ := ℱ) hV
      ((lintegral_cell_le_horizon hT (Finset.mem_range.mp hi) V).trans_lt hq)
      (A := fun _ => (0 : H)) stronglyMeasurable_const.aestronglyMeasurable (memLp_const 0)
    simpa only [sub_zero] using h
  have hm : ∀ i, Measurable fun ω =>
      ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 := fun i =>
    (hV.enorm.pow_const 2).lintegral_prod_right'
  refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
  rw [← lintegral_finsetSum' _ fun i _ => (hm i).aemeasurable]
  refine lintegral_congr fun ω => ?_
  exact sum_setLIntegral_cells hT hN.ne' _

end CellDefect

section Solution

variable {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {ν : Measure E} {T : ℝ} {N : ℕ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ}

/-- **The integrand part is the sum of the cell defects** of the two integrand channels. -/
theorem regIntegrand_eq [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν]
    (h : PaperWeakTuple ℱ P ν T X Y Z U) :
    regIntegrand ℱ P ν T N Z U = cellDefect ℱ P T N (zMat Z) + cellDefect ℱ P T N (uFib ν U) := by
  rw [regIntegrand, cellDefect, cellDefect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz := measurable_cellDefect_integrand (ℱ := ℱ) (P := P)
    (stronglyMeasurable_zMat_of_tuple h) (gridPt T N i) (gridPt T N (i + 1))
  have hu := measurable_cellDefect_integrand (ℱ := ℱ) (P := P)
    (stronglyMeasurable_uFib_of_tuple h) (gridPt T N i) (gridPt T N (i + 1))
  rw [← lintegral_add_left hz.lintegral_prod_right']
  refine lintegral_congr fun ω => ?_
  exact lintegral_add_left (hz.comp measurable_prodMk_left) _

/-- **The state part is finite** for states with `sup_{t ≤ T} 𝔼|X_t|² < ∞` and
`sup_{t ≤ T} 𝔼|Y_t|² < ∞`, measurable at every time of the horizon. -/
theorem regState_lt_top (hT : 0 ≤ T)
    (hXm : ∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (stateVec X t) P)
    (hYm : ∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (stateVec Y t) P)
    (hX : ⨆ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P < ⊤)
    (hY : ⨆ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P < ⊤) :
    regState P T N X Y < ⊤ := by
  set KX := ⨆ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P
  set KY := ⨆ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P
  have hinc : ∀ {k : ℕ} {V : Fin k → ℝ → Ω → ℝ} (K : ℝ≥0∞),
      (∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (stateVec V t) P) →
      (∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec V t ω‖ₑ ^ 2 ∂P ≤ K) →
      ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
        ∫⁻ ω, ‖stateVec V t ω - stateVec V t' ω‖ₑ ^ 2 ∂P ≤ 4 * K := by
    intro k V K hm hK t ht t' ht'
    calc ∫⁻ ω, ‖stateVec V t ω - stateVec V t' ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (2 * ‖stateVec V t ω‖ₑ ^ 2 + 2 * ‖stateVec V t' ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          exact enorm_sub_sq_le _ _
      _ = 2 * ∫⁻ ω, ‖stateVec V t ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖stateVec V t' ω‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left' (((hm t ht).enorm.pow_const 2).const_mul 2),
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * K + 2 * K := by gcongr <;> [exact hK t ht; exact hK t' ht']
      _ = 4 * K := by ring
  have hbX : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P ≤ KX := fun t ht =>
    le_iSup₂ (f := fun t (_ : t ∈ Set.Icc 0 T) => ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P) t ht
  have hbY : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P ≤ KY := fun t ht =>
    le_iSup₂ (f := fun t (_ : t ∈ Set.Icc 0 T) => ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P) t ht
  have hbound : regState P T N X Y ≤ 4 * KX + 4 * KY := by
    refine iSup₂_le fun i hi => iSup₂_le fun t ht => ?_
    have hi' := Finset.mem_range.mp hi
    have htT : t ∈ Set.Icc 0 T := Icc_gridPt_subset hT hi' ht
    have hti : gridPt T N i ∈ Set.Icc 0 T := ⟨gridPt_nonneg hT N i, gridPt_le hT hi'.le⟩
    exact add_le_add (hinc KX hXm hbX t htT _ hti) (hinc KY hYm hbY t htT _ hti)
  have h4 : (4 : ℝ≥0∞) < ⊤ := by norm_num
  exact hbound.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top h4 hX,
    ENNReal.mul_lt_top h4 hY⟩)

/-- **The path-regularity modulus is finite** for a tuple in the class `𝒮` of the a-posteriori
paper: `X, Y` adapted with `sup_{t ≤ T} 𝔼|X_t|² < ∞`, `sup_{t ≤ T} 𝔼|Y_t|² < ∞`, and `Z, U`
predictable of finite energy. -/
theorem reg_lt_top [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν] [IsFiniteMeasure P]
    (h : PaperWeakTuple ℱ P ν T X Y Z U) (hT : 0 ≤ T)
    (hX : ⨆ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P < ⊤)
    (hY : ⨆ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P < ⊤) :
    reg ℱ P ν T N X Y Z U < ⊤ := by
  have hXm : ∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (stateVec X t) P := fun t ht =>
    ((stronglyMeasurable_stateVec fun k => h.X_adapted k t ht).mono (ℱ.le t)).aestronglyMeasurable
  have hYm : ∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (stateVec Y t) P := fun t ht =>
    ((stronglyMeasurable_stateVec fun k => h.Y_adapted k t ht).mono (ℱ.le t)).aestronglyMeasurable
  refine ENNReal.add_lt_top.mpr ⟨regState_lt_top hT hXm hYm hX hY, ?_⟩
  rw [regIntegrand_eq h]
  exact ENNReal.add_lt_top.mpr
    ⟨(cellDefect_le hT (stronglyMeasurable_zMat_of_tuple h) (zMat_energy_lt_top h)).trans_lt
      (zMat_energy_lt_top h),
    (cellDefect_le hT (stronglyMeasurable_uFib_of_tuple h) (uFib_energy_lt_top h)).trans_lt
      (uFib_energy_lt_top h)⟩

end Solution

end APosteriori
