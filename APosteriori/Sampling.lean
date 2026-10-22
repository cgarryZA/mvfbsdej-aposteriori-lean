/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.PaperWeakS2
import APosteriori.Channels
import APosteriori.CellAverage
import APosteriori.Grid
import APosteriori.WellPosedness.Stability.Sub
import APosteriori.WellPosedness.Stability.ForcingYoung

/-!
# Grid sampling of a solution

Definition 5.2 of the a-posteriori paper samples a solution `Θ = (X, Y, Z, U)` on the uniform grid
`t_i = i τ`, `τ = T / N`: the node values `X̌_i = X_{t_i}`, `Y̌_i = Y_{t_i}`, and the conditional
cell averages

`Ž_i = τ⁻¹ 𝔼[∫_{t_i}^{t_{i+1}} Z_s ds | ℱ_{t_i}] ∈ ℝ^{m×d}`,
`Ǔ_i = τ⁻¹ 𝔼[∫_{t_i}^{t_{i+1}} U_s ds | ℱ_{t_i}] ∈ L²(ν; ℝᵐ)`.

`Ǔ_i` is the conditional expectation of an `L²(ν; ℝᵐ)`-valued random variable, the Bochner
integral of the jump channel `uFib ν U` over the cell. Each of the four is a square-integrable
random variable, strongly measurable for `ℱ_{t_i}`.

## Main definitions

* `zCell`, `uCell` — the conditional cell averages `Ž_i`, `Ǔ_i`.

## Main statements

* `stronglyMeasurable_zCell`, `memLp_zCell`, `stronglyMeasurable_uCell`, `memLp_uCell` — `Ž_i`
  and `Ǔ_i` are square integrable and strongly `ℱ_{t_i}`-measurable.
* `stronglyMeasurable_stateVec_X`, `stronglyMeasurable_stateVec_Y` — the states are adapted.
* `memLp_stateVec_X`, `memLp_stateVec_Y` — for a solution in `ℍ²_weak`, the states are square
  integrable at every time of the horizon, in particular at the nodes.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.BrownianPoisson
  LevyStochCalc LevyStochCalc.BSDEJ.Solves

universe u v w

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {E : Type v} [MeasurableSpace E] {n m d : ℕ}

/-- The conditional cell average `Ž_i = τ⁻¹ 𝔼[∫_{t_i}^{t_{i+1}} Z_s ds | ℱ_{t_i}]` of the Brownian
integrand on the `i`-th cell of the uniform grid with `N` steps on `[0, T]`. -/
noncomputable def zCell (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (T : ℝ) (N : ℕ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (i : ℕ) : Ω → EuclideanSpace ℝ (Fin m × Fin d) :=
  cellAvg ℱ P (zMat Z) (gridPt T N i) (gridPt T N (i + 1))

/-- The conditional cell average `Ǔ_i = τ⁻¹ 𝔼[∫_{t_i}^{t_{i+1}} U_s ds | ℱ_{t_i}] ∈ L²(ν; ℝᵐ)` of
the jump integrand on the `i`-th cell of the uniform grid with `N` steps on `[0, T]`. -/
noncomputable def uCell (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (ν : Measure E) (T : ℝ) (N : ℕ)
    (U : Fin m → ℝ → Ω → E → ℝ) (i : ℕ) : Ω → Lp (EuclideanSpace ℝ (Fin m)) 2 ν :=
  cellAvg ℱ P (uFib ν U) (gridPt T N i) (gridPt T N (i + 1))

section Cells

variable {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {ν : Measure E} {T : ℝ} {N i : ℕ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ}

omit [MeasurableSpace E] in
/-- `Ž_i` is strongly `ℱ_{t_i}`-measurable. -/
theorem stronglyMeasurable_zCell :
    StronglyMeasurable[ℱ (gridPt T N i)] (zCell ℱ P T N Z i) :=
  stronglyMeasurable_cellAvg

/-- `Ǔ_i` is strongly `ℱ_{t_i}`-measurable. -/
theorem stronglyMeasurable_uCell :
    StronglyMeasurable[ℱ (gridPt T N i)] (uCell ℱ P ν T N U i) :=
  stronglyMeasurable_cellAvg

/-- The energy of a process on a grid cell is at most its energy on the horizon. -/
theorem lintegral_cell_le_horizon {H : Type*} [NormedAddCommGroup H] (hT : 0 ≤ T) (hi : i < N)
    (V : Ω → ℝ → H) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P :=
  lintegral_mono fun _ => lintegral_mono_set (Icc_gridPt_subset hT hi)

/-- For a tuple in `ℍ²_weak`, `Ž_i` is square integrable. -/
theorem memLp_zCell (h : PaperWeakTuple ℱ P ν T X Y Z U) (hT : 0 ≤ T) (hi : i < N) :
    MemLp (zCell ℱ P T N Z i) 2 P :=
  memLp_cellAvg (stronglyMeasurable_zMat_of_tuple h)
    ((lintegral_cell_le_horizon hT hi _).trans_lt (zMat_energy_lt_top h))

/-- For a tuple in `ℍ²_weak`, `Ǔ_i` is square integrable. -/
theorem memLp_uCell [MeasurableSpace.CountablyGenerated E] [SigmaFinite ν]
    (h : PaperWeakTuple ℱ P ν T X Y Z U) (hT : 0 ≤ T) (hi : i < N) :
    MemLp (uCell ℱ P ν T N U i) 2 P :=
  memLp_cellAvg (stronglyMeasurable_uFib_of_tuple h)
    ((lintegral_cell_le_horizon hT hi _).trans_lt (uFib_energy_lt_top h))

omit [MeasurableSpace E] in
/-- The state of an adapted process at a time `t` of the horizon is strongly
`ℱ_t`-measurable. -/
theorem stronglyMeasurable_stateVec {k : ℕ} {V : Fin k → ℝ → Ω → ℝ} {t : ℝ}
    (hV : ∀ i, Measurable[ℱ t] (V i t)) : StronglyMeasurable[ℱ t] (stateVec V t) := by
  letI : MeasurableSpace Ω := ℱ t
  exact ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hV)).stronglyMeasurable

/-- The node value `X_{t_i}` of a tuple in `ℍ²_weak` is strongly `ℱ_{t_i}`-measurable. -/
theorem stronglyMeasurable_stateVec_X (h : PaperWeakTuple ℱ P ν T X Y Z U) (hT : 0 ≤ T)
    (hi : i ≤ N) : StronglyMeasurable[ℱ (gridPt T N i)] (stateVec X (gridPt T N i)) :=
  stronglyMeasurable_stateVec fun k => h.X_adapted k _ ⟨gridPt_nonneg hT N i, gridPt_le hT hi⟩

/-- The node value `Y_{t_i}` of a tuple in `ℍ²_weak` is strongly `ℱ_{t_i}`-measurable. -/
theorem stronglyMeasurable_stateVec_Y (h : PaperWeakTuple ℱ P ν T X Y Z U) (hT : 0 ≤ T)
    (hi : i ≤ N) : StronglyMeasurable[ℱ (gridPt T N i)] (stateVec Y (gridPt T N i)) :=
  stronglyMeasurable_stateVec fun k => h.Y_adapted k _ ⟨gridPt_nonneg hT N i, gridPt_le hT hi⟩

end Cells

section Nodes

omit [MeasurableSpace E] in
/-- A state with square-integrable coordinates is square integrable. -/
theorem memLp_stateVec {P : Measure Ω} {k : ℕ} {V : Fin k → ℝ → Ω → ℝ} {t : ℝ}
    (hV : ∀ i, MemLp (V i t) 2 P) : MemLp (stateVec V t) 2 P := by
  have hm : AEStronglyMeasurable (stateVec V t) P :=
    ((WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.mpr fun i =>
      (hV i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  refine memLp_two_of_lintegral_enorm_sq_lt_top hm ?_
  simp_rw [enorm_stateVec_sq]
  rw [lintegral_finsetSum' _ fun i _ =>
    ((hV i).aestronglyMeasurable.enorm.pow_const 2)]
  exact ENNReal.sum_lt_top.mpr fun i _ => lintegral_enorm_sq_lt_top (hV i)

variable {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ} {C : Coeffs ν n m d}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}

/-- **The forward state of a solution in `ℍ²_weak` is square integrable at every time of the
horizon**, for `T > 0`: the forward identity writes `X_t` as `ξ₀` plus square-integrable
integrals. -/
theorem memLp_X_of_solution (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin n) : MemLp (X i t) 2 P := by
  obtain ⟨M, hMae, -, hid⟩ := h.fwd i
  have hM : MemLp (M t) 2 P :=
    (memLp_multidimStochasticIntegral _ _ _ _ t).ae_eq (hMae t ht).symm
  have hN := Poisson.Compensated.stochasticIntegral_memLp D.N ℱ hℱN
    (fun ω' s e => jumpProc T γ i s ω' e) (h.γ_meas i) (h.γ_prog i)
    (marked_sq_int_global_of_vanishing (fun ω s e hs => jumpProc_of_notMem hs i ω e) (h.γ_sq i))
    t
  refine ((((h.memLp_initial hT i).add (memLp_setIntegral_Icc_zero (h.b_meas i) (h.b_sq i)
    ht)).add hM).add hN).ae_eq ?_
  filter_upwards [hid] with ω hω
  simp only [Pi.add_apply]
  rw [hω t ht]

/-- **The backward state of a solution in `ℍ²_weak` is square integrable at every time of the
horizon**, for `T > 0`: the backward identity writes `Y_t` as `g(X_T, Law X_T)` plus
square-integrable integrals. -/
theorem memLp_Y_of_solution (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin m) : MemLp (Y k t) 2 P := by
  obtain ⟨M, hMae, -, hid⟩ := h.bwd k
  have hTm : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) T, MemLp (M s) 2 P := fun s hs =>
    (memLp_multidimStochasticIntegral _ _ _ _ s).ae_eq (hMae s hs).symm
  have hN := fun s => Poisson.Compensated.stochasticIntegral_memLp D.N ℱ hℱN
    (fun ω' s e => U k s ω' e)
    ((h.U_pred k).mono (Probability.markedPredictableSigma_le ℱ ν) le_rfl)
    (h.U_pred k).markedProgressivelyMeasurable
    (marked_sq_int_global_of_vanishing (h.U_vanish k) (h.U_sq k)) s
  refine ((((h.memLp_terminal hT k).add (memLp_setIntegral_Icc_horizon (h.f_meas k) (h.f_sq k)
    ht)).sub ((hM T hTm).sub (hM t ht))).sub ((hN T).sub (hN t))).ae_eq ?_
  filter_upwards [hid] with ω hω
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hω t ht]

/-- **The node value `X_{t_i}` of a solution in `ℍ²_weak` is square integrable**, for `T > 0`,
as is the state at every time of the horizon. -/
theorem memLp_stateVec_X (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : MemLp (stateVec X t) 2 P :=
  memLp_stateVec fun i => memLp_X_of_solution h hT ht i

/-- **The node value `Y_{t_i}` of a solution in `ℍ²_weak` is square integrable**, for `T > 0`,
as is the state at every time of the horizon. -/
theorem memLp_stateVec_Y (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : MemLp (stateVec Y t) 2 P :=
  memLp_stateVec fun k => memLp_Y_of_solution h hT ht k

end Nodes

end APosteriori
