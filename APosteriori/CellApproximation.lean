/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CellPythagoras
import APosteriori.RegIntegrand

/-!
# First-order cell defects from approximation on finer grids

If the conditional cell averages of a square-integrable progressive process are approximated, on
finer and finer uniform grids, by adapted sequences whose increments are dominated in mean square
by those of bounded nondecreasing sequences, then the cell defect of the process on the grid of
step `τ` is of order `τ`.

## Main statements

* `cellDefect_le_of_tendsto` — the bound `2 C τ` of the cell defect.
* `lintegral_cell_le_of_tendsto` — the bound `2 C τ` of the energy of a cell.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] {T : ℝ} {V : Ω → ℝ → H}

/-- The increments of a sequence in `[0, ∞]` add up to at most its last value. -/
theorem sum_tsub_le (f : ℕ → ℝ≥0∞) (hf : Monotone f) (k : ℕ) :
    ∑ i ∈ Finset.range k, (f (i + 1) - f i) ≤ f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (add_le_add_left ih _).trans (add_tsub_cancel_of_le (hf k.le_succ)).le

/-- A sum over `N M` indices as a sum over `N` blocks of `M`. -/
theorem sum_range_mul_eq (f : ℕ → ℝ≥0∞) (N M : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, f (i * M + j)
      = ∑ l ∈ Finset.range (N * M), f l := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

/-- The integral over `[x_a, x_{a+M}]` is the sum of the integrals over the steps. -/
theorem setLIntegral_Icc_eq_sum {x : ℕ → ℝ} (hx : Monotone x) (f : ℝ → ℝ≥0∞) (a M : ℕ) :
    ∫⁻ s in Set.Icc (x a) (x (a + M)), f s
      = ∑ j ∈ Finset.range M, ∫⁻ s in Set.Icc (x (a + j)) (x (a + j + 1)), f s := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [← restrict_Ioc_eq_restrict_Icc]
    rw [← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
      Set.Ioc_union_Ioc_eq_Ioc (hx (Nat.le_add_right _ _)) (hx (Nat.le_succ _))]
    rfl

theorem gridPt_mul_mul (T : ℝ) (N i : ℕ) {M : ℕ} (hM : M ≠ 0) :
    gridPt T (N * M) (i * M) = gridPt T N i := by
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [gridPt, Nat.cast_mul]
  rcases eq_or_ne (N : ℝ) 0 with h | h
  · simp [h]
  · field_simp

omit [IsFiniteMeasure P] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem lintegral_cell_enorm_sub_sq_le (hV : StronglyMeasurable (Function.uncurry V)) (a b : ℝ)
    {A B : Ω → H} (hA : StronglyMeasurable A) (hB : StronglyMeasurable B) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s - B ω‖ₑ ^ 2 ∂volume ∂P
      ≤ 2 * ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s - A ω‖ₑ ^ 2 ∂volume ∂P
        + 2 * (ENNReal.ofReal (b - a) * ∫⁻ ω, ‖A ω - B ω‖ₑ ^ 2 ∂P) := by
  have hm : Measurable fun p : Ω × ℝ => ‖V p.1 p.2 - A p.1‖ₑ ^ 2 :=
    (hV.sub (hA.comp_measurable measurable_fst)).enorm.pow_const 2
  have hAB : Measurable fun ω => ‖A ω - B ω‖ₑ ^ 2 := (hA.sub hB).enorm.pow_const 2
  calc ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s - B ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, (2 * (∫⁻ s in Set.Icc a b, ‖V ω s - A ω‖ₑ ^ 2)
          + 2 * (ENNReal.ofReal (b - a) * ‖A ω - B ω‖ₑ ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        calc ∫⁻ s in Set.Icc a b, ‖V ω s - B ω‖ₑ ^ 2
            ≤ ∫⁻ s in Set.Icc a b, (2 * ‖V ω s - A ω‖ₑ ^ 2 + 2 * ‖A ω - B ω‖ₑ ^ 2) := by
              refine lintegral_mono fun s => ?_
              simpa using enorm_add_sq_le (V ω s - A ω) (A ω - B ω)
          _ = _ := by
              rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
                lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
              ring
    _ = _ := by
        rw [lintegral_add_left (hm.lintegral_prod_right'.const_mul 2),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul _ hAB]

/-- If the conditional cell averages of `V` are approximated on the uniform grids by `A^n_j`, known
at the left end points, then `V` is approximated by the step processes of the `A^n_j`. -/
theorem tendsto_sum_lintegral_cell (hT : 0 < T) (hV : StronglyMeasurable (Function.uncurry V))
    (hVp : LevyStochCalc.Probability.ProgressivelyMeasurable ℱ V)
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {A : ℕ → ℕ → Ω → H}
    (hA : ∀ n, n ≠ 0 → ∀ j ≤ n, StronglyMeasurable[ℱ (gridPt T n j)] (A n j))
    (hA2 : ∀ n, n ≠ 0 → ∀ j ≤ n, MemLp (A n j) 2 P)
    (hlim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ENNReal.ofReal (T / n)
      * ∫⁻ ω, ‖A n j ω - cellAvg ℱ P V (gridPt T n j) (gridPt T n (j + 1)) ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in
      Set.Icc (gridPt T n j) (gridPt T n (j + 1)), ‖V ω s - A n j ω‖ₑ ^ 2 ∂volume ∂P)
      atTop (𝓝 0) := by
  have h := (tendsto_cellDefect hT hV hVp hq).add hlim
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [cellDefect]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have := lintegral_cell_sq_eq (ℱ := ℱ) hV ((lintegral_mono fun ω => lintegral_mono_set
      (Set.Icc_subset_Icc (gridPt_nonneg hT.le n j) (gridPt_le hT.le hj'))).trans_lt hq)
    (hA n hn j hj'.le).aestronglyMeasurable (hA2 n hn j hj'.le)
  rw [gridPt_succ_sub] at this
  simp only [enorm_sub_rev (V _ _)]
  rw [this, add_comm]

/-- **The energy of one cell from fine approximation.** If moreover `𝔼‖A^n_j‖² ≤ C`, then the
energy of `V` on every cell of the grid of step `τ` is at most `2 C τ`. -/
theorem lintegral_cell_le_of_tendsto (hT : 0 < T) (hV : StronglyMeasurable (Function.uncurry V))
    (hVp : LevyStochCalc.Probability.ProgressivelyMeasurable ℱ V)
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {C : ℝ≥0∞}
    {A : ℕ → ℕ → Ω → H}
    (hA : ∀ n, n ≠ 0 → ∀ j ≤ n, StronglyMeasurable[ℱ (gridPt T n j)] (A n j))
    (hA2 : ∀ n, n ≠ 0 → ∀ j ≤ n, MemLp (A n j) 2 P)
    (hAC : ∀ n, n ≠ 0 → ∀ j ≤ n, ∫⁻ ω, ‖A n j ω‖ₑ ^ 2 ∂P ≤ C)
    (hlim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ENNReal.ofReal (T / n)
      * ∫⁻ ω, ‖A n j ω - cellAvg ℱ P V (gridPt T n j) (gridPt T n (j + 1)) ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0)) {N i : ℕ} (hi : i < N) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ 2 * (C * ENNReal.ofReal (T / N)) := by
  have hN : N ≠ 0 := (Nat.zero_le i).trans_lt hi |>.ne'
  have hR0 := tendsto_sum_lintegral_cell hT hV hVp hq hA hA2 hlim
  set R : ℕ → ℝ≥0∞ := fun n => ∑ j ∈ Finset.range n,
    ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n j) (gridPt T n (j + 1)), ‖V ω s - A n j ω‖ₑ ^ 2 ∂volume ∂P
    with hR
  have hstep : ∀ M : ℕ, M ≠ 0 →
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 ∂volume ∂P
        ≤ 2 * (C * ENNReal.ofReal (T / N)) + 2 * R (N * M) := by
    intro M hM
    set n := N * M with hn
    have hn0 : n ≠ 0 := mul_ne_zero hN hM
    have hx : Monotone (gridPt T n) := fun i j hij => gridPt_mono hT.le n hij
    have hiM : i * M + M ≤ n := by
      rw [hn, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have e2 : gridPt T N (i + 1) = gridPt T n (i * M + M) := by
      rw [← gridPt_mul_mul T N (i + 1) hM, Nat.succ_mul]
    rw [← gridPt_mul_mul T N i hM, e2]
    have hsplit : ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n (i * M)) (gridPt T n (i * M + M)),
          ‖V ω s‖ₑ ^ 2 ∂volume ∂P
        = ∑ j ∈ Finset.range M, ∫⁻ ω, ∫⁻ s in
          Set.Icc (gridPt T n (i * M + j)) (gridPt T n (i * M + j + 1)), ‖V ω s‖ₑ ^ 2
            ∂volume ∂P := by
      refine (lintegral_congr fun ω => setLIntegral_Icc_eq_sum hx _ (i * M) M).trans ?_
      exact lintegral_finsetSum _ fun j _ =>
        (hV.enorm.pow_const 2).lintegral_prod_right'
    rw [hsplit]
    have hjb : ∀ j ∈ Finset.range M,
        ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n (i * M + j)) (gridPt T n (i * M + j + 1)),
            ‖V ω s‖ₑ ^ 2 ∂volume ∂P
        ≤ 2 * (∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n (i * M + j)) (gridPt T n (i * M + j + 1)),
            ‖V ω s - A n (i * M + j) ω‖ₑ ^ 2 ∂volume ∂P)
          + 2 * (ENNReal.ofReal (T / n) * C) := by
      intro j hj
      have hjn : i * M + j ≤ n := (Nat.add_le_add_left (Finset.mem_range.1 hj).le _).trans hiM
      have := lintegral_cell_enorm_sub_sq_le (P := P) hV (gridPt T n (i * M + j))
        (gridPt T n (i * M + j + 1)) ((hA n hn0 _ hjn).mono (ℱ.le _)) (stronglyMeasurable_zero)
      simp only [Pi.zero_apply, sub_zero, gridPt_succ_sub] at this
      refine this.trans ?_
      gcongr
      exact hAC n hn0 _ hjn
    refine (Finset.sum_le_sum hjb).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, add_comm,
      nsmul_eq_mul]
    have e3 : ENNReal.ofReal (T / N) = M * ENNReal.ofReal (T / n) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have h1 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
      have h2 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      rw [hn, Nat.cast_mul]
      field_simp
    refine add_le_add (le_of_eq (by rw [e3]; ring)) (mul_le_mul_right ?_ 2)
    rw [hR]
    dsimp only
    rw [hn, ← sum_range_mul_eq _ N M]
    exact Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range M, ∫⁻ ω, ∫⁻ s in
      Set.Icc (gridPt T (N * M) (i * M + j)) (gridPt T (N * M) (i * M + j + 1)),
        ‖V ω s - A (N * M) (i * M + j) ω‖ₑ ^ 2 ∂volume ∂P) (fun _ _ => zero_le)
      (Finset.mem_range.2 hi)
  have hNM : Tendsto (fun M : ℕ => N * M) atTop atTop :=
    tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hN)
  have hlim' : Tendsto (fun M : ℕ => 2 * (C * ENNReal.ofReal (T / N)) + 2 * R (N * M)) atTop
      (𝓝 (2 * (C * ENNReal.ofReal (T / N)))) := by
    have := (ENNReal.Tendsto.const_mul (hR0.comp hNM)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).const_add (2 * (C * ENNReal.ofReal (T / N)))
    simpa using this
  refine ge_of_tendsto hlim' ?_
  filter_upwards [eventually_ne_atTop 0] with M hM using hstep M hM

/-- **First-order cell defect from fine approximation.** Suppose that for every `n ≥ 1` there are
`A^n_j`, square integrable and known at the point `jT/n`, with
`𝔼‖A^n_j - A^n_i‖² ≤ ψ^n_j - ψ^n_i` for `i ≤ j ≤ n` and `ψ^n ≤ C`, and that
`∑_j (T/n) 𝔼‖A^n_j - V̌^n_j‖² → 0` for the conditional cell averages `V̌^n_j` of `V`. Then the cell
defect of `V` on every grid of step `τ` is at most `2 C τ`. -/
theorem cellDefect_le_of_tendsto (hT : 0 < T) (hV : StronglyMeasurable (Function.uncurry V))
    (hVp : LevyStochCalc.Probability.ProgressivelyMeasurable ℱ V)
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {A : ℕ → ℕ → Ω → H} {ψ : ℕ → ℕ → ℝ≥0∞}
    (hA : ∀ n, n ≠ 0 → ∀ j ≤ n, StronglyMeasurable[ℱ (gridPt T n j)] (A n j))
    (hA2 : ∀ n, n ≠ 0 → ∀ j ≤ n, MemLp (A n j) 2 P)
    (hψ : ∀ n, n ≠ 0 → ∀ i j, i ≤ j → j ≤ n →
      ∫⁻ ω, ‖A n j ω - A n i ω‖ₑ ^ 2 ∂P + ψ n i ≤ ψ n j)
    (hψC : ∀ n, n ≠ 0 → ψ n n ≤ C)
    (hlim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ENNReal.ofReal (T / n)
      * ∫⁻ ω, ‖A n j ω - cellAvg ℱ P V (gridPt T n j) (gridPt T n (j + 1)) ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0)) (N : ℕ) :
    cellDefect ℱ P T N V ≤ 2 * (C * ENNReal.ofReal (T / N)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [cellDefect]
  set R : ℕ → ℝ≥0∞ := fun n => ∑ j ∈ Finset.range n,
    ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n j) (gridPt T n (j + 1)), ‖V ω s - A n j ω‖ₑ ^ 2 ∂volume ∂P
    with hR
  have hcell : ∀ n, n ≠ 0 → ∀ a b, a ≤ b → b ≤ n →
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n a) (gridPt T n b), ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
    fun n _ a b _ hb => (lintegral_mono fun ω => lintegral_mono_set
      (Set.Icc_subset_Icc (gridPt_nonneg hT.le n a) (gridPt_le hT.le hb))).trans_lt hq
  have hR0 : Tendsto R atTop (𝓝 0) := tendsto_sum_lintegral_cell hT hV hVp hq hA hA2 hlim
  have hstep : ∀ M : ℕ, M ≠ 0 →
      cellDefect ℱ P T N V ≤ 2 * (C * ENNReal.ofReal (T / N)) + 2 * R (N * M) := by
    intro M hM
    set n := N * M with hn
    have hn0 : n ≠ 0 := mul_ne_zero hN hM
    have hx : Monotone (gridPt T n) := fun i j hij => gridPt_mono hT.le n hij
    have hAm : ∀ j ≤ n, StronglyMeasurable (A n j) := fun j hj => (hA n hn0 j hj).mono (ℱ.le _)
    have hψm : ∀ i j, i ≤ j → j ≤ n → ψ n i ≤ ψ n j := fun i j hij hj =>
      le_add_self.trans (hψ n hn0 i j hij hj)
    have hiM : ∀ i < N, i * M + M ≤ n := fun i hi => by
      rw [hn, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have hψt : ∀ j ≤ n, ψ n j ≠ ⊤ := fun j hj =>
      ne_top_of_le_ne_top hC ((hψm j n hj le_rfl).trans (hψC n hn0))
    have hone : ∀ i ∈ Finset.range N,
        ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂volume ∂P
        ≤ 2 * (ENNReal.ofReal (T / N) * (ψ n (i * M + M) - ψ n (i * M)))
          + 2 * ∑ j ∈ Finset.range M,
            ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n (i * M + j)) (gridPt T n (i * M + j + 1)),
              ‖V ω s - A n (i * M + j) ω‖ₑ ^ 2 ∂volume ∂P := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hile : i * M ≤ n := (Nat.le_add_right _ _).trans (hiM i hi')
      have e1 : gridPt T N i = gridPt T n (i * M) := (gridPt_mul_mul T N i hM).symm
      have e2 : gridPt T N (i + 1) = gridPt T n (i * M + M) := by
        rw [← gridPt_mul_mul T N (i + 1) hM, Nat.succ_mul]
      rw [e1, e2]
      refine (lintegral_cell_sq_le hV (hcell n hn0 _ _ (Nat.le_add_right _ _) (hiM i hi'))
        (hA n hn0 _ hile).aestronglyMeasurable (hA2 n hn0 _ hile)).trans ?_
      have hsplit : ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n (i * M)) (gridPt T n (i * M + M)),
            ‖V ω s - A n (i * M) ω‖ₑ ^ 2 ∂volume ∂P
          = ∑ j ∈ Finset.range M,
            ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n (i * M + j)) (gridPt T n (i * M + j + 1)),
              ‖V ω s - A n (i * M) ω‖ₑ ^ 2 ∂volume ∂P := by
        refine (lintegral_congr fun ω => setLIntegral_Icc_eq_sum hx _ (i * M) M).trans ?_
        refine lintegral_finsetSum _ fun j _ => ?_
        exact ((hV.sub ((hAm _ hile).comp_measurable measurable_fst)).enorm.pow_const
          2).lintegral_prod_right'
      rw [hsplit]
      have hjb : ∀ j ∈ Finset.range M,
          ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n (i * M + j)) (gridPt T n (i * M + j + 1)),
              ‖V ω s - A n (i * M) ω‖ₑ ^ 2 ∂volume ∂P
          ≤ 2 * (∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n (i * M + j)) (gridPt T n (i * M + j + 1)),
              ‖V ω s - A n (i * M + j) ω‖ₑ ^ 2 ∂volume ∂P)
            + 2 * (ENNReal.ofReal (T / n) * (ψ n (i * M + M) - ψ n (i * M))) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have hjn : i * M + j ≤ n := (Nat.add_le_add_left hj'.le _).trans (hiM i hi')
        refine (lintegral_cell_enorm_sub_sq_le hV _ _ (hAm _ hjn) (hAm _ hile)).trans ?_
        rw [gridPt_succ_sub]
        gcongr
        refine ENNReal.le_sub_of_add_le_right (hψt _ hile) ?_
        exact (hψ n hn0 _ _ (Nat.le_add_right _ _) hjn).trans
          (hψm _ _ (Nat.add_le_add_left hj'.le _) (hiM i hi'))
      refine (Finset.sum_le_sum hjb).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, add_comm,
        nsmul_eq_mul]
      congr 1
      have e3 : ENNReal.ofReal (T / N) = M * ENNReal.ofReal (T / n) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have h1 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
        have h2 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
        rw [hn, Nat.cast_mul]
        field_simp
      rw [e3]
      ring
    rw [cellDefect]
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    gcongr ?_ + 2 * ?_
    · rw [mul_comm C]
      gcongr
      have hmono : Monotone fun i => ψ n (min (i * M) n) := fun i j hij =>
        hψm _ _ (min_le_min_right _ (Nat.mul_le_mul_right _ hij)) (min_le_right _ _)
      have h := sum_tsub_le _ hmono N
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
        (h.trans (by simpa [← hn] using hψC n hn0))
      have hi' := Finset.mem_range.1 hi
      rw [Nat.succ_mul, min_eq_left (hiM i hi'),
        min_eq_left ((Nat.le_add_right _ _).trans (hiM i hi'))]
    · refine le_of_eq ?_
      exact sum_range_mul_eq (fun j => ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T n j) (gridPt T n (j + 1)),
        ‖V ω s - A n j ω‖ₑ ^ 2 ∂volume ∂P) N M
  refine ge_of_tendsto (x := atTop) (f := fun M : ℕ =>
    2 * (C * ENNReal.ofReal (T / N)) + 2 * R (N * M)) ?_
    ((eventually_ne_atTop 0).mono hstep)
  have h1 : Tendsto (fun M : ℕ => R (N * M)) atTop (𝓝 0) :=
    hR0.comp (tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hN))
  simpa using (ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num))).const_add
    (2 * (C * ENNReal.ofReal (T / N)))

end APosteriori
