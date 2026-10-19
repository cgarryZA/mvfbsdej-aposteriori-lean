/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BrownianCellIdent
import Dissertation.Aposteriori.JumpGridSum
import LevyStochCalc.Brownian.CrossOrthogonality

/-!
# The defect of an integrand constant on the cells of a grid

Let `0 = t₀ < t₁ < ⋯` be grid nodes. For an integrand `H` of the multidimensional Itô integral
and rows `zᵢ` measurable at `tᵢ`, the integral up to `tₙ` of `H` differs from the sum of the
frozen increments `∑_{i < n} zᵢ · (W_{tᵢ₊₁} − W_{tᵢ})` by the Itô integral of `H` minus the
integrand constant on each cell, so by the isometry of differences and the orthogonality of the
integrals against distinct Brownian coordinates

`𝔼|∫_0^{tₙ} H · dW − ∑_{i < n} zᵢ · (W_{tᵢ₊₁} − W_{tᵢ})|²
  = ∑_{i < n} 𝔼 ∫_{tᵢ}^{tᵢ₊₁} |H_s − zᵢ|² ds`,

with no factor depending on the number of coordinates. Likewise, for cell marks `uᵢ` at `tᵢ`,

`𝔼|∫_0^{tₙ} ∫_E φ dÑ − ∑_{i < n} ∫_{tᵢ}^{tᵢ₊₁} ∫_E uᵢ dÑ|²
  = ∑_{i < n} 𝔼 ∫_{tᵢ}^{tᵢ₊₁} ∫_E |φ_s(e) − uᵢ(e)|² ν(de) ds`.

## Main statements

* `setLIntegral_Icc_eq_sum_Ioc` — the lower integral over `[0, tₙ]` is the sum over the cells.
* `lintegral_sq_sum_eq_of_orthogonal` — the second moment of a sum of pairwise orthogonal
  square-integrable variables is the sum of their second moments.
* `stochasticIntegralBrownian_gridCell_node` — the Itô integral up to `tₙ` of an integrand
  constant on each cell is the sum of the frozen increments.
* `lintegral_sq_multidim_sub_gridCell` — the Brownian defect.
* `lintegral_sq_compensated_sub_gridMark` — the compensated Poisson defect.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

open LevyStochCalc LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito LevyStochCalc.Poisson
  LevyStochCalc.Poisson.Compensated

universe u v

/-! ### Cells -/

/-- **The lower integral over `[0, tₙ]` is the sum over the cells** `(tᵢ, tᵢ₊₁]`, `i < n`, for
monotone nodes with `t₀ = 0`. -/
theorem setLIntegral_Icc_eq_sum_Ioc {tt : ℕ → ℝ} (htt : Monotone tt) (htt0 : tt 0 = 0)
    (f : ℝ → ℝ≥0∞) (n : ℕ) :
    ∫⁻ s in Set.Icc 0 (tt n), f s
      = ∑ i ∈ Finset.range n, ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)), f s := by
  induction n with
  | zero =>
    rw [htt0, Set.Icc_self, Finset.sum_range_zero]
    exact setLIntegral_measure_zero _ _ (Real.volume_singleton)
  | succ n ih =>
    have h0 : 0 ≤ tt n := htt0 ▸ htt (Nat.zero_le n)
    rw [← Set.Icc_union_Ioc_eq_Icc h0 (htt (Nat.le_succ n)),
      lintegral_union measurableSet_Ioc
        (Set.disjoint_left.mpr fun x hx hx' => (not_lt.mpr hx.2) hx'.1), ih,
      Finset.sum_range_succ]

/-! ### Orthogonal sums -/

section Orthogonal

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- `𝔼 |f|² = 𝔼 f²` for a square-integrable real `f`, the left side in `[0, ∞]`. -/
theorem lintegral_enorm_sq_eq_ofReal_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg (f ω))]
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **The second moment of an orthogonal sum**: for square-integrable real variables `D_l`,
`l ∈ s`, with `𝔼[D_l D_{l'}] = 0` for `l ≠ l'`, `𝔼 |∑_l D_l|² = ∑_l 𝔼 |D_l|²`. -/
theorem lintegral_sq_sum_eq_of_orthogonal {ι : Type*} (s : Finset ι) {D : ι → Ω → ℝ}
    (hD : ∀ l, MemLp (D l) 2 P)
    (horth : ∀ l ∈ s, ∀ l' ∈ s, l ≠ l' → ∫ ω, D l ω * D l' ω ∂P = 0) :
    ∫⁻ ω, ‖∑ l ∈ s, D l ω‖ₑ ^ 2 ∂P = ∑ l ∈ s, ∫⁻ ω, ‖D l ω‖ₑ ^ 2 ∂P := by
  classical
  have hS : MemLp (fun ω => ∑ l ∈ s, D l ω) 2 P := memLp_finsetSum s fun l _ => hD l
  have hint : ∀ l l', Integrable (fun ω => D l ω * D l' ω) P := fun l l' =>
    (hD l).integrable_mul (hD l')
  rw [lintegral_enorm_sq_eq_ofReal_sq hS]
  simp_rw [lintegral_enorm_sq_eq_ofReal_sq (hD _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => integral_nonneg fun ω => sq_nonneg _]
  congr 1
  have hsq : ∀ ω, (∑ l ∈ s, D l ω) ^ 2 = ∑ l ∈ s, ∑ l' ∈ s, D l ω * D l' ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hint l l']
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_finsetSum _ fun l' _ => hint l l', Finset.sum_eq_single_of_mem l hl
    fun l' hl' hne => horth l hl l' hl' hne.symm]
  simp_rw [sq]

/-- `𝔼[(a − b)(c − e)] = 0` when the four cross moments vanish, for square-integrable
`a, b, c, e`. -/
theorem integral_sub_mul_sub_eq_zero {a b c e : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (hc : MemLp c 2 P) (he : MemLp e 2 P) (h1 : ∫ ω, a ω * c ω ∂P = 0)
    (h2 : ∫ ω, a ω * e ω ∂P = 0) (h3 : ∫ ω, b ω * c ω ∂P = 0) (h4 : ∫ ω, b ω * e ω ∂P = 0) :
    ∫ ω, (a ω - b ω) * (c ω - e ω) ∂P = 0 := by
  have i1 : Integrable (fun ω => a ω * c ω) P := ha.integrable_mul hc
  have i2 : Integrable (fun ω => a ω * e ω) P := ha.integrable_mul he
  have i3 : Integrable (fun ω => b ω * c ω) P := hb.integrable_mul hc
  have i4 : Integrable (fun ω => b ω * e ω) P := hb.integrable_mul he
  have i12 : Integrable (fun ω => a ω * c ω - a ω * e ω) P := i1.sub i2
  have i34 : Integrable (fun ω => b ω * c ω - b ω * e ω) P := i3.sub i4
  have e0 : (fun ω => (a ω - b ω) * (c ω - e ω))
      = fun ω => (a ω * c ω - a ω * e ω) - (b ω * c ω - b ω * e ω) := by
    funext ω
    ring
  rw [e0, integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4, h1, h2, h3, h4]
  ring

end Orthogonal

/-! ### The Brownian defect -/

section Brownian

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The Itô integral up to a node of an integrand constant on each cell** is the sum of the
frozen increments `∑_{i < n} zᵢ (W_{tᵢ₊₁} − W_{tᵢ})`, for grid nodes `0 ≤ t₀ < t₁ < ⋯`,
square-integrable `ℱ_{tᵢ}`-measurable `zᵢ` and `n ≥ 1`. -/
theorem stochasticIntegralBrownian_gridCell_node (W : BrownianMotion P)
    (ℱ : MeasureTheory.Filtration ℝ mΩ) (hℱ : IsBrownianFiltration W ℱ) {tt : ℕ → ℝ}
    (htt : StrictMono tt) (htt0 : 0 ≤ tt 0) {z : ℕ → Ω → ℝ} (hz : ∀ i, MemLp (z i) 2 P)
    (hza : ∀ i, StronglyMeasurable[ℱ (tt i)] (z i)) {n : ℕ} (hn : 0 < n)
    (hm : Measurable (Function.uncurry fun ω r =>
      ∑ i ∈ Finset.range n, frozenCell (tt i) (tt (i + 1)) (z i) ω r))
    (hp : Probability.ProgressivelyMeasurable ℱ fun ω r =>
      ∑ i ∈ Finset.range n, frozenCell (tt i) (tt (i + 1)) (z i) ω r)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖∑ i ∈ Finset.range n, frozenCell (tt i) (tt (i + 1)) (z i) ω r‖₊ : ℝ≥0∞) ^ 2
        ∂volume ∂P < ⊤) :
    stochasticIntegralBrownian W ℱ hℱ
        (fun ω r => ∑ i ∈ Finset.range n, frozenCell (tt i) (tt (i + 1)) (z i) ω r) hm hp hq (tt n)
      =ᵐ[P] fun ω => ∑ i ∈ Finset.range n, z i ω * (W.W (tt (i + 1)) ω - W.W (tt i) ω) := by
  have htti : ∀ i, 0 ≤ tt i := fun i => htt0.trans (htt.monotone (Nat.zero_le i))
  have hpos : 0 < tt n := htt0.trans_lt (htt hn)
  have hzm : ∀ i, Measurable (z i) := fun i => (hza i).measurable.mono (ℱ.le (tt i)) le_rfl
  obtain ⟨hms, hps, hqs, hsum⟩ := exists_stochasticIntegralBrownian_finsetSum W ℱ hℱ
    (fun i => frozenCell (tt i) (tt (i + 1)) (z i))
    (fun i => measurable_uncurry_frozenCell _ _ (hzm i))
    (fun i => progressivelyMeasurable_frozenCell (hza i).measurable)
    (fun i => frozenCell_sq_int _ _ (hz i)) (Finset.range n) hpos
  have hcell : ∀ i, stochasticIntegralBrownian W ℱ hℱ (frozenCell (tt i) (tt (i + 1)) (z i))
      (measurable_uncurry_frozenCell _ _ (hzm i))
      (progressivelyMeasurable_frozenCell (hza i).measurable)
      (frozenCell_sq_int _ _ (hz i)) (tt n)
      =ᵐ[P] fun ω => z i ω * (W.W (min (tt (i + 1)) (tt n)) ω - W.W (min (tt i) (tt n)) ω) :=
    fun i => stochasticIntegralBrownian_frozenCell W ℱ hℱ (htti i) (htt (Nat.lt_succ_self i))
      (hz i) (hza i) _ _ _ hpos.le
  filter_upwards [hsum, ae_all_iff.2 hcell] with ω h1 h2
  rw [h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
  rw [h2 i, min_eq_left (htt.monotone hi'), min_eq_left (htt.monotone (Nat.le_of_succ_le hi'))]

omit mΩ [IsProbabilityMeasure P] in
/-- On the cell `(tⱼ, tⱼ₊₁]`, `j < n`, the integrand `∑_{i < n} 1_{(tᵢ,tᵢ₊₁]} zᵢ` is `zⱼ`. -/
theorem sum_frozenCell_of_mem {tt : ℕ → ℝ} (htt : StrictMono tt) {z : ℕ → Ω → ℝ} {n j : ℕ}
    (hj : j < n) {r : ℝ} (hr : r ∈ Set.Ioc (tt j) (tt (j + 1))) (ω : Ω) :
    ∑ i ∈ Finset.range n, frozenCell (tt i) (tt (i + 1)) (z i) ω r = z j ω := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp [frozenCell, hr]
  · intro i _ hij
    have hnot : r ∉ Set.Ioc (tt i) (tt (i + 1)) := by
      intro hri
      rcases lt_or_gt_of_ne hij with h | h
      · have : tt (i + 1) ≤ tt j := htt.monotone (Nat.succ_le_of_lt h)
        linarith [hri.2, hr.1]
      · have : tt (j + 1) ≤ tt i := htt.monotone (Nat.succ_le_of_lt h)
        linarith [hri.1, hr.2]
    simp [frozenCell, hnot]

variable {d : ℕ} (W : Multidim.MultidimBrownianMotion P d) (ℱ : MeasureTheory.Filtration ℝ mΩ)
  (hℱ : ∀ l, IsBrownianFiltration (W.W l) ℱ)

/-- **The Brownian defect of an integrand constant on the cells.** For an admissible integrand `H`
of the multidimensional Itô integral, grid nodes `0 = t₀ < t₁ < ⋯` and rows `zᵢ` with
square-integrable `ℱ_{tᵢ}`-measurable coordinates,
`𝔼|∫_0^{tₙ} H · dW − ∑_{i < n} zᵢ · (W_{tᵢ₊₁} − W_{tᵢ})|²
  = ∑_{i < n} 𝔼 ∫_{(tᵢ, tᵢ₊₁]} |H_s − zᵢ|² ds`. -/
theorem lintegral_sq_multidim_sub_gridCell (H : ℝ → Ω → Fin d → ℝ)
    (hm : ∀ l, Measurable (Function.uncurry fun ω s => H s ω l))
    (hp : ∀ l, Probability.ProgressivelyMeasurable ℱ fun ω s => H s ω l)
    (hq : ∀ l, ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H s ω l‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {tt : ℕ → ℝ} (htt : StrictMono tt) (htt0 : tt 0 = 0) {z : ℕ → Ω → Fin d → ℝ}
    (hz : ∀ i l, MemLp (fun ω => z i ω l) 2 P)
    (hza : ∀ i l, StronglyMeasurable[ℱ (tt i)] fun ω => z i ω l) (n : ℕ) :
    ∫⁻ ω, ‖Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ H hm hp hq (tt n) ω
        - ∑ i ∈ Finset.range n, ∑ l, z i ω l * ((W.W l).W (tt (i + 1)) ω - (W.W l).W (tt i) ω)‖ₑ
          ^ 2 ∂P
      = ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)),
          ∑ l, ‖H s ω l - z i ω l‖ₑ ^ 2 ∂volume ∂P := by
  set I : Fin d → ℝ → Ω → ℝ := fun l t => stochasticIntegralBrownian (W.W l) ℱ (hℱ l)
    (fun ω s => H s ω l) (hm l) (hp l) (hq l) t with hI
  have hdef : ∀ t ω, Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ H hm hp hq t ω
      = ∑ l, I l t ω := fun _ _ => rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.sum_range_zero, htt0]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have h0 := fun l => stochasticIntegralBrownian_ae_zero_of_nonpos (W.W l) ℱ (hℱ l)
      (fun ω s => H s ω l) (hm l) (hp l) (hq l) (le_refl (0 : ℝ))
    filter_upwards [ae_all_iff.2 h0] with ω hω
    simp only [hdef, Finset.sum_range_zero, sub_zero, Pi.zero_apply]
    rw [Finset.sum_eq_zero fun l _ => hω l]
    simp
  have htti : ∀ i, 0 ≤ tt i := fun i => htt0 ▸ htt.monotone (Nat.zero_le i)
  have hpos : 0 < tt n := htt0 ▸ htt hn
  have hzm : ∀ i l, Measurable fun ω => z i ω l := fun i l =>
    (hza i l).measurable.mono (ℱ.le (tt i)) le_rfl
  set G : Fin d → Ω → ℝ → ℝ := fun l ω r =>
    ∑ i ∈ Finset.range n, frozenCell (tt i) (tt (i + 1)) (fun ω => z i ω l) ω r with hG
  have hex := fun l => exists_stochasticIntegralBrownian_finsetSum (W.W l) ℱ
    (hℱ l) (fun i => frozenCell (tt i) (tt (i + 1)) (fun ω => z i ω l))
    (fun i => measurable_uncurry_frozenCell _ _ (hzm i l))
    (fun i => progressivelyMeasurable_frozenCell (hza i l).measurable)
    (fun i => frozenCell_sq_int _ _ (hz i l)) (Finset.range n) hpos
  choose hGm hGp hGq hGs using hex
  set B : Fin d → ℝ → Ω → ℝ := fun l t => stochasticIntegralBrownian (W.W l) ℱ (hℱ l) (G l)
    (hGm l) (hGp l) (hGq l) t with hB
  have hBn : ∀ l, B l (tt n) =ᵐ[P] fun ω => ∑ i ∈ Finset.range n,
      z i ω l * ((W.W l).W (tt (i + 1)) ω - (W.W l).W (tt i) ω) := fun l =>
    stochasticIntegralBrownian_gridCell_node (W.W l) ℱ (hℱ l) htt htt0.ge (fun i => hz i l)
      (fun i => hza i l) hn _ _ _
  have hIL : ∀ l, MemLp (I l (tt n)) 2 P := fun l =>
    stochasticIntegralBrownian_memLp (W.W l) ℱ (hℱ l) _ _ _ _ _
  have hBL : ∀ l, MemLp (B l (tt n)) 2 P := fun l =>
    stochasticIntegralBrownian_memLp (W.W l) ℱ (hℱ l) _ _ _ _ _
  have hDL : ∀ l, MemLp (fun ω => I l (tt n) ω - B l (tt n) ω) 2 P := fun l => (hIL l).sub (hBL l)
  -- the defect is the sum over the coordinates of the differences of the two integrals
  have hae : ∀ᵐ ω ∂P, Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ H hm hp hq (tt n) ω
        - ∑ i ∈ Finset.range n, ∑ l, z i ω l * ((W.W l).W (tt (i + 1)) ω - (W.W l).W (tt i) ω)
      = ∑ l, (I l (tt n) ω - B l (tt n) ω) := by
    filter_upwards [ae_all_iff.2 hBn] with ω hω
    rw [hdef, Finset.sum_comm, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => (hω l).symm
  -- the differences against distinct coordinates are orthogonal
  have horth : ∀ l ∈ (Finset.univ : Finset (Fin d)), ∀ l' ∈ (Finset.univ : Finset (Fin d)),
      l ≠ l' → ∫ ω, (I l (tt n) ω - B l (tt n) ω) * (I l' (tt n) ω - B l' (tt n) ω) ∂P = 0 := by
    intro l _ l' _ hll'
    have c1 : ∫ ω, I l (tt n) ω * I l' (tt n) ω ∂P = 0 :=
      Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero W hll' hℱ
        (hm l) (hp l) (hq l) (hm l') (hp l') (hq l') hpos.le
    have c2 : ∫ ω, I l (tt n) ω * B l' (tt n) ω ∂P = 0 :=
      Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero W hll' hℱ
        (hm l) (hp l) (hq l) (hGm l') (hGp l') (hGq l') hpos.le
    have c3 : ∫ ω, B l (tt n) ω * I l' (tt n) ω ∂P = 0 :=
      Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero W hll' hℱ
        (hGm l) (hGp l) (hGq l) (hm l') (hp l') (hq l') hpos.le
    have c4 : ∫ ω, B l (tt n) ω * B l' (tt n) ω ∂P = 0 :=
      Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero W hll' hℱ
        (hGm l) (hGp l) (hGq l) (hGm l') (hGp l') (hGq l') hpos.le
    exact integral_sub_mul_sub_eq_zero (hIL l) (hBL l) (hIL l') (hBL l') c1 c2 c3 c4
  -- the isometry of differences on each coordinate
  have hiso : ∀ l, ∫⁻ ω, ‖I l (tt n) ω - B l (tt n) ω‖ₑ ^ 2 ∂P
      = ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)),
          ‖H s ω l - z i ω l‖ₑ ^ 2 ∂volume ∂P := by
    intro l
    have h := isometry_diff_stochasticIntegralBrownian (W.W l) ℱ (hℱ l) (fun ω s => H s ω l)
      (G l) (hm l) (hGm l) (hp l) (hGp l) (hq l) (hGq l) hpos
    simp only [← enorm_eq_nnnorm] at h
    change ∫⁻ ω, ‖I l (tt n) ω - B l (tt n) ω‖ₑ ^ 2 ∂P = _ at h
    rw [h]
    have hmeas : ∀ i, Measurable fun ω => ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)),
        ‖H s ω l - z i ω l‖ₑ ^ 2 := fun i =>
      (((hm l).sub ((hzm i l).comp measurable_fst)).enorm.pow_const 2).lintegral_prod_right'
    rw [← lintegral_finsetSum _ fun i _ => hmeas i]
    refine lintegral_congr fun ω => ?_
    rw [setLIntegral_Icc_eq_sum_Ioc htt.monotone htt0]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [show G l ω s = z i ω l from
      sum_frozenCell_of_mem (z := fun i ω => z i ω l) htt (Finset.mem_range.mp hi) hs ω]
  calc ∫⁻ ω, ‖Multidim.MultidimBrownianMotion.stochasticIntegral W ℱ hℱ H hm hp hq (tt n) ω
        - ∑ i ∈ Finset.range n, ∑ l, z i ω l * ((W.W l).W (tt (i + 1)) ω - (W.W l).W (tt i) ω)‖ₑ
          ^ 2 ∂P
      = ∫⁻ ω, ‖∑ l, (I l (tt n) ω - B l (tt n) ω)‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hω]
    _ = ∑ l, ∫⁻ ω, ‖I l (tt n) ω - B l (tt n) ω‖ₑ ^ 2 ∂P :=
        lintegral_sq_sum_eq_of_orthogonal Finset.univ hDL horth
    _ = ∑ l, ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)),
          ‖H s ω l - z i ω l‖ₑ ^ 2 ∂volume ∂P := Finset.sum_congr rfl fun l _ => hiso l
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmeas : ∀ l, Measurable fun ω => ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)),
            ‖H s ω l - z i ω l‖ₑ ^ 2 := fun l =>
          (((hm l).sub ((hzm i l).comp measurable_fst)).enorm.pow_const 2).lintegral_prod_right'
        rw [← lintegral_finsetSum _ fun l _ => hmeas l]
        refine lintegral_congr fun ω => ?_
        exact (lintegral_finsetSum _ fun l _ =>
          (((hm l).comp measurable_prodMk_left).sub measurable_const).enorm.pow_const 2).symm

end Brownian

/-! ### The compensated Poisson defect -/

section Poisson

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  (N : PoissonRandomMeasure P ν) (ℱ : MeasureTheory.Filtration ℝ mΩ)
  (hℱ : IsPoissonFiltration N ℱ)

omit mΩ mE [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- On the cell `(tⱼ, tⱼ₊₁]`, `j < n`, the mark field `∑_{i < n} 1_{(tᵢ,tᵢ₊₁]} uᵢ` is `uⱼ`. -/
theorem gridMark_of_mem {tt : ℕ → ℝ} (htt : StrictMono tt) {u : ℕ → Ω → E → ℝ} {n j : ℕ}
    (hj : j < n) {r : ℝ} (hr : r ∈ Set.Ioc (tt j) (tt (j + 1))) (ω : Ω) (e : E) :
    gridMark tt u n ω r e = u j ω e := by
  unfold gridMark
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp [frozenMark, hr]
  · intro i _ hij
    have hnot : r ∉ Set.Ioc (tt i) (tt (i + 1)) := by
      intro hri
      rcases lt_or_gt_of_ne hij with h | h
      · have : tt (i + 1) ≤ tt j := htt.monotone (Nat.succ_le_of_lt h)
        linarith [hri.2, hr.1]
      · have : tt (j + 1) ≤ tt i := htt.monotone (Nat.succ_le_of_lt h)
        linarith [hri.1, hr.2]
    simp [frozenMark, hnot]

/-- **The compensated Poisson defect of a mark field constant on the cells.** For an admissible
integrand `φ` of the compensated integral, grid nodes `0 = t₀ < t₁ < ⋯` and cell marks `uᵢ` for
`ℱ_{tᵢ}`,
`𝔼|∫_0^{tₙ} ∫_E φ dÑ − ∑_{i < n} ∫_{tᵢ}^{tᵢ₊₁} ∫_E uᵢ dÑ|²
  = ∑_{i < n} 𝔼 ∫_{(tᵢ, tᵢ₊₁]} ∫_E |φ_s(e) − uᵢ(e)|² ν(de) ds`. -/
theorem lintegral_sq_compensated_sub_gridMark (φ : Ω → ℝ → E → ℝ)
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    {tt : ℕ → ℝ} (htt : StrictMono tt) (htt0 : tt 0 = 0) {u : ℕ → Ω → E → ℝ}
    (hu : ∀ i, IsCellMark (ℱ (tt i)) P ν (u i)) (n : ℕ) :
    ∫⁻ ω, ‖stochasticIntegral N ℱ hℱ φ hm hp hq (tt n) ω
        - ∑ i ∈ Finset.range n, cellComp N ℱ hℱ (tt i) (tt (i + 1)) (u i) (hu i) (tt (i + 1)) ω‖ₑ
          ^ 2 ∂P
      = ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)), ∫⁻ e,
          ‖φ ω s e - u i ω e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.sum_range_zero, htt0]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [stochasticIntegral_ae_zero_of_nonpos N hℱ hm hp hq (le_refl (0 : ℝ))]
      with ω hω
    simp [hω]
  have hpos : 0 < tt n := htt0 ▸ htt hn
  have hum : ∀ i, Measurable (Function.uncurry (u i)) := fun i => (hu i).measurable (ℱ.le _)
  obtain ⟨hms, hps, hqs, -⟩ := exists_stochasticIntegral_finsetSum N ℱ hℱ
    (fun i => frozenMark (tt i) (tt (i + 1)) (u i))
    (fun i => measurable_frozenMark _ _ (hum i))
    (fun i => markedProgressivelyMeasurable_frozenMark _ _ (hu i))
    (fun i => frozenMark_sq_int _ _ (hu i)) (Finset.range n) hpos
  have hnode := stochasticIntegral_gridMark_node N ℱ hℱ htt htt0.ge hu hn hms hps hqs
  have hiso := itoIsometry_diff_compensated N ℱ hℱ φ (gridMark tt u n) hm hms hp hps hq hqs
    (tt n) hpos
  simp only [← enorm_eq_nnnorm] at hiso
  have hg : ∀ i, Measurable fun q : (Ω × ℝ) × E => ‖φ q.1.1 q.1.2 q.2 - u i q.1.1 q.2‖ₑ ^ 2 :=
    fun i => ((hm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).sub
      ((hum i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).enorm.pow_const
      2
  have hmeas : ∀ i, Measurable fun ω => ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)), ∫⁻ e,
      ‖φ ω s e - u i ω e‖ₑ ^ 2 ∂ν := fun i => (hg i).lintegral_prod_right'.lintegral_prod_right'
  calc ∫⁻ ω, ‖stochasticIntegral N ℱ hℱ φ hm hp hq (tt n) ω
        - ∑ i ∈ Finset.range n, cellComp N ℱ hℱ (tt i) (tt (i + 1)) (u i) (hu i) (tt (i + 1)) ω‖ₑ
          ^ 2 ∂P
      = ∫⁻ ω, ‖stochasticIntegral N ℱ hℱ φ hm hp hq (tt n) ω
          - stochasticIntegral N ℱ hℱ (gridMark tt u n) hms hps hqs (tt n) ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnode] with ω hω
        rw [hω]
    _ = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) (tt n), ∫⁻ e,
          ‖φ ω s e - gridMark tt u n ω s e‖ₑ ^ 2 ∂ν ∂volume ∂P := hiso
    _ = ∫⁻ ω, ∑ i ∈ Finset.range n, ∫⁻ s in Set.Ioc (tt i) (tt (i + 1)), ∫⁻ e,
          ‖φ ω s e - u i ω e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [setLIntegral_Icc_eq_sum_Ioc htt.monotone htt0]
        refine Finset.sum_congr rfl fun i hi => ?_
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        refine lintegral_congr fun e => ?_
        rw [gridMark_of_mem htt (Finset.mem_range.mp hi) hs]
    _ = _ := lintegral_finsetSum _ fun i _ => hmeas i

end Poisson

end Dissertation.Aposteriori
