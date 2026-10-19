/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.JumpCell
import LevyStochCalc.Poisson.CompensatedDensityRectSimple
import LevyStochCalc.Brownian.ItoIntegrandComplete
import Dissertation.Aposteriori.CellAverage

/-!
# Density of the elementary cell marks

An *elementary cell mark* for a σ-algebra `m` on `Ω` is a finite sum
`u(ω, e) = ∑ₖ aₖ 1_{Aₖ}(ω) 1_{Bₖ}(e)` with `Aₖ ∈ m`, `Bₖ` measurable and `ν(Bₖ) < ∞`. For a
finite measure `P`, a sub-σ-algebra `m` and a σ-finite `ν`, every cell mark `u` for `m` — a mark
field measurable for `m ⊗ 𝓔` with `𝔼 ∫_E u² dν < ∞` — is a limit of elementary cell marks in
`L²(P ⊗ ν)`:

`𝔼 ∫_E (uₙ − u)² dν → 0`.

On the finite product measure `P|_m ⊗ ν|_{Sₙ}`, with `Sₙ` the `n`-th spanning set of `ν`, the
rectangle-simple functions are dense in `L²`, which approximates `u` on `Ω × Sₙ` within `1/(n+1)`;
off `Sₙ` the error is the tail `𝔼 ∫_{Sₙᶜ} u² dν`, which tends to `0` by dominated convergence.

## Main definitions

* `ElemMark` — an elementary cell mark.

## Main statements

* `ElemMark.isCellMark` — an elementary cell mark is a cell mark.
* `exists_elemMark_tendsto` — every cell mark is an `L²(P ⊗ ν)` limit of elementary ones.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

open LevyStochCalc LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} {E : Type v} [mE : MeasurableSpace E]

/-- An elementary cell mark `∑ₖ aₖ 1_{Aₖ}(ω) 1_{Bₖ}(e)` for the σ-algebra `m`, with `Aₖ ∈ m`,
`Bₖ` measurable and `ν(Bₖ) < ∞`. -/
structure ElemMark (m : MeasurableSpace Ω) (ν : Measure E) where
  /-- The number of terms. -/
  K : ℕ
  /-- The coefficients. -/
  a : Fin K → ℝ
  /-- The events. -/
  A : Fin K → Set Ω
  /-- The mark sets. -/
  B : Fin K → Set E
  measurableSet_A : ∀ k, MeasurableSet[m] (A k)
  measurableSet_B : ∀ k, MeasurableSet (B k)
  measure_B_ne_top : ∀ k, ν (B k) ≠ ⊤

namespace ElemMark

variable {m : MeasurableSpace Ω} {ν : Measure E} (g : ElemMark m ν)

/-- The coefficient `aₖ 1_{Aₖ}` of the `k`-th term. -/
noncomputable def coeff (k : Fin g.K) (ω : Ω) : ℝ :=
  g.a k * (g.A k).indicator (fun _ => (1 : ℝ)) ω

/-- The mark field `∑ₖ aₖ 1_{Aₖ}(ω) 1_{Bₖ}(e)`. -/
noncomputable def toFun (ω : Ω) (e : E) : ℝ :=
  ∑ k, g.coeff k ω * (g.B k).indicator (fun _ => (1 : ℝ)) e

theorem stronglyMeasurable_coeff (k : Fin g.K) : StronglyMeasurable[m] (g.coeff k) := by
  letI : MeasurableSpace Ω := m
  exact (measurable_const.mul (measurable_const.indicator (g.measurableSet_A k))).stronglyMeasurable

theorem abs_coeff_le (k : Fin g.K) (ω : Ω) : |g.coeff k ω| ≤ |g.a k| := by
  by_cases h : ω ∈ g.A k <;> simp [coeff, h]

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- Each term of an elementary cell mark is a cell mark. -/
theorem isCellMark_term (k : Fin g.K) :
    IsCellMark m P ν fun ω e => g.coeff k ω * (g.B k).indicator (fun _ => (1 : ℝ)) e :=
  IsCellMark.elem (g.stronglyMeasurable_coeff k) (g.abs_coeff_le k) (g.measurableSet_B k)
    (g.measure_B_ne_top k)

/-- **An elementary cell mark is a cell mark.** -/
theorem isCellMark [SFinite ν] (hm : m ≤ mΩ) : IsCellMark m P ν g.toFun :=
  IsCellMark.finsetSum hm fun k _ => g.isCellMark_term k

end ElemMark

/-! ### Density -/

variable {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ν : Measure E}

/-- The tail `𝔼 ∫_{Sₙᶜ} u² dν` of a cell mark off the spanning sets of `ν` tends to `0`. -/
theorem tendsto_lintegral_compl_spanningSets [SigmaFinite ν] {u : Ω → E → ℝ}
    (hum : Measurable (Function.uncurry u))
    (hu2 : ∫⁻ ω, ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P < ⊤) :
    Tendsto (fun n => ∫⁻ ω, ∫⁻ e in (spanningSets ν n)ᶜ, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P) atTop
      (𝓝 0) := by
  have hF : Measurable fun p : Ω × E => (‖u p.1 p.2‖₊ : ℝ≥0∞) ^ 2 :=
    hum.nnnorm.coe_nnreal_ennreal.pow_const 2
  have hin : ∀ᵐ ω ∂P, Tendsto (fun n => ∫⁻ e in (spanningSets ν n)ᶜ,
      (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν) atTop (𝓝 0) := by
    have hfin : ∀ᵐ ω ∂P, ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν < ⊤ :=
      ae_lt_top hF.lintegral_prod_right' hu2.ne
    filter_upwards [hfin] with ω hω
    have hf : Measurable fun e => (‖u ω e‖₊ : ℝ≥0∞) ^ 2 := hF.comp measurable_prodMk_left
    have hlim : ∫⁻ _ : E, (0 : ℝ≥0∞) ∂ν = 0 := lintegral_zero
    rw [← hlim]
    simp_rw [← lintegral_indicator (measurableSet_spanningSets ν _).compl]
    refine tendsto_lintegral_of_dominated_convergence' (fun e => (‖u ω e‖₊ : ℝ≥0∞) ^ 2)
      (fun n => (hf.indicator (measurableSet_spanningSets ν n).compl).aemeasurable)
      (fun n => ae_of_all _ fun e => Set.indicator_le_self _ _ e) hω.ne
      (ae_of_all _ fun e => ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := spanningSetsIndex ν e) fun n hn => ?_
    have he : e ∈ spanningSets ν n :=
      monotone_spanningSets ν hn (mem_spanningSetsIndex ν e)
    rw [Set.indicator_of_notMem (fun h : e ∈ (spanningSets ν n)ᶜ => h he)]
  have hlim : ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P = 0 := lintegral_zero
  rw [← hlim]
  refine tendsto_lintegral_of_dominated_convergence' (fun ω => ∫⁻ e, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν)
    (fun n => ?_) (fun n => ae_of_all _ fun ω => setLIntegral_le_lintegral _ _) hu2.ne hin
  exact (hF.lintegral_prod_right' (ν := ν.restrict (spanningSets ν n)ᶜ)).aemeasurable

/-- **The elementary cell marks are dense.** For a finite measure `P`, a sub-σ-algebra `m` and a
σ-finite `ν`, every cell mark `u` for `m` is a limit of elementary cell marks `uₙ` in
`L²(P ⊗ ν)`: `𝔼 ∫_E (uₙ − u)² dν → 0`. -/
theorem exists_elemMark_tendsto [IsFiniteMeasure P] [SigmaFinite ν] (hm : m ≤ mΩ)
    {u : Ω → E → ℝ} (hu : IsCellMark m P ν u) :
    ∃ g : ℕ → ElemMark m ν, Tendsto (fun n => ∫⁻ ω, ∫⁻ e,
      (‖(g n).toFun ω e - u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P) atTop (𝓝 0) := by
  have hum := hu.measurable hm
  have key : ∀ n : ℕ, ∃ g : ElemMark m ν, ∫⁻ ω, ∫⁻ e, (‖g.toFun ω e - u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P
      ≤ (n : ℝ≥0∞)⁻¹ ^ 2
        + ∫⁻ ω, ∫⁻ e in (spanningSets ν n)ᶜ, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P := by
    intro n
    set S := spanningSets ν n with hSdef
    have hS : MeasurableSet S := measurableSet_spanningSets ν n
    have hSν : ν S ≠ ⊤ := (measure_spanningSets_lt_top ν n).ne
    haveI : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.mpr hSν
    haveI : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
    have hsplit : ∀ (G : Ω → E → ℝ), (∀ ω, Measurable (G ω)) → ∫⁻ ω, ∫⁻ e,
        (‖S.indicator (G ω) e - u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P
        = ∫⁻ ω, ((∫⁻ e in S, (‖G ω e - u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν)
          + ∫⁻ e in Sᶜ, (‖u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν) ∂P := by
      intro G hG
      refine lintegral_congr fun ω => ?_
      rw [← lintegral_add_compl _ hS]
      congr 1
      · refine setLIntegral_congr_fun hS fun e he => ?_
        rw [Set.indicator_of_mem he]
      · refine setLIntegral_congr_fun hS.compl fun e he => ?_
        rw [Set.indicator_of_notMem he, zero_sub, nnnorm_neg]
    letI : MeasurableSpace Ω := m
    set μ : Measure (Ω × E) := (P.trim hm).prod (ν.restrict S) with hμ
    have hF2 : ∀ {G : Ω × E → ℝ}, Measurable G → ∫⁻ q, (‖G q‖₊ : ℝ≥0∞) ^ 2 ∂μ
        = ∫⁻ ω, ∫⁻ e in S, (‖G (ω, e)‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P := fun hG =>
      lintegral_prod_trim_left hm (hG.nnnorm.coe_nnreal_ennreal.pow_const 2)
    have hf : MemLp (Function.uncurry u) 2 μ := by
      refine memLp_two_of_lintegral_enorm_sq_lt_top hu.1.aestronglyMeasurable ?_
      simp_rw [enorm_eq_nnnorm]
      rw [hF2 hu.1]
      exact lt_of_le_of_lt (lintegral_mono fun ω => setLIntegral_le_lintegral _ _) hu.2
    obtain ⟨g, hg, hgerr⟩ := rectSimple_dense_L2 μ hf
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
    obtain ⟨K, a, A, B, hA, hB, hgeq⟩ := hg.eq_finSum
    let g' : ElemMark m ν :=
      { K := K
        a := a
        A := A
        B := (fun k => B k ∩ S)
        measurableSet_A := hA
        measurableSet_B := (fun k => (hB k).inter hS)
        measure_B_ne_top := (fun k => ne_top_of_le_ne_top hSν
          (measure_mono Set.inter_subset_right)) }
    refine ⟨g', ?_⟩
    have htoFun : ∀ ω e, g'.toFun ω e = S.indicator (fun e => g (ω, e)) e := by
      intro ω e
      simp only [g', ElemMark.toFun, ElemMark.coeff]
      by_cases he : e ∈ S
      · rw [Set.indicator_of_mem he, hgeq]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        by_cases hk : e ∈ B k
        · rw [Set.indicator_of_mem (show e ∈ B k ∩ S from ⟨hk, he⟩),
            Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem (show e ∉ B k ∩ S from fun h => hk h.1),
            Set.indicator_of_notMem hk]
      · rw [Set.indicator_of_notMem he]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Set.indicator_of_notMem (show e ∉ B k ∩ S from fun h => he h.2), mul_zero]
    have hgm : Measurable g := hg.measurable
    simp_rw [htoFun]
    rw [hsplit (fun ω e => g (ω, e)) fun ω => hgm.comp measurable_prodMk_left,
      lintegral_add_left]
    · gcongr
      have h1 : ∫⁻ ω, ∫⁻ e in S, (‖g (ω, e) - u ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P
          = eLpNorm (Function.uncurry u - g) 2 μ ^ 2 := by
        rw [Brownian.Ito.eLpNorm_sq_eq_lintegral, hF2 (hu.1.sub hgm)]
        refine lintegral_congr fun ω => lintegral_congr fun e => ?_
        rw [Pi.sub_apply, ← nnnorm_neg, neg_sub]
        rfl
      rw [h1]
      exact pow_le_pow_left' hgerr 2
    · exact (((hgm.sub hu.1).nnnorm.coe_nnreal_ennreal.pow_const 2).lintegral_prod_right'
        (ν := ν.restrict S)).mono hm le_rfl
  choose g hg using key
  refine ⟨g, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    hg⟩
  have h1 : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ ^ 2) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_pow 2).tendsto 0).comp ENNReal.tendsto_inv_nat_nhds_zero
    simpa [Function.comp_def] using this
  simpa using h1.add (tendsto_lintegral_compl_spanningSets hum hu.2)

end Dissertation.Aposteriori
