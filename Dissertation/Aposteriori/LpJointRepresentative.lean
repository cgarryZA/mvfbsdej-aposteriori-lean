/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# A jointly measurable representative of a random element of `Lp`

Let `(E, 𝓔, ν)` be a measure space, `F` a complete normed group, `1 ≤ p ≤ ∞` and `m` a
σ-algebra on `Ω`. A random element `U : Ω → Lp F p ν`, strongly measurable for `m`, has a
representative `u : Ω → E → F` that is strongly measurable for `m ⊗ 𝓔` and represents `U ω` for
every `ω`:

`u(ω, ·) = U ω` `ν`-almost everywhere, for all `ω ∈ Ω`.

No finiteness of `ν` and no measure on `Ω` enter. The range of `U` is separable, so it lies in the
closure of the range of a sequence `(dⱼ)` in `Lp F p ν`; let `rⱼ` be a strongly measurable
representative of `dⱼ`. For `k ∈ ℕ` the first index `Nₖ(ω)` with `‖U ω − d_{Nₖ(ω)}‖ < 2⁻ᵏ` is
`m`-measurable, so `uₖ(ω, e) = r_{Nₖ(ω)}(e)` is strongly measurable for `m ⊗ 𝓔`. For fixed `ω`
the sequence `uₖ(ω, ·)` is Cauchy in `Lp` at a geometric rate, so it converges `ν`-almost
everywhere to a representative of `U ω`. The pointwise limit `u(ω, e) = lim uₖ(ω, e)`, taken with
`limUnder`, is strongly measurable because `F` is complete.

## Main definitions

* `lpRep` — a representative, strongly measurable for `m ⊗ 𝓔`, of a strongly `m`-measurable
  random element of `Lp F p ν`.

## Main statements

* `stronglyMeasurable_uncurry_nat_comp` — `(ω, e) ↦ g_{N(ω)}(e)` is strongly measurable for a
  measurable index `N` and strongly measurable `gⱼ`.
* `exists_stronglyMeasurable_uncurry_ae_eq` — a strongly measurable random element of `Lp` has
  a jointly strongly measurable representative, for every `ω`.
* `stronglyMeasurable_uncurry_lpRep`, `measurable_uncurry_lpRep`, `lpRep_ae_eq` — the
  properties of `lpRep`.
-/

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace Dissertation.Aposteriori

variable {Ω E F : Type*} {m : MeasurableSpace Ω} {mE : MeasurableSpace E}

/-- For an `m`-measurable index `N : Ω → ℕ` and strongly measurable `gⱼ : E → G`, the function
`(ω, e) ↦ g_{N(ω)}(e)` is strongly measurable for `m ⊗ 𝓔`. -/
theorem stronglyMeasurable_uncurry_nat_comp {G : Type*} [TopologicalSpace G]
    [PseudoMetrizableSpace G] {g : ℕ → E → G} (hg : ∀ j, StronglyMeasurable (g j))
    {N : Ω → ℕ} (hN : Measurable N) :
    StronglyMeasurable[m.prod mE] fun q : Ω × E => g (N q.1) q.2 := by
  borelize G
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨?_, ?_⟩
  · have h : Measurable fun q : ℕ × E => g q.1 q.2 :=
      measurable_from_prod_countable_right fun j => (hg j).measurable
    exact h.comp ((hN.comp measurable_fst).prodMk measurable_snd)
  · refine (IsSeparable.iUnion fun j => (hg j).isSeparable_range).mono ?_
    rintro _ ⟨q, rfl⟩
    exact Set.mem_iUnion.2 ⟨N q.1, q.2, rfl⟩

variable [NormedAddCommGroup F] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {ν : Measure E}

/-- The range of a strongly measurable random element `U` of `Lp F p ν` lies in the closure of the
range of a sequence `d`: every `U ω` is within any `ε > 0` of some `dⱼ`. -/
theorem exists_seq_forall_exists_edist_lt {U : Ω → Lp F p ν} (hU : StronglyMeasurable[m] U) :
    ∃ d : ℕ → Lp F p ν, ∀ ω, ∀ ε > (0 : ℝ≥0∞), ∃ j, edist (U ω) (d j) < ε := by
  obtain ⟨c, hc, hUc⟩ := hU.isSeparable_range
  obtain ⟨d, hd⟩ := (hc.insert 0).exists_eq_range (Set.insert_nonempty 0 c)
  refine ⟨d, fun ω ε hε => ?_⟩
  obtain ⟨y, hy, hyε⟩ := EMetric.mem_closure_iff.1
    (closure_mono (Set.subset_insert 0 c) (hUc ⟨ω, rfl⟩)) ε hε
  rw [hd] at hy
  obtain ⟨j, rfl⟩ := hy
  exact ⟨j, hyε⟩

/-- **A strongly measurable random element of `Lp` has a jointly strongly measurable
representative.** For a complete normed group `F`, `1 ≤ p ≤ ∞`, any measure `ν` on `(E, 𝓔)` and
`U : Ω → Lp F p ν` strongly measurable for `m`, there is `u : Ω → E → F`, strongly measurable for
`m ⊗ 𝓔`, with `u ω = U ω` `ν`-almost everywhere for every `ω`. -/
theorem exists_stronglyMeasurable_uncurry_ae_eq [CompleteSpace F] {U : Ω → Lp F p ν}
    (hU : StronglyMeasurable[m] U) :
    ∃ u : Ω → E → F, StronglyMeasurable[m.prod mE] (Function.uncurry u) ∧
      ∀ ω, u ω =ᵐ[ν] U ω := by
  classical
  obtain ⟨d, hdense⟩ := exists_seq_forall_exists_edist_lt hU
  set r : ℕ → E → F := fun j => (Lp.aestronglyMeasurable (d j)).mk (d j)
  have hr_sm : ∀ j, StronglyMeasurable (r j) := fun j =>
    (Lp.aestronglyMeasurable (d j)).stronglyMeasurable_mk
  have hr_ae : ∀ j, r j =ᵐ[ν] d j := fun j => (Lp.aestronglyMeasurable (d j)).ae_eq_mk.symm
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ k := fun k =>
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k
  set N : ℕ → Ω → ℕ := fun k ω => Nat.find (hdense ω _ (hpos k))
  have hN_spec : ∀ k ω, edist (U ω) (d (N k ω)) < 2⁻¹ ^ k := fun k ω =>
    Nat.find_spec (hdense ω _ (hpos k))
  have hN_meas : ∀ k, Measurable (N k) := fun k =>
    measurable_find (fun ω => hdense ω _ (hpos k)) fun j =>
      ((continuous_id.edist continuous_const).comp_stronglyMeasurable hU).measurable
        measurableSet_Iio
  set w : ℕ → Ω × E → F := fun k q => r (N k q.1) q.2
  have hw_sm : ∀ k, StronglyMeasurable[m.prod mE] (w k) := fun k =>
    stronglyMeasurable_uncurry_nat_comp hr_sm (hN_meas k)
  have hu_sm : StronglyMeasurable[m.prod mE] fun q => limUnder atTop fun k => w k q :=
    StronglyMeasurable.limUnder hw_sm
  refine ⟨fun ω e => limUnder atTop fun k => w k (ω, e), hu_sm, fun ω => ?_⟩
  set g : E → F := fun e => limUnder atTop fun k => w k (ω, e)
  set f : ℕ → E → F := fun k => r (N k ω)
  have hf_sm : ∀ k, AEStronglyMeasurable (f k) ν := fun k => (hr_sm _).aestronglyMeasurable
  have hg_sm : AEStronglyMeasurable g ν :=
    (hu_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hfU : ∀ k, eLpNorm (f k - ⇑(U ω)) p ν < 2⁻¹ ^ k := by
    intro k
    rw [eLpNorm_congr_ae ((hr_ae (N k ω)).sub EventuallyEq.rfl), ← Lp.edist_def, edist_comm]
    exact hN_spec k ω
  have hcau : ∀ K n n', K ≤ n → K ≤ n' → eLpNorm (f n - f n') p ν < 2 * 2⁻¹ ^ K := by
    intro K n n' hn hn'
    rw [eLpNorm_congr_ae ((hr_ae (N n ω)).sub (hr_ae (N n' ω))), ← Lp.edist_def]
    have h1 : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 one_le_two
    calc edist (d (N n ω)) (d (N n' ω))
        ≤ edist (d (N n ω)) (U ω) + edist (U ω) (d (N n' ω)) := edist_triangle _ _ _
      _ < 2⁻¹ ^ n + 2⁻¹ ^ n' := by
          rw [edist_comm]
          exact ENNReal.add_lt_add (hN_spec n ω) (hN_spec n' ω)
      _ ≤ 2⁻¹ ^ K + 2⁻¹ ^ K :=
          add_le_add (pow_le_pow_right_of_le_one' h1 hn) (pow_le_pow_right_of_le_one' h1 hn')
      _ = 2 * 2⁻¹ ^ K := (two_mul _).symm
  have hB : ∑' K, (2 : ℝ≥0∞) * 2⁻¹ ^ K ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
  have hlim : ∀ᵐ e ∂ν, Tendsto (fun k => f k e) atTop (𝓝 (g e)) := by
    filter_upwards [Lp.ae_tendsto_of_cauchy_eLpNorm hf_sm hp.out hB hcau] with e ⟨l, hl⟩
    rwa [show g e = l from hl.limUnder_eq]
  have hfg : Tendsto (fun k => eLpNorm (g - f k) p ν) atTop (𝓝 0) := by
    simp_rw [eLpNorm_sub_comm g]
    exact Lp.cauchy_tendsto_of_tendsto hf_sm g hB hcau hlim
  have hfU' : Tendsto (fun k => eLpNorm (f k - ⇑(U ω)) p ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))
      (fun _ => zero_le) fun k => (hfU k).le
  have hle : ∀ k, eLpNorm (g - ⇑(U ω)) p ν
      ≤ eLpNorm (g - f k) p ν + eLpNorm (f k - ⇑(U ω)) p ν := fun k => by
      rw [← sub_add_sub_cancel g (f k) ⇑(U ω)]
      exact eLpNorm_add_le (hg_sm.sub (hf_sm k)) ((hf_sm k).sub (Lp.aestronglyMeasurable _))
        hp.out
  have h0 : eLpNorm (g - ⇑(U ω)) p ν = 0 := by
    refine le_antisymm ?_ zero_le
    have := hfg.add hfU'
    rw [add_zero] at this
    exact ge_of_tendsto' this hle
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  filter_upwards [(eLpNorm_eq_zero_iff (hg_sm.sub (Lp.aestronglyMeasurable _)) hp0).1 h0]
    with e he
  exact sub_eq_zero.1 he

variable [CompleteSpace F]

/-- A representative `(ω, e) ↦ u(ω, e)`, strongly measurable for `m ⊗ 𝓔`, of a strongly
`m`-measurable random element `U` of `Lp F p ν`: `u(ω, ·)` represents `U ω` for every `ω`. -/
noncomputable def lpRep {U : Ω → Lp F p ν} (hU : StronglyMeasurable[m] U) : Ω → E → F :=
  (exists_stronglyMeasurable_uncurry_ae_eq (m := m) hU).choose

/-- `lpRep` is strongly measurable for `m ⊗ 𝓔`. -/
theorem stronglyMeasurable_uncurry_lpRep {U : Ω → Lp F p ν} (hU : StronglyMeasurable[m] U) :
    StronglyMeasurable[m.prod mE] (Function.uncurry (lpRep hU)) :=
  (exists_stronglyMeasurable_uncurry_ae_eq hU).choose_spec.1

/-- `lpRep hU ω` is a representative of `U ω`, for every `ω`. -/
theorem lpRep_ae_eq {U : Ω → Lp F p ν} (hU : StronglyMeasurable[m] U) (ω : Ω) :
    lpRep hU ω =ᵐ[ν] U ω :=
  (exists_stronglyMeasurable_uncurry_ae_eq hU).choose_spec.2 ω

/-- `lpRep` is measurable for `m ⊗ 𝓔`, for a Borel σ-algebra on `F`. -/
theorem measurable_uncurry_lpRep [MeasurableSpace F] [BorelSpace F] {U : Ω → Lp F p ν}
    (hU : StronglyMeasurable[m] U) :
    Measurable[m.prod mE] (Function.uncurry (lpRep hU)) :=
  (stronglyMeasurable_uncurry_lpRep hU).measurable

end Dissertation.Aposteriori
