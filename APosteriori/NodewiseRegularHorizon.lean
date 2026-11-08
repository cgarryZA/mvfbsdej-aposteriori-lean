/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NodewiseRegular
import APosteriori.Spec.Convention31
import MVFBSDEJ.WellPosedness.Remarks.CouplingFormIntegrable
import MVFBSDEJ.WellPosedness.Remarks.UniformVariable

/-!
# The interior conditions at the horizon under coefficient time-regularity

Under the coefficient time-regularity (A5) the interior conditions of (A2) and (A4), imposed for
almost every `t ∈ [0, T]`, hold at every `t ∈ [0, T)`
(`APosteriori.forall_Ico_of_coeffTimeRegular`), and also at the horizon `t = T`, so at every
`t ∈ [0, T]`.

At `T` the inputs are `ℱ_T`-measurable, so they are not inputs at the earlier times `s < T` at
which the conditions are known. The conditions at a time depend on two inputs only through their
joint law `γ`, a coupling of their laws, and over a filtration carrying a uniform variable at
every positive time every coupling is the joint law of two inputs at every time `s > 0`
(`MVFBSDEJ.WellPosedness.System.SupportsUniform.exists_mem_diagonalInputs`). So the conditions at
`s ∈ (0, T)` hold `γ`-almost everywhere, and in expectation against `γ`, for the joint law `γ` of
two inputs at `T`; the growth-weighted time modulus moves them from `s` to `T` as `s ↑ T`, as in
the proof at the earlier times; and the bounds against `γ` are the conditions along the two
inputs.

## Main statements

* `CoeffTimeRegular.exists_left` — a time `s ∈ (0, T)` with `ω(T − s) ≤ ε`.
* `lipInteriorAt_horizon` — the interior bound of (A2) at `T`.
* `mono27At_horizon` — the interior inequality of (A4) at `T`.
* `Spec.forall_Icc_of_coeffTimeRegular` — both at every `t ∈ [0, T]`.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T L β₁ β₂ ε : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d}

/-- **A time to the left of the horizon with a small modulus**: under (A5), for `T > 0` and
`ε > 0`, there is `s ∈ (0, T)` with `ω(T − s) ≤ ε`. -/
theorem CoeffTimeRegular.exists_left (hreg : CoeffTimeRegular T C) (hT : 0 < T) (hε : 0 < ε) :
    ∃ s ∈ Set.Ioo (0 : ℝ) T, timeModulus T C (T - s) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hsmall⟩ := hreg.exists_timeModulus_le hε
  have h1 := le_max_left (T / 2) (T - δ / 2)
  have h2 := le_max_right (T / 2) (T - δ / 2)
  have h3 : max (T / 2) (T - δ / 2) < T := max_lt (by linarith) (by linarith)
  exact ⟨max (T / 2) (T - δ / 2), ⟨by linarith, h3⟩, hsmall _ (by linarith) (by linarith)⟩

/-- **The interior bound of (A2) at the horizon**: over a filtration supporting a uniform variable
at every positive time, under the joint measurability of the coefficients and (A5), for `T > 0`,
if the interior bound holds at every `s ∈ (0, T)` then it holds at `T`. -/
theorem lipInteriorAt_horizon (hT : 0 < T) (hC : CoeffBorel T C)
    (hreg : CoeffTimeRegular T C) (hU : SupportsUniform ℱ P)
    (hL : ∀ s ∈ Set.Ioo (0 : ℝ) T, LipInteriorAt ℱ P s L C) : LipInteriorAt ℱ P T L C := by
  intro p hp p' hp'
  have hpair : AEMeasurable (fun ω => (p.1 ω, p'.1 ω)) P :=
    hp.2.1.aestronglyMeasurable.aemeasurable.prodMk hp'.2.1.aestronglyMeasurable.aemeasurable
  have hγ := isCoupling_of_mem_diagonalInputs hp hp'
  have hTI : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have key : ∀ k : ℕ, ∀ᵐ q ∂(P.map fun ω => (p.1 ω, p'.1 ω)),
      ‖C.b T q.1 p.2 - C.b T q.2 p'.2‖ + ‖C.σ T q.1 p.2 - C.σ T q.2 p'.2‖
          + ‖C.h T q.1 p.2 - C.h T q.2 p'.2‖ + ‖C.f T q.1 p.2 - C.f T q.2 p'.2‖
        ≤ L * (tupleNorm (q.1 - q.2) + w2H p.2 p'.2)
          + 4 * (growthWeight q.1 p.2 + growthWeight q.2 p'.2) * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨s, hs, hωs⟩ := hreg.exists_left hT hε
    have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    have hts : |T - s| ≤ T - s := (abs_of_pos (sub_pos.mpr hs.2)).le
    obtain ⟨r, hr, r', hr', hrl, hrl', hmap⟩ := hU.exists_mem_diagonalInputs hs.1 hγ
    have hrs := hL s hs r hr r' hr'
    rw [hrl, hrl'] at hrs
    have hrpair : AEMeasurable (fun ω => (r.1 ω, r'.1 ω)) P :=
      hr.2.1.aestronglyMeasurable.aemeasurable.prodMk hr'.2.1.aestronglyMeasurable.aemeasurable
    have hγs : ∀ᵐ q ∂(P.map fun ω => (p.1 ω, p'.1 ω)),
        ‖C.b s q.1 p.2 - C.b s q.2 p'.2‖ + ‖C.σ s q.1 p.2 - C.σ s q.2 p'.2‖
            + ‖C.h s q.1 p.2 - C.h s q.2 p'.2‖ + ‖C.f s q.1 p.2 - C.f s q.2 p'.2‖
          ≤ L * (tupleNorm (q.1 - q.2) + w2H p.2 p'.2) := by
      rw [← hmap]
      exact (ae_map_iff hrpair (measurableSet_le
        (measurable_coeffDiff_of_coeffBorel hC hsI p.2 p'.2)
        (measurable_const.mul (measurable_tupleNorm_sub.add measurable_const)))).mpr hrs
    filter_upwards [hγs] with q hq
    have := sum_norm_diagDiff_le_of_timeModulus_le hε.le hωs hTI hsI hts q.1 q.2 p.2 p'.2
    linarith
  filter_upwards [ae_of_ae_map hpair (ae_all_iff.mpr key)] with ω hω
  exact le_of_forall_le_add_mul_one_div hω

/-- **The interior inequality of (A4) at the horizon**: over a filtration supporting a uniform
variable at every positive time, under the joint Borel measurability of §2.2 and (A5), for
`T > 0`, if the interior bound of (A2) holds at `T` and the interior inequality of (A4) holds at
every `s ∈ (0, T)`, then the latter holds at `T`. -/
theorem mono27At_horizon (hT : 0 < T) (hB : CoeffBorelW2 T C) (hreg : CoeffTimeRegular T C)
    (hU : SupportsUniform ℱ P) (hLT : LipInteriorAt ℱ P T L C)
    (hM : ∀ s ∈ Set.Ioo (0 : ℝ) T, Mono27At ℱ P s G β₁ β₂ C) : Mono27At ℱ P T G β₁ β₂ C := by
  intro p hp p' hp'
  have hC := hB.toCoeffBorel
  have hTI : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hpair : AEMeasurable (fun ω => (p.1 ω, p'.1 ω)) P :=
    hp.2.1.aestronglyMeasurable.aemeasurable.prodMk hp'.2.1.aestronglyMeasurable.aemeasurable
  have hγ := isCoupling_of_mem_diagonalInputs hp hp'
  refine (mono27_pair_iff hC hTI hp hp').mpr ?_
  have hintT : Integrable (fun q => interiorPairing (GX G) (GZ G) (GU G ν)
      (diagDiff C T q.1 q.2 p.2 p'.2)) (P.map fun ω => (p.1 ω, p'.1 ω)) := by
    have h := integrable_interiorPairing_of_diagonalLipschitzHAt (G := G) hB hTI
      (Spec.lipInteriorAt_iff_diagonalLipschitzHAt.mp hLT) hp.1 hp'.1 hp.2.1 hp'.2.1
    rw [← hp.2.2, ← hp'.2.2] at h
    exact (integrable_map_measure
      (aestronglyMeasurable_interiorPairing_of_coeffBorel hC hTI G p.2 p'.2 _) hpair).mpr h
  set g : TupleH ν n m d × TupleH ν n m d → ℝ := fun q => ‖GX G‖ * ((growthWeight q.1 p.2
    + growthWeight q.2 p'.2) * tupleNorm (q.1 - q.2)) with hg_def
  have hg : Integrable g (P.map fun ω => (p.1 ω, p'.1 ω)) := by
    have hW := (memLp_growthWeight hp.2.1 p.2).add (memLp_growthWeight hp'.2.1 p'.2)
    have h := (hW.integrable_mul (memLp_tupleNorm_sub hp.2.1 hp'.2.1)).const_mul ‖GX G‖
    have hgc : Continuous g := continuous_const.mul ((((continuous_growthWeight p.2).comp
      continuous_fst).add ((continuous_growthWeight p'.2).comp continuous_snd)).mul
        continuous_tupleNorm_sub)
    haveI : OpensMeasurableSpace (TupleH ν n m d × TupleH ν n m d) := Prod.opensMeasurableSpace
    exact (integrable_map_measure hgc.aestronglyMeasurable hpair).mpr h
  refine ⟨hintT, ?_⟩
  have key : ∀ k : ℕ, ∫ q, interiorPairing (GX G) (GZ G) (GU G ν)
        (diagDiff C T q.1 q.2 p.2 p'.2) ∂(P.map fun ω => (p.1 ω, p'.1 ω))
      ≤ ∫ q, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff C T q.1 q.2 p.2 p'.2)
          ∂(P.map fun ω => (p.1 ω, p'.1 ω))
        + (∫ q, g q ∂(P.map fun ω => (p.1 ω, p'.1 ω))) * (1 / ((k : ℝ) + 1)) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε_def
    have hε : 0 < ε := by positivity
    obtain ⟨s, hs, hωs⟩ := hreg.exists_left hT hε
    have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    have hts : |T - s| ≤ T - s := (abs_of_pos (sub_pos.mpr hs.2)).le
    obtain ⟨r, hr, r', hr', hrl, hrl', hmap⟩ := hU.exists_mem_diagonalInputs hs.1 hγ
    have hs' := (mono27_pair_iff hC hsI hr hr').mp (hM s hs r hr r' hr')
    rw [hrl, hrl', hmap] at hs'
    obtain ⟨hints, hles⟩ := hs'
    have hpt : ∀ q : TupleH ν n m d × TupleH ν n m d,
        interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C T q.1 q.2 p.2 p'.2)
          ≤ interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C s q.1 q.2 p.2 p'.2)
            + ε * g q := fun q =>
      interiorPairing_diagDiff_le_of_timeModulus_le G hε.le hωs hTI hsI hts q.1 q.2 p.2 p'.2
    have hdiss : (fun q : TupleH ν n m d × TupleH ν n m d =>
          dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff C s q.1 q.2 p.2 p'.2))
        = fun q => dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff C T q.1 q.2 p.2 p'.2) :=
      rfl
    rw [hdiss] at hles
    calc ∫ q, interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C T q.1 q.2 p.2 p'.2)
          ∂(P.map fun ω => (p.1 ω, p'.1 ω))
        ≤ ∫ q, (interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C s q.1 q.2 p.2 p'.2)
            + ε * g q) ∂(P.map fun ω => (p.1 ω, p'.1 ω)) :=
          integral_mono hintT (hints.add (hg.const_mul ε)) hpt
      _ = ∫ q, interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C s q.1 q.2 p.2 p'.2)
            ∂(P.map fun ω => (p.1 ω, p'.1 ω))
          + ε * ∫ q, g q ∂(P.map fun ω => (p.1 ω, p'.1 ω)) := by
          rw [integral_add hints (hg.const_mul ε), integral_const_mul]
      _ ≤ _ := by
          have : ε * ∫ q, g q ∂(P.map fun ω => (p.1 ω, p'.1 ω))
              = (∫ q, g q ∂(P.map fun ω => (p.1 ω, p'.1 ω))) * ε := mul_comm _ _
          linarith
  exact le_of_forall_le_add_mul_one_div key

end APosteriori

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T L β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d}

/-- **Under (A5) the interior conditions hold at every time of `[0, T]`**: over a filtration
supporting a uniform variable at every positive time, under the joint Borel measurability of §2.2
and (A5), for `T > 0`, the interior conditions of (A2) and (A4), imposed for almost every
`t ∈ [0, T]`, hold at every `t ∈ [0, T]`, with the same constants. -/
theorem forall_Icc_of_coeffTimeRegular (hT : 0 < T) (hJ : JointBorel T C)
    (hreg : CoeffTimeRegular T C) (hU : SupportsUniform ℱ P)
    (hL : DiagonalLipschitzH ℱ P T L C) (hM : DiagonalMonotone ℱ P T G β₁ β₂ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, LipInteriorAt ℱ P t L C ∧ Mono27At ℱ P t G β₁ β₂ C := by
  have hB := (jointBorel_iff.mp hJ).1
  have hIco : ∀ t ∈ Set.Ico (0 : ℝ) T, LipInteriorAt ℱ P t L C ∧ Mono27At ℱ P t G β₁ β₂ C :=
    fun t ht => by
      obtain ⟨hl, hm⟩ := forall_Ico_of_coeffTimeRegular hB hreg hL hM t ht
      have hl' := lipInteriorAt_iff_diagonalLipschitzHAt.mpr hl
      exact ⟨hl', Mono27At.of_lipInteriorAt hJ ⟨ht.1, ht.2.le⟩ hl' hm⟩
  intro t ht
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hIco t ⟨ht.1, htT⟩
  · have hLt := lipInteriorAt_horizon hT hB.toCoeffBorel hreg hU fun s hs =>
      (hIco s ⟨hs.1.le, hs.2⟩).1
    exact ⟨hLt, mono27At_horizon hT hB hreg hU hLt fun s hs => (hIco s ⟨hs.1.le, hs.2⟩).2⟩

end APosteriori.Spec
