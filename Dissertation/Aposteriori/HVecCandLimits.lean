/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecContinuationStep
import Dissertation.Aposteriori.HVecCandSub
import Dissertation.Aposteriori.HVecLinearBaseBound
import Dissertation.Aposteriori.Benchmark
import Dissertation.Aposteriori.HVecDpiTriangle

/-!
# Limits of candidates in `L²`

A sequence of `m`-measurable functions that is Cauchy in `L²` energy converges in energy to an
`m`-measurable limit, the `L²` distance of two such functions being their energy. Conditional
expectations are `L²` contractions. The orthogonal martingale of a candidate is the conditional
expectation of its terminal value, and an `L²` limit of admissible orthogonal martingales (starting
at zero, with martingale increments orthogonal to the increments of the driver) is admissible.

## Main statements

* `dist_toLpMeas_sq` — the squared `L²` distance of two `m`-measurable functions is their energy.
* `exists_tendsto_energy` — an energy-Cauchy sequence converges in energy.
* `integral_sq_condExp_le` — `∫ (E[g | m])² ≤ ∫ g²`.
* `cand_M_ae_eq_condExp` — the orthogonal martingale is the conditional expectation of its
  terminal value.
* `admissible_of_tendsto` — an `L²` limit of admissible orthogonal martingales is admissible.
* `cand_Dpi_ge` — the energy of a coordinate of `Dπ` is at most `Dπ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Dissertation.Aposteriori

open Dissertation.CoupledFBSDEJ Dissertation.OneStep

section Complete

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The squared `L²` distance of two `m`-measurable functions is their energy `∫ ‖U − V‖²`. -/
theorem dist_toLpMeas_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : MeasurableSpace Ω) {U V : Ω → E} (hU : MemLp U 2 P) (hUm : StronglyMeasurable[m] U)
    (hV : MemLp V 2 P) (hVm : StronglyMeasurable[m] V) :
    dist (toLpMeas m hU hUm) (toLpMeas m hV hVm) ^ 2 = ∫ ω, ‖U ω - V ω‖ ^ 2 ∂P := by
  rw [dist_eq_norm, ← toLpMeas_sub, norm_toLpMeas_sq]
  rfl

/-- A sequence of `m`-measurable `L²` functions that is Cauchy in energy converges in energy to
an `m`-measurable `L²` function. -/
theorem exists_tendsto_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (g : ℕ → Ω → E)
    (hg : ∀ j, MemLp (g j) 2 P) (hgm : ∀ j, StronglyMeasurable[m] (g j))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ j : ℕ, K ≤ j →
      ∫ ω, ‖g i ω - g j ω‖ ^ 2 ∂P < ε) :
    ∃ g' : Ω → E, MemLp g' 2 P ∧ StronglyMeasurable[m] g' ∧
      Tendsto (fun j => ∫ ω, ‖g j ω - g' ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  haveI : Fact (m ≤ mΩ) := ⟨hm⟩
  set F : ℕ → @lpMeas Ω E ℝ _ _ _ m mΩ 2 P := fun j => toLpMeas m (hg j) (hgm j)
  have hcs : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨K, fun i hi j hj => ?_⟩
    have h := hK i hi j hj
    rw [← dist_toLpMeas_sq m (hg i) (hgm i) (hg j) (hgm j)] at h
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).mp h
  obtain ⟨F', hF'⟩ := cauchySeq_tendsto_of_complete hcs
  obtain ⟨g', hg'm, hg'ae⟩ := lpMeas.aestronglyMeasurable F'
  have h2 : MemLp g' 2 P := (Lp.memLp _).ae_eq hg'ae
  refine ⟨g', h2, hg'm, ?_⟩
  have hF'eq : toLpMeas m h2 hg'm = F' := by
    refine Subtype.ext ?_
    rw [coe_toLpMeas, ← Lp.toLp_coeFn (F' : Lp E 2 P) (Lp.memLp _)]
    exact MemLp.toLp_congr _ _ hg'ae.symm
  have he : ∀ j, ∫ ω, ‖g j ω - g' ω‖ ^ 2 ∂P = dist (F j) F' ^ 2 := fun j => by
    rw [← hF'eq, dist_toLpMeas_sq]
  simp_rw [he]
  simpa using ((tendsto_iff_dist_tendsto_zero.mp hF').pow 2)

/-- `∫ (E[g | m])² ≤ ∫ g²` for a square-integrable real `g`. -/
theorem integral_sq_condExp_le {m : MeasurableSpace Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    ∫ ω, (P[g | m] ω) ^ 2 ∂P ≤ ∫ ω, g ω ^ 2 ∂P := by
  have h := integral_norm_condExp_rpow_le (μ := P) (m := m) (p := 2) one_le_two (f := g)
    (by simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_sq)
  simpa [Real.norm_eq_abs, sq_abs] using h

variable [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {N n m : ℕ} {D : HGridDrivers P N H}

/-- The orthogonal martingale of a candidate is the conditional expectation of its terminal
value. -/
theorem cand_M_ae_eq_condExp (Θ : HVecCand D n m) (c : Fin m) (i : Fin (N + 1)) :
    Θ.M c i =ᵐ[P] P[Θ.M c (Fin.last N) | D.ℱ i] := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [condExp_of_stronglyMeasurable (D.le_ambient _) (Θ.adapted_M c _)
      ((Θ.memLp_M c _).integrable one_le_two)]
  | cast i ih =>
    have ht := condExp_condExp_of_le (μ := P) (f := Θ.M c (Fin.last N))
      (D.mono Fin.castSucc_lt_succ.le) (D.le_ambient i.succ)
    have hc : P[P[Θ.M c (Fin.last N) | D.ℱ i.succ] | D.ℱ i.castSucc]
        =ᵐ[P] P[Θ.M c i.succ | D.ℱ i.castSucc] := condExp_congr_ae ih.symm
    have hsub := condExp_sub ((Θ.memLp_M c i.succ).integrable one_le_two)
      ((Θ.memLp_M c i.castSucc).integrable one_le_two) (D.ℱ i.castSucc)
    have hself : P[Θ.M c i.castSucc | D.ℱ i.castSucc] = Θ.M c i.castSucc :=
      condExp_of_stronglyMeasurable (D.le_ambient _) (Θ.adapted_M c _)
        ((Θ.memLp_M c _).integrable one_le_two)
    have hmart := Θ.M_mart c i
    filter_upwards [ht, hc, hsub, hmart] with ω e1 e2 e3 e4
    rw [hself] at e3
    simp only [Pi.sub_apply, Pi.zero_apply] at e3 e4
    rw [← e1, e2]
    have e5 : P[Θ.M c i.succ - Θ.M c i.castSucc | D.ℱ i.castSucc] ω = 0 := e4
    linarith

/-- **An `L²` limit of admissible orthogonal martingales is admissible**: if `M j → M'` in `L²`
on every coordinate and at every node and every `M j` starts at `0`, has martingale increments
and increments orthogonal to the increments `Iᵢ U`, so does `M'`. -/
theorem admissible_of_tendsto (M : ℕ → Fin m → Fin (N + 1) → Ω → ℝ)
    (M' : Fin m → Fin (N + 1) → Ω → ℝ) (hM : ∀ j c k, MemLp (M j c k) 2 P)
    (hM' : ∀ c k, MemLp (M' c k) 2 P) (h0 : ∀ j c, M j c 0 =ᵐ[P] 0)
    (hmart : ∀ j c (i : Fin N),
      P[fun ω => M j c i.succ ω - M j c i.castSucc ω | D.ℱ i.castSucc] =ᵐ[P] 0)
    (horth : ∀ j c (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 P),
      inner ℝ ((D.step i).I U) ((hM j c i.succ).toLp _ - (hM j c i.castSucc).toLp _) = 0)
    (hlim : ∀ c k, Tendsto (fun j => ∫ ω, (M j c k ω - M' c k ω) ^ 2 ∂P) atTop (𝓝 0)) :
    (∀ c, M' c 0 =ᵐ[P] 0)
      ∧ (∀ c (i : Fin N),
        P[fun ω => M' c i.succ ω - M' c i.castSucc ω | D.ℱ i.castSucc] =ᵐ[P] 0)
      ∧ ∀ c (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 P),
        inner ℝ ((D.step i).I U) ((hM' c i.succ).toLp _ - (hM' c i.castSucc).toLp _) = 0 := by
  have hconv : ∀ c k, Tendsto (fun j => (hM j c k).toLp (M j c k)) atTop
      (𝓝 ((hM' c k).toLp (M' c k))) := by
    intro c k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ j, ‖(hM j c k).toLp (M j c k) - (hM' c k).toLp (M' c k)‖
        = Real.sqrt (∫ ω, (M j c k ω - M' c k ω) ^ 2 ∂P) := fun j => by
      rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq]
      rfl
    simp_rw [e]
    simpa using (hlim c k).sqrt
  have hzero : ∀ {g : Ω → ℝ}, MemLp g 2 P → (∀ ε : ℝ, 0 < ε → ∫ ω, g ω ^ 2 ∂P ≤ ε) →
      g =ᵐ[P] 0 := fun {g} hg hε => by
    have hI : ∫ ω, g ω ^ 2 ∂P = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε' => by simpa using hε ε hε')
        (integral_nonneg fun _ => sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
      hg.integrable_sq).mp hI] with ω h
    exact (pow_eq_zero_iff two_ne_zero).mp h
  have hsmall : ∀ c k, ∀ ε : ℝ, 0 < ε → ∃ j, ∫ ω, (M j c k ω - M' c k ω) ^ 2 ∂P < ε :=
    fun c k ε hε => ((hlim c k).eventually (gt_mem_nhds hε)).exists
  refine ⟨fun c => hzero (hM' c 0) fun ε hε => ?_, fun c i => ?_, fun c i U => ?_⟩
  · obtain ⟨j, hj⟩ := hsmall c 0 ε hε
    have e : ∫ ω, (M j c 0 ω - M' c 0 ω) ^ 2 ∂P = ∫ ω, M' c 0 ω ^ 2 ∂P :=
      integral_congr_ae (by filter_upwards [h0 j c] with ω h; simp [h])
    rw [← e]
    exact hj.le
  · set g := fun ω => M' c i.succ ω - M' c i.castSucc ω with hg
    have hg2 : MemLp g 2 P := (hM' c i.succ).sub (hM' c i.castSucc)
    refine hzero (hg2.condExp one_le_two) fun ε hε => ?_
    obtain ⟨K₁, hK₁⟩ := (eventually_atTop.mp
      ((hlim c i.succ).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))))
    obtain ⟨K₂, hK₂⟩ := (eventually_atTop.mp
      ((hlim c i.castSucc).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))))
    set j := max K₁ K₂
    have h1 := hK₁ j (le_max_left _ _)
    have h2 := hK₂ j (le_max_right _ _)
    set gj := fun ω => M j c i.succ ω - M j c i.castSucc ω with hgj
    have hgj2 : MemLp gj 2 P := (hM j c i.succ).sub (hM j c i.castSucc)
    have hae : (fun ω => (P[g | D.ℱ i.castSucc] ω) ^ 2)
        =ᵐ[P] fun ω => (P[g - gj | D.ℱ i.castSucc] ω) ^ 2 := by
      filter_upwards [condExp_sub (hg2.integrable one_le_two) (hgj2.integrable one_le_two)
        (D.ℱ i.castSucc), hmart j c i] with ω e1 e2
      rw [e1, Pi.sub_apply]
      change _ = (_ - P[gj | D.ℱ i.castSucc] ω) ^ 2
      rw [show P[gj | D.ℱ i.castSucc] ω = 0 from e2]
      ring
    rw [integral_congr_ae hae]
    refine (integral_sq_condExp_le (hg2.sub hgj2)).trans ?_
    have hpt : ∀ ω, (g - gj) ω ^ 2 ≤ 2 * (M j c i.succ ω - M' c i.succ ω) ^ 2
        + 2 * (M j c i.castSucc ω - M' c i.castSucc ω) ^ 2 := fun ω => by
      simp only [hg, hgj, Pi.sub_apply]
      nlinarith [sq_nonneg (M j c i.succ ω - M' c i.succ ω + (M j c i.castSucc ω
        - M' c i.castSucc ω))]
    have i1 : Integrable (fun ω => (M j c i.succ ω - M' c i.succ ω) ^ 2) P :=
      ((hM j c i.succ).sub (hM' c i.succ)).integrable_sq
    have i2 : Integrable (fun ω => (M j c i.castSucc ω - M' c i.castSucc ω) ^ 2) P :=
      ((hM j c i.castSucc).sub (hM' c i.castSucc)).integrable_sq
    calc ∫ ω, (g - gj) ω ^ 2 ∂P
        ≤ ∫ ω, (2 * (M j c i.succ ω - M' c i.succ ω) ^ 2
          + 2 * (M j c i.castSucc ω - M' c i.castSucc ω) ^ 2) ∂P :=
          integral_mono (hg2.sub hgj2).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) hpt
      _ = 2 * ∫ ω, (M j c i.succ ω - M' c i.succ ω) ^ 2 ∂P
          + 2 * ∫ ω, (M j c i.castSucc ω - M' c i.castSucc ω) ^ 2 ∂P := by
          rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ ε := by linarith
  · have hlim' := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (D.step i).I U))
      ((hconv c i.succ).sub (hconv c i.castSucc))
    simp_rw [horth _ c i U] at hlim'
    exact tendsto_nhds_unique hlim' tendsto_const_nhds

omit [IsProbabilityMeasure P] in
/-- The energy of a coordinate of `Dπ` is at most `Dπ`. -/
theorem cand_Dpi_ge (Θ Θ' : HVecCand D n m) :
    (∀ a k, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P ≤ Θ.Dpi Θ')
    ∧ (∀ c k, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P ≤ Θ.Dpi Θ')
    ∧ (∀ c i, D.τ * ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P ≤ Θ.Dpi Θ')
    ∧ (∀ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P ≤ Θ.Dpi Θ') := by
  have iX : ∀ a k, 0 ≤ ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P :=
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have iY : ∀ c k, 0 ≤ ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P :=
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have iZ : ∀ c i, 0 ≤ ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P :=
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have iM : ∀ c, 0 ≤ ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P :=
    fun _ => integral_nonneg fun _ => sq_nonneg _
  have sX : ∀ a k, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P
      ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P) := fun a k =>
    (Finset.single_le_sum (fun a _ => iX a k) (Finset.mem_univ a)).trans
      (Finset.le_sup' (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P) (Finset.mem_univ k))
  have sY : ∀ c k, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P
      ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P) := fun c k =>
    (Finset.single_le_sum (fun c _ => iY c k) (Finset.mem_univ c)).trans
      (Finset.le_sup' (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P) (Finset.mem_univ k))
  have sZ : ∀ c i, D.τ * ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P
      ≤ ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P := fun c i =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun c _ => iZ c i) (Finset.mem_univ c))
      D.τ_nonneg).trans (Finset.single_le_sum
        (f := fun i => D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P)
        (fun i _ => mul_nonneg D.τ_nonneg (Finset.sum_nonneg fun c _ => iZ c i))
        (Finset.mem_univ i))
  have sM : ∀ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P
      ≤ ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P := fun c =>
    Finset.single_le_sum (fun c _ => iM c) (Finset.mem_univ c)
  have nX : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P) :=
    (Finset.sum_nonneg fun a _ => iX a 0).trans
      (Finset.le_sup' (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P) (Finset.mem_univ 0))
  have nY : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P) :=
    (Finset.sum_nonneg fun c _ => iY c 0).trans
      (Finset.le_sup' (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P) (Finset.mem_univ 0))
  have nZ : 0 ≤ ∑ i, D.τ * ∑ c, ∫ ω, ‖Θ.Z c i ω - Θ'.Z c i ω‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ => mul_nonneg D.τ_nonneg (Finset.sum_nonneg fun c _ => iZ c i)
  have nM : 0 ≤ ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P :=
    Finset.sum_nonneg fun c _ => iM c
  unfold HVecCand.Dpi
  refine ⟨fun a k => ?_, fun c k => ?_, fun c i => ?_, fun c => ?_⟩
  · linarith [sX a k]
  · linarith [sY c k]
  · linarith [sZ c i]
  · linarith [sM c]

end Complete

end Dissertation.Aposteriori
