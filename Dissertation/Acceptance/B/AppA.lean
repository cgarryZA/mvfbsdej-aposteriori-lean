/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.AppA
import Dissertation.Aposteriori.HVecDpiTriangle
import Dissertation.OneStep.L2Increments

/-!
# The continuation of Appendix A.3: completeness

The candidate space is complete in the squared stability distance `Dπ`. A `Dπ`-Cauchy sequence is
Cauchy in `L²` in every forward and backward state, every integrand and every terminal martingale
value, so each converges in `L²` to a measurable limit adapted to the same node σ-algebra. The
orthogonal martingale of a candidate is the conditional expectation of its terminal value, and
conditional expectations are `L²` contractions, so the conditional expectations of the limit of the
terminal values form a martingale that starts at zero and is orthogonal to the increments of the
driver.

## Main statements

* `Dissertation.Acceptance.B.admissible_of_tendsto` — an `L²` limit of admissible orthogonal
  martingales is admissible.
* `Dissertation.Acceptance.B.app_wp_complete` — the admissibility constraints are closed and the
  candidate space is complete in `Dπ`.
* `Dissertation.Acceptance.B.cand_M_ae_eq_condExp` — the orthogonal martingale of a candidate is
  the conditional expectation of its terminal value.
* `Dissertation.Acceptance.B.app_wp_full_tuple_complete` — the candidate space is complete in `Dπ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Dissertation.Acceptance.B

open Dissertation.CoupledFBSDEJ Dissertation.OneStep

universe u w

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

/-- Appendix A.3: the candidate space is complete in the squared stability distance `Dπ`; the
orthogonal martingale of the limit is the conditional expectation of the limit of the terminal
values. -/
theorem app_wp_full_tuple_complete : PaperSpec.B.app_wp_full_tuple_complete.{u, w} := by
  intro Ω mΩ P _ H _ _ _ N n m D f hf
  have hcX : ∀ a k, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ j : ℕ, K ≤ j →
      ∫ ω, ‖(f i).X a k ω - (f j).X a k ω‖ ^ 2 ∂P < ε := fun a k ε hε => by
    obtain ⟨K, hK⟩ := hf ε hε
    refine ⟨K, fun i hi j hj => ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    exact ((cand_Dpi_ge (f i) (f j)).1 a k).trans_lt (hK i hi j hj)
  have hcY : ∀ c k, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ j : ℕ, K ≤ j →
      ∫ ω, ‖(f i).Y c k ω - (f j).Y c k ω‖ ^ 2 ∂P < ε := fun c k ε hε => by
    obtain ⟨K, hK⟩ := hf ε hε
    refine ⟨K, fun i hi j hj => ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    exact ((cand_Dpi_ge (f i) (f j)).2.1 c k).trans_lt (hK i hi j hj)
  have hcZ : ∀ c l, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ j : ℕ, K ≤ j →
      ∫ ω, ‖(f i).Z c l ω - (f j).Z c l ω‖ ^ 2 ∂P < ε := fun c l ε hε => by
    obtain ⟨K, hK⟩ := hf (D.τ * ε) (mul_pos D.τ_pos hε)
    refine ⟨K, fun i hi j hj => ?_⟩
    exact lt_of_mul_lt_mul_left (((cand_Dpi_ge (f i) (f j)).2.2.1 c l).trans_lt (hK i hi j hj))
      D.τ_nonneg
  have hcM : ∀ c, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ j : ℕ, K ≤ j →
      ∫ ω, ‖(f i).M c (Fin.last N) ω - (f j).M c (Fin.last N) ω‖ ^ 2 ∂P < ε := fun c ε hε => by
    obtain ⟨K, hK⟩ := hf ε hε
    refine ⟨K, fun i hi j hj => ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    exact ((cand_Dpi_ge (f i) (f j)).2.2.2 c).trans_lt (hK i hi j hj)
  choose X' hX2 hXm hXt using fun a k => exists_tendsto_energy (D.le_ambient k)
    (fun j => (f j).X a k) (fun j => (f j).memLp_X a k) (fun j => (f j).adapted_X a k) (hcX a k)
  choose Y' hY2 hYm hYt using fun c k => exists_tendsto_energy (D.le_ambient k)
    (fun j => (f j).Y c k) (fun j => (f j).memLp_Y c k) (fun j => (f j).adapted_Y c k) (hcY c k)
  choose Z' hZ2 hZm hZt using fun c (l : Fin N) => exists_tendsto_energy
    (D.le_ambient l.castSucc) (fun j => (f j).Z c l) (fun j => (f j).memLp_Z c l)
    (fun j => (f j).adapted_Z c l) (hcZ c l)
  choose M' hM2 hMm hMt using fun c => exists_tendsto_energy (D.le_ambient (Fin.last N))
    (fun j => (f j).M c (Fin.last N)) (fun j => (f j).memLp_M c (Fin.last N))
    (fun j => (f j).adapted_M c (Fin.last N)) (hcM c)
  have hMc : ∀ c (i : Fin (N + 1)), MemLp (P[M' c | D.ℱ i]) 2 P :=
    fun c _ => (hM2 c).condExp one_le_two
  have hMlast : ∀ c, P[M' c | D.ℱ (Fin.last N)] = M' c := fun c =>
    condExp_of_stronglyMeasurable (D.le_ambient _) (hMm c) ((hM2 c).integrable one_le_two)
  have hMconv : ∀ c (i : Fin (N + 1)),
      Tendsto (fun j => ((f j).memLp_M c i).toLp ((f j).M c i)) atTop
        (𝓝 ((hMc c i).toLp (P[M' c | D.ℱ i]))) := by
    intro c i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (g := fun j => Real.sqrt (∫ ω, ‖(f j).M c (Fin.last N) ω - M' c ω‖ ^ 2 ∂P)) ?_
    · rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq]
      refine Real.sqrt_le_sqrt ?_
      have hae : (fun ω => ((f j).M c i - P[M' c | D.ℱ i]) ω ^ 2)
          =ᵐ[P] fun ω => (P[(f j).M c (Fin.last N) - M' c | D.ℱ i] ω) ^ 2 := by
        filter_upwards [cand_M_ae_eq_condExp (f j) c i,
          condExp_sub (((f j).memLp_M c (Fin.last N)).integrable one_le_two)
            ((hM2 c).integrable one_le_two) (D.ℱ i)] with ω h1 h2
        rw [Pi.sub_apply, h1, h2, Pi.sub_apply]
      rw [integral_congr_ae hae]
      refine (integral_sq_condExp_le (((f j).memLp_M c _).sub (hM2 c))).trans (le_of_eq ?_)
      simp [Real.norm_eq_abs, sq_abs]
    · simpa using (hMt c).sqrt
  refine ⟨{ X := X', Y := Y', Z := Z', M := fun c i => P[M' c | D.ℱ i]
            memLp_X := hX2, adapted_X := hXm, memLp_Y := hY2, adapted_Y := hYm
            memLp_Z := hZ2, adapted_Z := hZm, memLp_M := hMc
            adapted_M := fun c i => stronglyMeasurable_condExp
            M_zero := fun c => ?_
            M_mart := fun c i => ?_
            M_orth := fun c i U => ?_ }, ?_⟩
  · have hlim := (hMconv c 0).norm
    have h0 : ∀ j, ‖((f j).memLp_M c 0).toLp ((f j).M c 0)‖ = 0 := fun j => by
      have hz : ∫ ω, (f j).M c 0 ω ^ 2 ∂P = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))
          (by filter_upwards [(f j).M_zero c] with ω h; simp [h])]
        simp
      exact (pow_eq_zero_iff two_ne_zero).mp ((norm_toLp_sq _).trans hz)
    simp_rw [h0] at hlim
    have hn : ‖(hMc c 0).toLp (P[M' c | D.ℱ 0])‖ = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    have hI : ∫ ω, (P[M' c | D.ℱ 0] ω) ^ 2 ∂P = 0 := by
      rw [← norm_toLp_sq (hMc c 0), hn]
      norm_num
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
      (hMc c 0).integrable_sq).mp hI] with ω h
    exact (pow_eq_zero_iff two_ne_zero).mp h
  · change P[P[M' c | D.ℱ i.succ] - P[M' c | D.ℱ i.castSucc] | D.ℱ i.castSucc] =ᵐ[P] 0
    have h1 := condExp_sub (μ := P) (integrable_condExp (m := D.ℱ i.succ) (f := M' c))
      (integrable_condExp (m := D.ℱ i.castSucc) (f := M' c)) (D.ℱ i.castSucc)
    have h2 := condExp_condExp_of_le (μ := P) (f := M' c) (D.mono Fin.castSucc_lt_succ.le)
      (D.le_ambient i.succ)
    have h3 : P[P[M' c | D.ℱ i.castSucc] | D.ℱ i.castSucc] = P[M' c | D.ℱ i.castSucc] :=
      condExp_of_stronglyMeasurable (D.le_ambient _) stronglyMeasurable_condExp integrable_condExp
    filter_upwards [h1, h2] with ω e1 e2
    rw [e1, Pi.sub_apply, e2, h3, sub_self, Pi.zero_apply]
  · have hlim := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (D.step i).I U))
      ((hMconv c i.succ).sub (hMconv c i.castSucc))
    have h0 : ∀ j, inner ℝ ((D.step i).I U) (((f j).memLp_M c i.succ).toLp ((f j).M c i.succ)
        - ((f j).memLp_M c i.castSucc).toLp ((f j).M c i.castSucc)) = 0 :=
      fun j => (f j).M_orth c i U
    simp_rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · refine squeeze_zero (fun j => (f j).Dpi_nonneg _) (fun j => ?_)
      (g := fun j => ∑ k, ∑ a, ∫ ω, ((f j).X a k ω - X' a k ω) ^ 2 ∂P
        + ∑ k, ∑ c, ∫ ω, ((f j).Y c k ω - Y' c k ω) ^ 2 ∂P
        + ∑ i, D.τ * ∑ c, ∫ ω, ‖(f j).Z c i ω - Z' c i ω‖ ^ 2 ∂P
        + ∑ c, ∫ ω, ((f j).M c (Fin.last N) ω - M' c ω) ^ 2 ∂P) ?_
    · unfold HVecCand.Dpi
      dsimp only
      simp only [hMlast]
      gcongr
      · exact Finset.sup'_le _ _ fun k _ => Finset.single_le_sum
          (f := fun k => ∑ a, ∫ ω, ((f j).X a k ω - X' a k ω) ^ 2 ∂P)
          (fun k _ => Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _)
          (Finset.mem_univ k)
      · exact Finset.sup'_le _ _ fun k _ => Finset.single_le_sum
          (f := fun k => ∑ c, ∫ ω, ((f j).Y c k ω - Y' c k ω) ^ 2 ∂P)
          (fun k _ => Finset.sum_nonneg fun c _ => integral_nonneg fun _ => sq_nonneg _)
          (Finset.mem_univ k)
    · have hXt' : ∀ a k, Tendsto (fun j => ∫ ω, ((f j).X a k ω - X' a k ω) ^ 2 ∂P) atTop
          (𝓝 0) := fun a k => by simpa [Real.norm_eq_abs, sq_abs] using hXt a k
      have hYt' : ∀ c k, Tendsto (fun j => ∫ ω, ((f j).Y c k ω - Y' c k ω) ^ 2 ∂P) atTop
          (𝓝 0) := fun c k => by simpa [Real.norm_eq_abs, sq_abs] using hYt c k
      have hMt' : ∀ c, Tendsto (fun j => ∫ ω, ((f j).M c (Fin.last N) ω - M' c ω) ^ 2 ∂P)
          atTop (𝓝 0) := fun c => by simpa [Real.norm_eq_abs, sq_abs] using hMt c
      have hS := (((tendsto_finsetSum Finset.univ fun k _ =>
          tendsto_finsetSum Finset.univ fun a _ => hXt' a k).add
        (tendsto_finsetSum Finset.univ fun k _ =>
          tendsto_finsetSum Finset.univ fun c _ => hYt' c k)).add
        (tendsto_finsetSum Finset.univ fun i _ =>
          (tendsto_finsetSum Finset.univ fun c _ => hZt c i).const_mul D.τ)).add
        (tendsto_finsetSum Finset.univ fun c _ => hMt' c)
      simpa using hS

/-- Appendix A.3(ii): the admissibility constraints on the orthogonal martingale are closed, and
the candidate space `𝒮_π` is complete in `Dπ`. -/
theorem app_wp_complete : PaperSpec.B.app_wp_complete.{u, w} := by
  intro Ω mΩ P _ H _ _ _ N n m D
  exact ⟨fun M M' hM hM' h0 hmart horth hlim =>
      admissible_of_tendsto (D := D) M M' hM hM' h0 hmart horth hlim,
    app_wp_full_tuple_complete P N n m D⟩

end Dissertation.Acceptance.B
