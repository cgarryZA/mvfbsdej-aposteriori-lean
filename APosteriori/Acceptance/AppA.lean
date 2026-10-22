/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppA
import APosteriori.HVecCandLimits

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

* `APosteriori.Acceptance.app_wp_complete` — the admissibility constraints are closed and the
  candidate space is complete in `Dπ`.
* `APosteriori.Acceptance.app_wp_full_tuple_complete` — the candidate space is complete in `Dπ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ APosteriori.OneStep
open APosteriori (admissible_of_tendsto cand_Dpi_ge cand_M_ae_eq_condExp
  exists_tendsto_energy integral_sq_condExp_le)

universe u w

/-- Appendix A.3: the candidate space is complete in the squared stability distance `Dπ`; the
orthogonal martingale of the limit is the conditional expectation of the limit of the terminal
values. -/
theorem app_wp_full_tuple_complete : APosteriori.PaperSpec.app_wp_full_tuple_complete.{u, w} := by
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
theorem app_wp_complete : APosteriori.PaperSpec.app_wp_complete.{u, w} := by
  intro Ω mΩ P _ H _ _ _ N n m D
  exact ⟨fun M M' hM hM' h0 hmart horth hlim =>
      admissible_of_tendsto (D := D) M M' hM hM' h0 hmart horth hlim,
    app_wp_full_tuple_complete P N n m D⟩

end APosteriori.Acceptance
