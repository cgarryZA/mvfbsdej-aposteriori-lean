/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.MartingaleEnergy
import APosteriori.Uniform.Growth

/-!
# The orthogonal martingale of the scheme, uniformly in the driver

For a finite mark measure the energy of the orthogonal martingale of the discrete scheme is of
first order, `∑ E|M^π_N|² ≤ C₁ T / N` for `T / N ≤ τ₁`, with `C₁` and `τ₁` depending on the
dimensions, the horizon, the structural constants, the bound `Λ` of the mass of the mark measure and
the bounds of the data alone.

## Main statements

* `MollifiedChain.telConst_mono` — the telescoping constant is monotone in the mass.
* `exists_martingale_energy_le_uniform` — the bound above.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst APosteriori.FrozenLaw

/-- The constant of the telescoping bound is monotone in the mass of the mark measure. -/
theorem MollifiedChain.telConst_mono {n m : ℕ} {T L β γ a Cg B ν₁ ν₂ : ℝ}
    (S : StepConst (4 * L ^ 2) L T β γ a) (G : Matrix (Fin m) (Fin n) ℝ) (hCg : 0 ≤ Cg)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (h : ν₁ ≤ ν₂) :
    MollifiedChain.telConst S G Cg ν₁ B ≤ MollifiedChain.telConst S G Cg ν₂ B := by
  unfold MollifiedChain.telConst StepConst.CM
  gcongr

variable {d n m : ℕ} {T : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {L α β₁ β₂ : ℝ}

/-- **The orthogonal martingale of the discrete scheme is of first order, uniformly in the driver**:
there are `C₁` and `τ₁ > 0`, depending on the structural constants and the bounds `Λ`, `K₀`, `Kξ`
alone, with `∑ E|M^π_N|² ≤ C₁ T / N` for `T / N ≤ τ₁`, for every driver with mark measure of mass
at most `Λ`, all coefficients with the pointwise conditions whose squared values at the origin of
the nodes are at most `K₀` and all initial values with second moment at most `Kξ`. -/
theorem exists_martingale_energy_le_uniform (hd : 0 < d) (hG : G.rank = min m n) (hm : m ≠ 0)
    (hn : n ≠ 0) (hc : Constants n m α β₁ β₂) (hL : 0 ≤ L) (hT : 0 < T) (Λ K₀ Kξ : ℝ) :
    ∃ C₁ τ₁ : ℝ, 0 ≤ C₁ ∧ 0 < τ₁ ∧ ∀ {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
      {E : Type v} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
      [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
      (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P), ν.real Set.univ ≤ Λ →
      ∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₁ →
      ∀ C : Coeffs ν n m d, PointwiseHyps G L α β₁ β₂ C → JointBorel T C → OriginBound C T N K₀ →
      ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin n), MemLp ξ₀ 2 P →
        StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P ≤ C₁ * (T / N) := by
  obtain ⟨β, γ, a, hR', S, -⟩ := exists_levy_constants_uniform.{v} (L := L) hc hG hT.le
  have hrel := constRelOfRank_pos (β₁ := β₁) hG hm hn (by positivity : 0 ≤ 10 * L ^ 2) hT.le
    hc.α_nonneg hc.β₂_nonneg
  set R := constRelOfRank G (10 * L ^ 2) T α β₁ β₂ with hRdef
  set Dc := distConst G L T α β₁ β₂ K₀ Kξ (S.Cv (GX G)) with hDc
  set sb := solBound G L T α β₁ β₂ K₀ Kξ with hsb
  set B := 2 * Dc + 2 * sb with hB
  set F := 2 * K₀ + 48 * L ^ 2 * (Dc + sb) with hF
  have hβ : 0 ≤ β := (hR' (0 : Measure PUnit) d).β_nonneg
  obtain ⟨Cg, hCg, hgrow⟩ := S.exists_growth_uniform.{u, v, v} (by positivity) hβ (GX G)
    ((1 + S.Cv (GX G)) * Real.sqrt (3 * B + 2 * F) + Real.sqrt K₀ + S.Cv (GX G)) K₀
  set tc := MollifiedChain.telConst S G Cg Λ B with htc
  refine ⟨2 * |Dc| + 2 * |tc|, min (min 1 S.τ₀) (min (meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    (1 / (2 * (288 * L ^ 2 * R + 1)))), by positivity,
    lt_min (lt_min one_pos S.τ₀_pos) (lt_min (meshOfRank_pos hG hm hn (by positivity) hT.le
      hc.α_nonneg hc.β₂_nonneg) (by positivity)), ?_⟩
  intro Ω 𝒢₀ mΩ E mE P _ ν _ _ D h𝒢₀ hind₀ hΛ N hτ hτs C hC hJ h0 ξ₀ hξ hξm hKξ Θπ hπs hπ hπ0
  have hR := hR' ν d
  have hNz : NeZero N := ⟨fun h => by simp [h] at hτ⟩
  have t1 : T / N ≤ 1 := hτs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : T / N ≤ S.τ₀ := hτs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 := hτs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : 288 * L ^ 2 * R * (T / N) ≤ 1 / 2 := by
    have h := hτs.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [hτ.le]
  obtain ⟨Q⟩ := nonempty_mollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S hR hNz.pos t2 hC
    (by positivity : 0 < (T / N) ^ 2) hξ hξm
  have hξm' : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀ := by
    rw [levyL2GridDriversEnl_ℱ_zero]
    exact hξm
  have hz := dpi_zeroCand_le hG hm hn hc hL hC hJ h0 t3 hKξ hξ hπs hπ hπ0
  have hD := Q.dpi_cand_le hG hm hn hc hL hC hJ h0 t3 hKξ hξ hπs hπ hπ0 hξm' t1 t4
  rw [← hDc] at hD
  rw [← hsb] at hz
  have hD0 : 0 ≤ (Q.cand hξ hξm').Dpi Θπ.cand :=
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _).trans
      (HVecCand.sum_integral_M_sub_sq_le_Dpi (Q.cand hξ hξm') Θπ.cand)
  have hDc0 : 0 ≤ Dc := nonneg_of_mul_nonneg_left (hD0.trans hD) hτ
  have hD' : (Q.cand hξ hξm').Dpi Θπ.cand ≤ Dc := hD.trans (mul_le_of_le_one_right hDc0 t1)
  obtain ⟨nX, nYZ⟩ := Q.integral_node_le hξ hξm' Θπ.cand
  have hX : ∀ j, ∫ ω, ‖Q.Γ.X j ω‖ ^ 2 ∂P ≤ B := fun j => (nX j).trans (by linarith)
  have hY : ∀ i : Fin N, ∫ ω, ‖Q.y i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P ≤ B :=
    fun i => (nYZ i).1.trans (by linarith)
  have hfT := Q.integral_fTerm_le hξ hξm' Θπ.cand h0 t1
  have hK0 : 0 ≤ K₀ := (sq_nonneg _).trans h0.terminal
  have hFle : ∀ j, ∫ ω, ‖Q.Γ.fTerm j ω‖ ^ 2 ∂P ≤ F := fun j => by
    have h1 : 2 * K₀ + 48 * L ^ 2 * ((Q.cand hξ hξm').Dpi Θπ.cand + (zeroCand _ n m).Dpi Θπ.cand)
        ≤ F := by rw [hF]; gcongr
    have h2 := (integral_nonneg fun _ => sq_nonneg _).trans (hfT j).2
    exact (hfT j).2.trans ((mul_le_of_le_one_left (nonneg_of_mul_nonneg_right h2 hτ) t1).trans h1)
  have hv0 := Q.norm_vt_zero_le hξ hξm' (pow_le_one₀ hτ.le t1) hX hY (fun j => (hfT j).1) hFle
    h0.terminal
  have ho : ∀ i : Fin N, ‖(nodeCoeffs C T N i).b 0 0 0‖ ^ 2 + ‖(nodeCoeffs C T N i).s 0 0 0‖ ^ 2
      + ‖(nodeCoeffs C T N i).f 0 0 0‖ ^ 2 ≤ K₀ := fun i => by
    refine le_trans (le_of_eq ?_) (h0.node i i.isLt)
    have e : ‖(nodeCoeffs C T N i).s 0 0 0‖ ^ 2 = ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2
        + ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [e, ← add_assoc]
    rfl
  have htel := Q.sum_integral_dM_sq_le hd hξ hξm' t1 hX hCg fun i =>
    hgrow _ _ _ _ _ _ (Q.step i) (ho i) (hv0 i)
  rw [← Q.sum_integral_M_sq hξ hξm'] at htel
  have hB1 : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans (hX 0)
  replace htel := htel.trans (mul_le_mul_of_nonneg_right
    (MollifiedChain.telConst_mono S G hCg hB1 hT.le hΛ) hτ.le)
  rw [← htc] at htel
  have hM := (HVecCand.sum_integral_M_sub_sq_le_Dpi (Q.cand hξ hξm') Θπ.cand).trans hD
  have hlast : ∀ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P
      ≤ 2 * ∫ ω, ((Q.cand hξ hξm').M c (Fin.last N) ω - (Θπ.bwd c).M (Fin.last N) ω) ^ 2 ∂P
        + 2 * ∫ ω, (Q.cand hξ hξm').M c (Fin.last N) ω ^ 2 ∂P := fun c => by
    have m1 : MemLp (fun ω => (Q.cand hξ hξm').M c (Fin.last N) ω) 2 P :=
      (Q.cand hξ hξm').memLp_M c (Fin.last N)
    have m2 : MemLp (fun ω => (Θπ.bwd c).M (Fin.last N) ω) 2 P := (Θπ.bwd c).memLp_M (Fin.last N)
    have h := integral_norm_sq_le_two_mul m2 m1
    simp only [Real.norm_eq_abs, sq_abs, zero_sub, even_two.neg_pow] at h
    refine h.trans (le_of_eq ?_)
    simp only [sub_sq_comm]
  refine (Finset.sum_le_sum fun c _ => hlast c).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have a1 := mul_le_mul_of_nonneg_right (le_abs_self Dc) hτ.le
  have a2 := mul_le_mul_of_nonneg_right (le_abs_self tc) hτ.le
  change ∑ c, ∫ ω, ((Q.cand hξ hξm').M c (Fin.last N) ω
    - (Θπ.bwd c).M (Fin.last N) ω) ^ 2 ∂P ≤ _ at hM
  linarith

end APosteriori.OneStep
