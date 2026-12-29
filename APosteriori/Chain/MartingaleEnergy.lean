/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.Telescope

/-!
# The orthogonal martingale of the discrete scheme

For coefficients with the pointwise conditions, a finite mark measure and a grid with small mesh,
the orthogonal martingale of the exact solution of the discrete scheme satisfies

`E|M^π_N|² ≤ C T / N`.

The constant depends on the coefficients through `L`, the monotonicity constants and the values at
the origin alone; the coefficients may therefore vary with the grid.

## Main statements

* `exists_martingale_energy_le` — the bound above.
-/

open MeasureTheory ProbabilityTheory Filter WithLp Module MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
open scoped ENNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged
  MVFBSDEJ.WellPosedness.System StepConst APosteriori.FrozenLaw

section Fields

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ} {hτ : 0 < T / N} {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {L β γ a r : ℝ}
  {S : StepConst (4 * L ^ 2) L T β γ a} {C : Coeffs ν n m d}
  {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-- **The mollified fields at the origin** are bounded by the node energies of the chain. -/
theorem MollifiedChain.norm_vt_zero_le (Q : MollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S G C r ξ₀)
    (hξ : MemLp ξ₀ 2 P)
    (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀) (hr : r ≤ 1)
    {B F K₀ : ℝ} (hX : ∀ j, ∫ ω, ‖Q.Γ.X j ω‖ ^ 2 ∂P ≤ B)
    (hY : ∀ i : Fin N, ∫ ω, ‖Q.y i (Q.Γ.X i.castSucc ω)‖ ^ 2 ∂P ≤ B)
    (hFm : ∀ j, MemLp (Q.Γ.fTerm j) 2 P) (hF : ∀ j, ∫ ω, ‖Q.Γ.fTerm j ω‖ ^ 2 ∂P ≤ F)
    (hg0 : ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀) (i : Fin N) :
    ‖Q.vt i 0‖ ≤ (1 + S.Cv (GX G)) * Real.sqrt (3 * B + 2 * F) + Real.sqrt K₀ + S.Cv (GX G) := by
  have hCv := S.Cv_nonneg (GX G)
  have h1 := (Q.good (i + 1) i.isLt).norm_mollify_sub_le Q.φ 0
  rw [Q.rOut_eq] at h1
  have h2 : S.Cv (GX G) * r ≤ S.Cv (GX G) := mul_le_of_le_one_right hCv hr
  have h3 : ‖Q.v (i + 1) 0‖ ≤ (1 + S.Cv (GX G)) * Real.sqrt (3 * B + 2 * F) + Real.sqrt K₀ := by
    have hs1 : 0 ≤ (1 + S.Cv (GX G)) * Real.sqrt (3 * B + 2 * F) := by positivity
    rcases (Nat.succ_le_of_lt i.isLt).eq_or_lt with h | h
    · have h4 : ‖Q.v (i + 1) 0‖ ≤ Real.sqrt K₀ := by
        have h5 : Q.v (i + 1) = fun x => C.g x (P2.dirac 0) := by
          rw [← Q.v_last]; exact congrArg Q.v h
        rw [h5]
        exact Real.le_sqrt_of_sq_le hg0
      linarith
    · set j : Fin N := ⟨i + 1, h⟩
      have hXm := Q.memLp_X hξ hξm j.castSucc
      obtain ⟨K, hK⟩ := Q.stepBound j
      have mY := memLp_comp_of_growth hK.cont_y hK.le_y hXm
      have e : ∀ ω, Q.v j (Q.Γ.X j.castSucc ω)
          = Q.y j (Q.Γ.X j.castSucc ω) + Q.Γ.fTerm j.castSucc ω := fun ω => by
        rw [Q.next j]
        simp [nextField, PtCoeffs.value, KickedChain.fTerm]
      have h4 : ∫ ω, ‖Q.v j (Q.Γ.X j.castSucc ω)‖ ^ 2 ∂P ≤ 2 * B + 2 * F := by
        have i1 := integrable_norm_sq_of_memLp mY
        have i2 := integrable_norm_sq_of_memLp (hFm j.castSucc)
        have h5 : ∫ ω, ‖Q.v j (Q.Γ.X j.castSucc ω)‖ ^ 2 ∂P
            ≤ ∫ ω, (2 * ‖Q.y j (Q.Γ.X j.castSucc ω)‖ ^ 2 + 2 * ‖Q.Γ.fTerm j.castSucc ω‖ ^ 2)
              ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
            ((i1.const_mul 2).add (i2.const_mul 2)) (ae_of_all _ fun ω => ?_)
          change ‖Q.v j (Q.Γ.X j.castSucc ω)‖ ^ 2 ≤ _
          rw [e ω]
          have h6 := pow_le_pow_left₀ (norm_nonneg _)
            (norm_add_le (Q.y j (Q.Γ.X j.castSucc ω)) (Q.Γ.fTerm j.castSucc ω)) 2
          change _ ≤ 2 * ‖Q.y j (Q.Γ.X j.castSucc ω)‖ ^ 2 + 2 * ‖Q.Γ.fTerm j.castSucc ω‖ ^ 2
          nlinarith [sq_nonneg (‖Q.y j (Q.Γ.X j.castSucc ω)‖ - ‖Q.Γ.fTerm j.castSucc ω‖)]
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
          integral_const_mul] at h5
        linarith [hY j, hF j.castSucc]
      have h7 := (Q.good j j.isLt.le).norm_zero_le hXm
        (B := 3 * B + 2 * F) (by linarith [hX j.castSucc])
      exact h7.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have h8 := norm_le_norm_add_norm_sub' (mollify Q.φ (Q.v (i + 1)) 0) (Q.v (i + 1) 0)
  change ‖mollify Q.φ (Q.v (i + 1)) 0‖ ≤ _
  linarith

end Fields

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {T : ℝ} {n m : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {L α β₁ β₂ : ℝ}

/-- **The orthogonal martingale of the discrete scheme is of first order**: for a finite mark
measure there are `C₁` and `τ₁ > 0` with `∑ E|M^π_N|² ≤ C₁ T / N` on every grid with `T / N ≤ τ₁`,
for all coefficients with the pointwise conditions whose values at the origin of the nodes are
bounded by `K₀` and all initial values with second moment at most `Kξ`. -/
theorem exists_martingale_energy_le (hd : 0 < d) (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hL : 0 ≤ L) (hT : 0 < T) (K₀ Kξ : ℝ) :
    ∃ C₁ τ₁ : ℝ, 0 ≤ C₁ ∧ 0 < τ₁ ∧ ∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₁ →
      ∀ C : Coeffs ν n m d, PointwiseHyps G L α β₁ β₂ C → JointBorel T C → OriginBound C T N K₀ →
      ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin n), MemLp ξ₀ 2 P →
        StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P ≤ C₁ * (T / N) := by
  obtain ⟨β, γ, a, hR, ⟨S⟩⟩ := exists_levy_constants (L := L) ν d hc hG hT.le
  have hrel := constRelOfRank_pos (β₁ := β₁) hG hm hn (by positivity : 0 ≤ 10 * L ^ 2) hT.le
    hc.α_nonneg hc.β₂_nonneg
  set R := constRelOfRank G (10 * L ^ 2) T α β₁ β₂ with hRdef
  set Dc := distConst G L T α β₁ β₂ K₀ Kξ (S.Cv (GX G)) with hDc
  set sb := solBound G L T α β₁ β₂ K₀ Kξ with hsb
  set B := 2 * Dc + 2 * sb with hB
  set F := 2 * K₀ + 48 * L ^ 2 * (Dc + sb) with hF
  obtain ⟨Cg, hCg, hgrow⟩ := S.exists_growth (P := P)
    (A := WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    (B := WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν))
    (by positivity) hR.β_nonneg (GX G)
    ((1 + S.Cv (GX G)) * Real.sqrt (3 * B + 2 * F) + Real.sqrt K₀ + S.Cv (GX G)) K₀
  set tc := MollifiedChain.telConst S G Cg (ν.real Set.univ) B with htc
  refine ⟨2 * |Dc| + 2 * |tc|, min (min 1 S.τ₀) (min (meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    (1 / (2 * (288 * L ^ 2 * R + 1)))), by positivity,
    lt_min (lt_min one_pos S.τ₀_pos) (lt_min (meshOfRank_pos hG hm hn (by positivity) hT.le
      hc.α_nonneg hc.β₂_nonneg) (by positivity)), ?_⟩
  intro N hτ hτs C hC hJ h0 ξ₀ hξ hξm hKξ Θπ hπs hπ hπ0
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
  rw [← htc, ← Q.sum_integral_M_sq hξ hξm'] at htel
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
