/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.NodeIntegrand
import APosteriori.Chain.RegRate
import APosteriori.Chain.WeakOrigin

/-!
# First-order path regularity at finite activity

For law-dependent coefficients satisfying Assumptions 2.2–2.5 and the time regularity, the
integrands of the exact discrete solutions have energies `max_i E‖(Z_i^π, U_i^π)‖²` bounded
uniformly in the grid. The coefficients frozen along a discrete solution then have origin values
bounded uniformly in the grid, and for a finite mark measure the orthogonal martingale of the
scheme and the path-regularity modulus are of first order: `Reg(τ) ≤ K (τ + ω(τ)²)`.

## Main statements

* `OneStep.exists_node_energy_le` — the uniform bound of the node energies.
* `OneStep.exists_martingale_energy_le_of_assumptions` — `E|M^π_N|² = O(τ)`.
* `SolutionSEnl.exists_reg_le_of_isFiniteMeasure` — `Reg(τ) ≤ K (τ + ω(τ)²)`.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped ENNReal

namespace APosteriori

open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.Law APosteriori.FrozenLaw

namespace OneStep

section Node

open APosteriori.CoupledFBSDEJ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} {N d n m : ℕ}
  {𝒟 : HGridDrivers P N (LevyL2Integrand d ν)}

omit [IsProbabilityMeasure P] in
/-- `E‖Θ_j‖² = E|X_j|² + E|Y_j|² + E‖(Z_j, U_j)‖²`. -/
theorem _root_.APosteriori.CoupledFBSDEJ.HVecTuple.integral_channelSq_nodeState
    (Θ : HVecTuple 𝒟 n m) (j : Fin N) :
    ∫ ω, channelSq (Θ.nodeState j ω) ∂P
      = ∑ a, ∫ ω, (Θ.fwd a).X j.castSucc ω ^ 2 ∂P + ∑ c, ∫ ω, (Θ.bwd c).Y j.castSucc ω ^ 2 ∂P
        + ∑ c, ∫ ω, ‖(Θ.bwd c).Z j ω‖ ^ 2 ∂P := by
  have i1 := integrable_finsetSum Finset.univ fun a _ =>
    ((Θ.fwd a).memLp_X j.castSucc).integrable_sq
  have i2 := integrable_finsetSum Finset.univ fun c _ =>
    ((Θ.bwd c).memLp_Y j.castSucc).integrable_sq
  have i3 := integrable_finsetSum Finset.univ fun c _ =>
    integrable_norm_sq_of_memLp ((Θ.bwd c).memLp_Z j)
  have e : ∀ ω, channelSq (Θ.nodeState j ω) = ∑ a, (Θ.fwd a).X j.castSucc ω ^ 2
      + ∑ c, (Θ.bwd c).Y j.castSucc ω ^ 2 + ∑ c, ‖(Θ.bwd c).Z j ω‖ ^ 2 := fun ω => by
    have h1 := Θ.channelSq_nodeState_sub (zeroCand 𝒟 n m).toTuple j ω
    rw [nodeState_zeroCand, sub_zero] at h1
    rw [h1]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (sub_zero _)
    · exact Finset.sum_congr rfl fun a _ => congrArg (‖·‖ ^ 2) (sub_zero _)
  simp only [e]
  rw [← integral_finsetSum _ fun a _ => ((Θ.fwd a).memLp_X j.castSucc).integrable_sq,
    ← integral_finsetSum _ fun a _ => ((Θ.bwd a).memLp_Y j.castSucc).integrable_sq,
    ← integral_finsetSum _ fun a _ => integrable_norm_sq_of_memLp ((Θ.bwd a).memLp_Z j),
    ← integral_add i1 i2]
  exact integral_add (i1.add i2) i3

end Node

section Energies

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν)
  (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {n m : ℕ} {T L α β₁ β₂ : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-- **The node energies of the exact discrete solutions are bounded uniformly in the grid**: there
are `B, K` and `τ₂ > 0` such that for `T / N ≤ τ₂` every exact solution of the scheme with initial
value of second moment at most `Kξ` is at distance at most `B` of the zero candidate and has
`E‖(Z_i, U_i)‖² ≤ K` at every node. -/
theorem exists_node_energy_le (hd : 0 < d) (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hT : 0 < T) (hJ : JointBorel T C) (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C)
    (Kξ : ℝ) :
    ∃ B K τ₂ : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 0 < τ₂ ∧ ∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₂ →
      ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin n), MemLp ξ₀ 2 P →
        StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        (∀ k, ∑ a, ∫ ω, (Θπ.fwd a).X k ω ^ 2 ∂P ≤ B)
          ∧ (∀ k, ∑ c, ∫ ω, (Θπ.bwd c).Y k ω ^ 2 ∂P ≤ B)
          ∧ ∀ i, ∑ c, ∫ ω, ‖(Θπ.bwd c).Z i ω‖ ^ 2 ∂P ≤ K := by
  have hc := h25.constants
  have hL := h23.nonneg
  have hU := supportsUniform_enlJoint (P := P) D h𝒢₀ hd
  have hLH := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  have hLT := lipTerminal_iff_terminalLipschitz.mp h23.terminal
  obtain ⟨K₀, hK₀⟩ := exists_originBound hT hreg
  obtain ⟨Ko, hKo, horig⟩ := HVecTuple.exists_origin_frozenCoeffs_sq_le hT hJ hreg L
  obtain ⟨β, γ, a, hR, S, hcase⟩ := exists_levy_constants_coercive (L := L) ν d hc hG hT.le
  set R := constRelOfRank G (10 * L ^ 2) T α β₁ β₂ with hRdef
  have hrel : 0 < R := constRelOfRank_pos (β₁ := β₁) hG hm hn (by positivity : 0 ≤ 10 * L ^ 2) hT.le
    hc.α_nonneg hc.β₂_nonneg
  set B := |solBound G L T α β₁ β₂ K₀ Kξ| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  set K₁ := Ko * (1 + 3 * B) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₀0 : 0 ≤ K₀ := (sq_nonneg _).trans (hK₀ 0).terminal
  set Cv := S.Cv (GX G) with hCv
  have hCv0 : 0 ≤ Cv := S.Cv_nonneg _
  set Dc := 2 * (R * (1 + T ^ 2 + 12 * Cv ^ 2 * T ^ 2 + 12 * K₁ + 288 * L ^ 2 * B)) with hDc
  have hDc0 : 0 ≤ Dc := by positivity
  set F := 2 * K₁ + 48 * L ^ 2 * (Dc + B) with hF
  have hF0 : 0 ≤ F := by positivity
  set lam₁ := if m ≤ n then β₁ * sMin G ^ 2 else 0 with hlam₁
  have hlam : lam₁ = 0 ∨ m ≤ n ∧ lam₁ = β₁ * sMin G ^ 2 := by
    by_cases h : m ≤ n
    · exact Or.inr ⟨h, if_pos h⟩
    · exact Or.inl (if_neg h)
  have hs0 : 0 < sMin G ^ 2 := pow_pos (sMin_pos G hG hn hm) 2
  have hlam0 : 0 ≤ lam₁ := by
    rcases hlam with h | ⟨-, h⟩
    · exact h.ge
    · rw [h]; exact mul_nonneg hc.β₁_nonneg hs0.le
  obtain ⟨t₀, K, ht₀, hK, hclose⟩ := node_integrand_close (g := ‖GX G‖)
    (c := 20 * L ^ 2 * (2 * B + 1) + 2 * K₀) (R := 3 * (1 + Cv ^ 2) * Dc + 3 * F) (Cv := Cv)
    (κ := S.κ) (lam₁ := lam₁) (norm_nonneg _) (by positivity) (by positivity) S.κ_nonneg hlam0
    (hcase.imp (fun h => by rw [hlam₁, if_pos h.1]; exact mul_pos h.2 hs0) id)
  refine ⟨B, K, min t₀ (min (min 1 S.τ₀) (min (meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    (1 / (2 * (288 * L ^ 2 * R + 1))))), hB0, hK,
    lt_min ht₀ (lt_min (lt_min one_pos S.τ₀_pos) (lt_min (meshOfRank_pos hG hm hn (by positivity)
      hT.le hc.α_nonneg hc.β₂_nonneg) (by positivity))), ?_⟩
  intro N hτ hτs ξ₀ hξ hξm hKξ Θπ hπs hπ hπ0
  have hNz : NeZero N := ⟨fun h => by simp [h] at hτ⟩
  have t0 : T / N ≤ t₀ := hτs.trans (min_le_left _ _)
  replace hτs := hτs.trans (min_le_right _ _)
  have t1 : T / N ≤ 1 := hτs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : T / N ≤ S.τ₀ := hτs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 := hτs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : 288 * L ^ 2 * R * (T / N) ≤ 1 / 2 := by
    have h := hτs.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [hτ.le]
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ (N := N)
  have hN := nodeHyps_of_coeffTimeRegular hT (jointBorel_iff.mp hJ).1 hreg hLH hLT
    h25.diagonalMonotone h25.terminalMonotone N
  have hz : (zeroCand _ n m).Dpi Θπ.cand ≤ B :=
    (dpi_zeroCand_le' hG hm hn hc hN hJ (hK₀ N) t3 hKξ hξ hπs hπ hπ0).trans (le_abs_self _)
  have eX : ∀ k, ∑ a, ∫ ω, (Θπ.fwd a).X k ω ^ 2 ∂P ≤ B := fun k => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => integral_congr_ae
      (ae_of_all _ fun ω => ?_))) ((HVecCand.sum_integral_X_sub_sq_le_Dpi _ Θπ.cand k).trans hz)
    change _ = (0 - (Θπ.fwd a).X k ω) ^ 2
    ring
  have eY : ∀ k, ∑ c, ∫ ω, (Θπ.bwd c).Y k ω ^ 2 ∂P ≤ B := fun k => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => integral_congr_ae
      (ae_of_all _ fun ω => ?_))) ((HVecCand.sum_integral_Y_sub_sq_le_Dpi _ Θπ.cand k).trans hz)
    change _ = (0 - (Θπ.bwd a).Y k ω) ^ 2
    ring
  have eZ : ∀ i, T / N * ∑ c, ∫ ω, ‖(Θπ.bwd c).Z i ω‖ ^ 2 ∂P ≤ B := fun i => by
    refine le_trans (le_of_eq (congrArg (T / N * ·) (Finset.sum_congr rfl fun a _ =>
      integral_congr_ae (ae_of_all _ fun ω => ?_))))
      ((HVecCand.mul_sum_integral_Z_sub_sq_le_Dpi _ Θπ.cand i).trans hz)
    change _ = ‖0 - (Θπ.bwd a).Z i ω‖ ^ 2
    rw [zero_sub, norm_neg]
  refine ⟨eX, eY, fun i => ?_⟩
  -- the coefficients frozen along the solution
  set Cf := Θπ.frozenCoeffs C T with hCf
  have hJ' : JointBorel T Cf := HVecTuple.jointBorel_frozenCoeffs hT hJ hreg hU h23 hNz.pos
  have hC' : PointwiseHyps G L α β₁ β₂ Cf :=
    HVecTuple.pointwiseHyps_frozenCoeffs hT hJ hreg hU h23 hNz.pos h25
  obtain ⟨Θ', hs', hf', hX', hY', hZ', hM'⟩ := HVecTuple.exists_isScheme_follows_frozenCoeffs
    hT hJ hreg hU h23 hNz.pos h25 hD hπs hπ
  have hdpi : ∀ A : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      A.Dpi Θ'.cand = A.Dpi Θπ.cand := fun A => by
    unfold HVecCand.Dpi HVecTuple.cand
    simp only [hX', hY', hZ', hM']
  have hf0 : ∀ j < N, T / N * ‖Cf.f (gridPt T N j) 0 (P2.dirac 0)‖ ^ 2 ≤ K₁ := fun j hj => by
    have h1 := (horig hU h23 Θπ).1 ⟨j, hj⟩ (P2.dirac 0)
    have h2 : ‖Cf.f (gridPt T N j) 0 (P2.dirac 0)‖ ^ 2
        ≤ Ko * (1 + ∫ ω, channelSq (Θπ.nodeState ⟨j, hj⟩ ω) ∂P) := by
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h1
      linarith [norm_nonneg (Cf.b (gridPt T N j) 0 (P2.dirac 0)),
        norm_nonneg (Cf.σ (gridPt T N j) 0 (P2.dirac 0)),
        norm_nonneg (Cf.h (gridPt T N j) 0 (P2.dirac 0))]
    rw [HVecTuple.integral_channelSq_nodeState] at h2
    have h3 := eZ ⟨j, hj⟩
    have h4 := mul_le_mul_of_nonneg_left h2 hτ.le
    refine h4.trans ?_
    rw [hK₁, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hKo
    have h5 := (mul_le_mul_of_nonneg_left (add_le_add (eX (Fin.castSucc ⟨j, hj⟩))
      (eY (Fin.castSucc ⟨j, hj⟩))) hτ.le).trans
      (mul_le_of_le_one_left (by linarith : 0 ≤ B + B) t1)
    linarith
  have hξm' : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀ := by
    rw [levyL2GridDriversEnl_ℱ_zero]
    exact hξm
  have h0' : ∀ a, (Θ'.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a := fun a => by rw [hX']; exact hπ0 a
  obtain ⟨Q⟩ := nonempty_mollifiedChain 𝒢₀ D h𝒢₀ hind₀ hτ S hR hNz.pos t2 hC'
    (by positivity : 0 < (T / N) ^ 2) hξ hξm
  have hz' : (zeroCand _ n m).Dpi Θ'.cand ≤ B := by rw [hdpi]; exact hz
  have hDD := MollifiedChain.dpi_cand_le' hG hm hn hc hL hC' hJ' t3 hξ hs' hf' h0' Q hξm' hK₁0 hf0
    hz' t1 t4
  rw [← hRdef, ← hCv, ← hDc] at hDD
  have hDD1 : (Q.cand hξ hξm').Dpi Θ'.cand ≤ Dc := hDD.trans (mul_le_of_le_one_right hDc0 t1)
  have hfT := Q.integral_fTerm_le' hξ hξm' Θ'.cand hK₁0 hf0 t1
  have hfF : ∀ j, ∫ ω, ‖Q.Γ.fTerm j ω‖ ^ 2 ∂P ≤ T / N * F := fun j => by
    refine (hfT j).2.trans (mul_le_mul_of_nonneg_left ?_ hτ.le)
    rw [hF]
    gcongr
  have hres := Q.integral_field_residual_le hξ hξm' Θ'.cand (fun j => (hfT j).1) hfF i.succ
  have hres' : ∫ ω, ‖Θπ.yAt i.succ ω - Q.v (i.succ : Fin (N + 1)) (Θπ.xAt i.succ ω)‖ ^ 2 ∂P
      ≤ (3 * (1 + Cv ^ 2) * Dc + 3 * F) * (T / N) := by
    have e1 : ∀ ω, Θ'.cand.toTuple.yAt i.succ ω = Θπ.yAt i.succ ω := fun ω => by
      change toLp 2 (fun c => (Θ'.bwd c).Y i.succ ω) = toLp 2 fun c => (Θπ.bwd c).Y i.succ ω
      simp only [hY']
    have e2 : ∀ ω, Θ'.cand.toTuple.xAt i.succ ω = Θπ.xAt i.succ ω := fun ω => by
      change toLp 2 (fun c => (Θ'.fwd c).X i.succ ω) = toLp 2 fun c => (Θπ.fwd c).X i.succ ω
      simp only [hX']
    simp only [e1, e2] at hres
    refine hres.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hDD (by positivity : 0 ≤ 3 * (1 + Cv ^ 2))
    linarith
  have hgood := Q.good (i.succ : Fin (N + 1)) (Nat.le_of_lt_succ i.succ.isLt)
  obtain ⟨b₂, s₂, s₀, Bm, eΔ, w, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ :=
    HVecTuple.node_quantities hT hJ hD hN hG hm hn hc.β₁_nonneg hc.β₂_nonneg hπs hπ i
      ((hK₀ N).node i i.isLt) (eX _) (eY _) hCv0 hgood.2 hgood.norm_sub_le hlam
  exact hclose (T / N) _ b₂ s₂ s₀ _ Bm eΔ w hτ t0 t1
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) q1 q2 q3 q4 hres' q5 q6 q7
    q8 q9 q10 q11

end Energies

section Martingale

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] {d : ℕ}
  (D : LevyDriver.{u, v, w} P d ν)
  (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {n m : ℕ} {T L α β₁ β₂ : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

/-- **The orthogonal martingale of the discrete scheme is of first order at finite activity**, for
law-dependent coefficients. -/
theorem exists_martingale_energy_le_of_assumptions (hd : 0 < d) (hG : G.rank = min m n)
    (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 < T) (hJ : JointBorel T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C)
    (Kξ : ℝ) :
    ∃ C₁ τ₁ : ℝ, 0 < τ₁ ∧ ∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₁ →
      ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin n), MemLp ξ₀ 2 P →
        StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P ≤ C₁ * (T / N) := by
  have hU := supportsUniform_enlJoint (P := P) D h𝒢₀ hd
  obtain ⟨B, K, τ₂, hB, hK, hτ₂, hE⟩ := exists_node_energy_le 𝒢₀ D h𝒢₀ hind₀ hd hG hm hn hT hJ
    h23 h25 hreg Kξ
  obtain ⟨Ko, hKo, horig⟩ := HVecTuple.exists_origin_frozenCoeffs_sq_le hT hJ hreg L
  obtain ⟨C₁, τ₁, -, hτ₁, hM⟩ := exists_martingale_energy_le (L := L) 𝒢₀ D h𝒢₀ hind₀ hd hG hm hn
    h25.constants h23.nonneg hT (Ko * (1 + (2 * B + K))) Kξ
  refine ⟨C₁, min τ₁ τ₂, lt_min hτ₁ hτ₂, fun N hτ hN ξ₀ hξ hξm hKξ Θπ hπs hπ hπ0 => ?_⟩
  have hNz : NeZero N := ⟨fun h => by simp [h] at hτ⟩
  obtain ⟨eX, eY, eZ⟩ := hE N hτ (hN.trans (min_le_right _ _)) ξ₀ hξ hξm hKξ Θπ hπs hπ hπ0
  obtain ⟨Θ', hs', hf', hX', -, -, hM'⟩ := HVecTuple.exists_isScheme_follows_frozenCoeffs
    hT hJ hreg hU h23 hNz.pos h25 (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπs hπ
  have h1 := hM N hτ (hN.trans (min_le_left _ _)) (Θπ.frozenCoeffs C T)
    (HVecTuple.pointwiseHyps_frozenCoeffs hT hJ hreg hU h23 hNz.pos h25)
    (HVecTuple.jointBorel_frozenCoeffs hT hJ hreg hU h23 hNz.pos) ⟨fun i hi => ?_, ?_⟩ ξ₀ hξ hξm
    hKξ Θ' hs' hf' fun a => by rw [hX']; exact hπ0 a
  · simpa only [hM'] using h1
  · have h2 := (horig hU h23 Θπ).1 ⟨i, hi⟩ (P2.dirac 0)
    have h3 : ∫ ω, channelSq (Θπ.nodeState ⟨i, hi⟩ ω) ∂P ≤ 2 * B + K := by
      rw [HVecTuple.integral_channelSq_nodeState]
      linarith [eX (Fin.castSucc ⟨i, hi⟩), eY (Fin.castSucc ⟨i, hi⟩), eZ ⟨i, hi⟩]
    refine le_trans ?_ (h2.trans (mul_le_mul_of_nonneg_left (add_le_add_right h3 1) hKo))
    have p1 := norm_nonneg ((Θπ.frozenCoeffs C T).b (gridPt T N i) 0 (P2.dirac 0))
    have p2 := norm_nonneg ((Θπ.frozenCoeffs C T).σ (gridPt T N i) 0 (P2.dirac 0))
    have p3 := norm_nonneg ((Θπ.frozenCoeffs C T).h (gridPt T N i) 0 (P2.dirac 0))
    have p4 := norm_nonneg ((Θπ.frozenCoeffs C T).f (gridPt T N i) 0 (P2.dirac 0))
    nlinarith [mul_nonneg p1 p2, mul_nonneg p1 p3, mul_nonneg p1 p4, mul_nonneg p2 p3,
      mul_nonneg p2 p4, mul_nonneg p3 p4]
  · refine ((horig hU h23 Θπ).2 (P2.dirac 0)).trans (mul_le_mul_of_nonneg_left ?_ hKo)
    have h3 : ∫ ω, ‖Θπ.xAt (Fin.last N) ω‖ ^ 2 ∂P ≤ B := by
      rw [← sum_integral_sq_apply (Θπ.memLp_xAt _)]
      exact eX (Fin.last N)
    linarith

end Martingale

end OneStep

section General

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {n m : ℕ} {T L α β₁ β₂ : ℝ}
  {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **First-order path regularity at finite activity**: for a finite mark measure and coefficients
satisfying Assumptions 2.2–2.5 and the time regularity, each solution in the class `𝒮` has a
constant `K < ∞` with `Reg(τ) ≤ K (τ + ω(τ)²)` on every uniform grid. -/
theorem SolutionSEnl.exists_reg_le_of_isFiniteMeasure
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ N : ℕ, 0 < N → reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
      ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2) := by
  obtain ⟨X₁, Y₁, -, -, hs₁⟩ := h.toPaperWeakSolution.exists_solves hT
  have hX₁ : ∀ a, X₁ a 0 =ᵐ[P] ξ₀ a := fun a => (hs₁.linearFSDEJ a).initial_ae_eq hT.le
  set ξ : Ω → EuclideanSpace ℝ (Fin n) := fun ω => toLp 2 fun a => X₁ a 0 ω with hξdef
  have hξ : MemLp ξ 2 P := memLp_piLp_iff.2 fun a =>
    (hs₁.linearFSDEJ a).memLp ⟨le_rfl, hT.le⟩
  have hξm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ :=
    (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      ((@measurable_pi_iff _ _ _ (enlJoint 𝒢₀ D h𝒢₀ 0) _ _).2 fun a =>
        (hs₁.linearFSDEJ a).X_adapted 0).stronglyMeasurable
  obtain ⟨C₁, τ₁, hτ₁, hM⟩ := OneStep.exists_martingale_energy_le_of_assumptions 𝒢₀ D h𝒢₀ hind₀
    hd hG hm.ne' hn.ne' hT hJ h23 h25 hreg (∫ ω, ‖ξ ω‖ ^ 2 ∂P)
  exact h.exists_reg_le_of_martingale_energy_le hn hm hd hT hJ horig h23 hG h25 hreg hτ₁
    fun N hτ hN Θπ hs hf h0 =>
      hM N hτ hN ξ hξ hξm le_rfl Θπ hs hf fun a => (h0 a).trans (hX₁ a).symm

end General

end APosteriori
