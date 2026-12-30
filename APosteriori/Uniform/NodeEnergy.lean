/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.FiniteActivityRate
import APosteriori.Uniform.MartingaleEnergy

/-!
# The energies of the scheme with constants depending on the data only

The energies `max_i E‖(Z_i^π, U_i^π)‖²` of the exact discrete solutions, and at finite activity the
energy of the orthogonal martingale, are bounded with constants depending on the dimensions, the
horizon, the structural constants, a bound `K₀` of the squared origin values of the coefficients, a
bound `Kξ` of the second moment of the initial value and, for the martingale, a bound `Λ` of the
mass of the mark measure.

## Main definitions

* `OriginLE` — the bound of the squared origin values on the horizon.

## Main statements

* `OneStep.exists_node_energy_le_uniform` — the node energies.
* `OneStep.exists_martingale_energy_le_of_assumptions_uniform` — `E|M^π_N|² = O(τ)`.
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

/-- **The squared origin values are at most `K₀`**: `∑_ψ |ψ(t, 0, δ₀)|² ≤ K₀` for `t ∈ [0, T]` and
`|g(0, δ₀)|² ≤ K₀`. -/
structure OriginLE {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ} (T : ℝ)
    (C : Coeffs ν n m d) (K₀ : ℝ) : Prop where
  /-- The bound of the interior coefficients. -/
  interior : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖C.b t 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ t 0 (P2.dirac 0)‖ ^ 2
    + ‖C.h t 0 (P2.dirac 0)‖ ^ 2 + ‖C.f t 0 (P2.dirac 0)‖ ^ 2 ≤ K₀
  /-- The bound of the terminal function. -/
  terminal : ‖C.g 0 (P2.dirac 0)‖ ^ 2 ≤ K₀

section Origin

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ} {T K₀ : ℝ} {C : Coeffs ν n m d}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The origin values at the nodes of every uniform grid are bounded. -/
theorem OriginLE.originBound (h : OriginLE T C K₀) {N : ℕ} (hT : 0 < T) :
    OneStep.OriginBound C T N K₀ :=
  ⟨fun _ hi => h.interior _ (Set.Ico_subset_Icc_self (gridPt_mem_Ico hT hi)), h.terminal⟩

/-- The origin values in `[0, ∞]`. -/
theorem OriginLE.originSq_le (h : OriginLE T C K₀) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    originSq C t ≤ ENNReal.ofReal K₀ := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (h.interior t ht))
  unfold originSq
  simp only [← ofReal_norm]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _)]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The origin value of the terminal function in `[0, ∞]`. -/
theorem OriginLE.enorm_terminal_sq_le (h : OriginLE T C K₀) :
    ‖C.g 0 (P2.dirac 0)‖ₑ ^ 2 ≤ ENNReal.ofReal K₀ := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h.terminal

end Origin

namespace OneStep

variable {d n m : ℕ} {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}

/-- **The node energies of the exact discrete solutions are bounded uniformly in the grid and the
coefficients**: there are `B, K` and `τ₂ > 0`, depending on the structural constants and the bounds
`K₀`, `Kξ` alone, such that for `T / N ≤ τ₂` every exact solution of the scheme with initial value
of second moment at most `Kξ` has `E|X_k|² ≤ B`, `E|Y_k|² ≤ B` and `E‖(Z_i, U_i)‖² ≤ K` at every
node, for every driver and all coefficients under the assumptions. -/
theorem exists_node_energy_le_uniform (hd : 0 < d) (hG : G.rank = min m n) (hm : m ≠ 0)
    (hn : n ≠ 0) (hc : Constants n m α β₁ β₂) (hL : 0 ≤ L) (hT : 0 < T) {K₀ : ℝ} (hK₀0 : 0 ≤ K₀)
    (Kξ : ℝ) :
    ∃ B K τ₂ : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 0 < τ₂ ∧
      ∀ {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
      {E : Type v} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
      [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
      (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      {C : Coeffs ν n m d}, JointBorel T C →
      Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
      OriginLE T C K₀ →
      ∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₂ →
      ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin n), MemLp ξ₀ 2 P →
        StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        (∀ k, ∑ a, ∫ ω, (Θπ.fwd a).X k ω ^ 2 ∂P ≤ B)
          ∧ (∀ k, ∑ c, ∫ ω, (Θπ.bwd c).Y k ω ^ 2 ∂P ≤ B)
          ∧ ∀ i, ∑ c, ∫ ω, ‖(Θπ.bwd c).Z i ω‖ ^ 2 ∂P ≤ K := by
  set Ko := 10 * K₀ + 2 * L ^ 2 with hKodef
  have hKo : 0 ≤ Ko := by positivity
  obtain ⟨β, γ, a, hR', S, hcase⟩ := exists_levy_constants_uniform.{v} (L := L) hc hG hT.le
  set R := constRelOfRank G (10 * L ^ 2) T α β₁ β₂ with hRdef
  have hrel : 0 < R := constRelOfRank_pos (β₁ := β₁) hG hm hn (by positivity : 0 ≤ 10 * L ^ 2) hT.le
    hc.α_nonneg hc.β₂_nonneg
  set B := |solBound G L T α β₁ β₂ K₀ Kξ| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  set K₁ := Ko * (1 + 3 * B) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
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
  clear_value Ko
  intro Ω 𝒢₀ mΩ E mE P _ ν _ _ D h𝒢₀ hind₀ C hJ h23 h25 hreg h0 N hτ hτs ξ₀ hξ hξm hKξ Θπ hπs hπ hπ0
  have hR := hR' ν d
  have hU := supportsUniform_enlJoint (P := P) D h𝒢₀ hd
  have hLH := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  have hLT := lipTerminal_iff_terminalLipschitz.mp h23.terminal
  have hK₀ := fun N => h0.originBound (N := N) hT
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
    have h1 := (HVecTuple.origin_frozenCoeffs_sq_le hT hJ hreg hK₀0 h0.interior h0.terminal hU h23
      Θπ).1 ⟨j, hj⟩ (P2.dirac 0)
    rw [← hKodef] at h1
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

/-- **The orthogonal martingale of the discrete scheme is of first order at finite activity,
uniformly in the coefficients and the driver**: `C₁` and `τ₁ > 0` depend on the structural constants
and the bounds `Λ` of the mass of the mark measure, `K₀` of the squared origin values and `Kξ` of
the second moment of the initial value alone. -/
theorem exists_martingale_energy_le_of_assumptions_uniform (hd : 0 < d) (hG : G.rank = min m n)
    (hm : m ≠ 0) (hn : n ≠ 0) (hc : Constants n m α β₁ β₂) (hL : 0 ≤ L) (hT : 0 < T) (Λ : ℝ)
    {K₀ : ℝ} (hK₀0 : 0 ≤ K₀) (Kξ : ℝ) :
    ∃ C₁ τ₁ : ℝ, 0 < τ₁ ∧ ∀ {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
      {E : Type v} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
      [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
      (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
      (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
      {C : Coeffs ν n m d}, ν.real Set.univ ≤ Λ → JointBorel T C →
      Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C → CoeffTimeRegular T C →
      OriginLE T C K₀ →
      ∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₁ →
      ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin n), MemLp ξ₀ 2 P →
        StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] ξ₀ → ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P ≤ Kξ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P ≤ C₁ * (T / N) := by
  set Ko := 10 * K₀ + 2 * L ^ 2 with hKodef
  have hKo : 0 ≤ Ko := by positivity
  obtain ⟨B, K, τ₂, hB, hK, hτ₂, hE⟩ := exists_node_energy_le_uniform.{u, v, w} hd hG hm hn hc hL hT
    hK₀0 Kξ
  obtain ⟨C₁, τ₁, -, hτ₁, hM⟩ := exists_martingale_energy_le_uniform.{u, v, w} hd hG hm hn hc hL hT
    Λ (Ko * (1 + (2 * B + K))) Kξ
  refine ⟨C₁, min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro Ω 𝒢₀ mΩ E mE P _ ν _ _ D h𝒢₀ hind₀ C hΛ hJ h23 h25 hreg h0 N hτ hN ξ₀ hξ hξm hKξ Θπ hπs hπ
    hπ0
  have hU := supportsUniform_enlJoint (P := P) D h𝒢₀ hd
  have horig := HVecTuple.origin_frozenCoeffs_sq_le hT hJ hreg hK₀0 h0.interior h0.terminal hU
    h23 Θπ
  rw [← hKodef] at horig
  have hNz : NeZero N := ⟨fun h => by simp [h] at hτ⟩
  obtain ⟨eX, eY, eZ⟩ := hE D h𝒢₀ hind₀ hJ h23 h25 hreg h0 N hτ (hN.trans (min_le_right _ _)) ξ₀
    hξ hξm hKξ Θπ hπs hπ hπ0
  obtain ⟨Θ', hs', hf', hX', -, -, hM'⟩ := HVecTuple.exists_isScheme_follows_frozenCoeffs
    hT hJ hreg hU h23 hNz.pos h25 (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hπs hπ
  have h1 := hM D h𝒢₀ hind₀ hΛ N hτ (hN.trans (min_le_left _ _)) (Θπ.frozenCoeffs C T)
    (HVecTuple.pointwiseHyps_frozenCoeffs hT hJ hreg hU h23 hNz.pos h25)
    (HVecTuple.jointBorel_frozenCoeffs hT hJ hreg hU h23 hNz.pos) ⟨fun i hi => ?_, ?_⟩ ξ₀ hξ hξm
    hKξ Θ' hs' hf' fun a => by rw [hX']; exact hπ0 a
  · simpa only [hM'] using h1
  · have h2 := horig.1 ⟨i, hi⟩ (P2.dirac 0)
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
  · refine (horig.2 (P2.dirac 0)).trans (mul_le_mul_of_nonneg_left ?_ hKo)
    have h3 : ∫ ω, ‖Θπ.xAt (Fin.last N) ω‖ ^ 2 ∂P ≤ B := by
      rw [← sum_integral_sq_apply (Θπ.memLp_xAt _)]
      exact eX (Fin.last N)
    linarith

end OneStep

end APosteriori
