/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecPlugInBridge
import APosteriori.HVecEnlTheorems

/-!
# The population/plug-in bridge over the enlarged filtration

The stochastic basis is the usual augmentation `ℱ = enlJoint 𝒢₀ D h𝒢₀` of the filtration generated
by a Lévy driver `D = (W, N)` and an initial σ-algebra `𝒢₀` independent of the driver, and the
discrete drivers on `N` uniform steps are `levyL2GridDriversEnl` with step `τ = T / N`. For jointly
Borel coefficients `C` (§2.3) satisfying the interior bound of Assumption 2.3 at the nodes and the
terminal bound of Assumption 2.3 on `ℱ` with constant `L`, and Assumption C.1 with constant `L_μ`,
every bare candidate `Θ`, initial datum `ξ₀`, law flow `ϱ ⊂ P₂(H)` and terminal law `ρ ∈ P₂(ℝⁿ)`
satisfy (Proposition C.2)

`|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`,

`Eπ ≤ 2 Eπ^plug(ϱ) + (25/2) L_μ² (1 + T)² 𝒲(ϱ)²`,
`Eπ^plug(ϱ) ≤ 2 Eπ + (25/2) L_μ² (1 + T)² 𝒲(ϱ)²`.

With `K_μ = (5/2) L_μ (1 + T)`, `C_eff = effConst (10 L²) T` and
`C_rel = constRelOfRank G (10 L²) T α β₁ β₂`, Theorem 4.3 below `τ_stab` turns this into the
two-sided estimate through the plug-in estimator (Remark C.3): against an exact discrete solution
following `C` with initial value `ξ₀`,

`C_eff⁻¹ ((√Eπ^plug(ϱ) − K_μ 𝒲(ϱ))₊)² ≤ Dπ ≤ C_rel (√Eπ^plug(ϱ) + K_μ 𝒲(ϱ))²`.

The law flow `ϱ` is any deterministic flow of laws; for a flow estimated on an independent batch
the display holds for each value of the estimate.

## Main statements

* `HVecCand.plugIn_bridge_levyL2GridDriversEnl` — Proposition C.2.
* `HVecCand.two_sided_plugIn_levyL2GridDriversEnl` — the composed display of Remark C.3.
-/

universe u v w

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-- The reliability constant is nonnegative. -/
theorem constRelOfRank_nonneg {n m : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {L T α β₁ β₂ : ℝ}
    (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hL : 0 ≤ L) (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hβ₂ : 0 ≤ β₂) : 0 ≤ constRelOfRank G L T α β₁ β₂ := by
  have := constOfRank_nonneg (β₁ := β₁) hG hm hn hL hT hα hβ₂
  unfold constRelOfRank
  positivity

/-- The two-sided estimate through a quantity whose square root is within `κ` of `√E`: if
`c E ≤ D ≤ K E` with `c, K ≥ 0` and `|√E' − √E| ≤ κ`, then
`c ((√E' − κ)₊)² ≤ D ≤ K (√E' + κ)²`. -/
theorem two_sided_of_abs_sqrt_sub_le {c K Ev Ep Dv κ : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hEv : 0 ≤ Ev) (hlow : c * Ev ≤ Dv) (hup : Dv ≤ K * Ev)
    (h : |Real.sqrt Ep - Real.sqrt Ev| ≤ κ) :
    c * max (Real.sqrt Ep - κ) 0 ^ 2 ≤ Dv ∧ Dv ≤ K * (Real.sqrt Ep + κ) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp h
  have hsE : Real.sqrt Ev ^ 2 = Ev := Real.sq_sqrt hEv
  have hsE0 := Real.sqrt_nonneg Ev
  refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ hc) hlow,
    hup.trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  · rw [← hsE]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hsE0) 2
  · rw [← hsE]
    exact pow_le_pow_left₀ hsE0 (by linarith) 2

namespace HVecCand
open MVFBSDEJ APosteriori

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν)
  (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {T : ℝ} {N : ℕ} [NeZero N]
  (hτ : 0 < T / N) {n m : ℕ} {C : Coeffs ν n m d} {L Lμ : ℝ}

/-- **The population/plug-in bridge (Proposition C.2) over the enlarged filtration**: under the
interior bound of Assumption 2.3 at the nodes with constant `L`, the terminal bound of Assumption
2.3, the joint Borel measurability of §2.3 and Assumption C.1 with constant `L_μ`, for every bare
candidate `Θ`, every initial datum `ξ₀`, every law flow `ϱ ⊂ P₂(H)` and every terminal law
`ρ ∈ P₂(ℝⁿ)`, `|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`,
`Eπ ≤ 2 Eπ^plug(ϱ) + (25/2) L_μ² (1 + T)² 𝒲(ϱ)²` and
`Eπ^plug(ϱ) ≤ 2 Eπ + (25/2) L_μ² (1 + T)² 𝒲(ϱ)²`. -/
theorem plugIn_bridge_levyL2GridDriversEnl
    (hL : ∀ i < N, DiagonalLipschitzHAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt T N i) L C)
    (hLT : TerminalLipschitz (enlJoint 𝒢₀ D h𝒢₀) P T L C.g) (hJ : JointBorel T C)
    (hC : AssumptionC1 T Lμ C) (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (ξ₀ : Fin n → Ω → ℝ) (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    |Real.sqrt (Θ.EpiPlug C T ξ₀ ϱ ρ) - Real.sqrt (Θ.Epi C T ξ₀)|
        ≤ 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ
      ∧ Θ.Epi C T ξ₀
        ≤ 2 * Θ.EpiPlug C T ξ₀ ϱ ρ + 25 / 2 * Lμ ^ 2 * (1 + T) ^ 2 * Θ.lawGap ϱ ρ ^ 2
      ∧ Θ.EpiPlug C T ξ₀ ϱ ρ
        ≤ 2 * Θ.Epi C T ξ₀ + 25 / 2 * Lμ ^ 2 * (1 + T) ^ 2 * Θ.lawGap ϱ ρ ^ 2 := by
  have hT := (pos_of_div_pos_natCast hτ).le
  have hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ
  have hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le
  exact ⟨Θ.abs_sqrt_EpiPlug_sub_le hT hJ hD hL hLT hC ϱ ρ hNT ξ₀,
    Θ.Epi_le_two_mul_EpiPlug_add hT hJ hD hL hLT hC ϱ ρ hNT ξ₀,
    Θ.EpiPlug_le_two_mul_Epi_add hT hJ hD hL hLT hC ϱ ρ hNT ξ₀⟩

variable {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ}

/-- **The two-sided estimate through the plug-in estimator (Remark C.3) over the enlarged
filtration**: for `G` of full rank, `m, n ≥ 1`, constants satisfying the rank clauses of
Assumption 2.5, `NodeHyps` on the enlarged filtration, the joint Borel measurability of §2.3 and
Assumption C.1 with constant `L_μ`, for an exact discrete solution `Θπ` following `C` with initial
value `ξ₀`, for `T / N ≤ τ_stab = meshOfRank G (10 L²) T α β₁ β₂`, every bare candidate `Θ`, every
law flow `ϱ ⊂ P₂(H)` and every terminal law `ρ ∈ P₂(ℝⁿ)`, with `K_μ = (5/2) L_μ (1 + T)`,
`C_eff⁻¹ ((√Eπ^plug(ϱ) − K_μ 𝒲(ϱ))₊)² ≤ Dπ ≤ C_rel (√Eπ^plug(ϱ) + K_μ 𝒲(ϱ))²`, with
`C_eff = effConst (10 L²) T` and `C_rel = constRelOfRank G (10 L²) T α β₁ β₂`. -/
theorem two_sided_plugIn_levyL2GridDriversEnl (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hN : NodeHyps (enlJoint 𝒢₀ D h𝒢₀) P T N G L α β₁ β₂ C)
    (hJ : JointBorel T C) (hC : AssumptionC1 T Lμ C)
    (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    (GridTuple.effConst (10 * L ^ 2) T)⁻¹
        * max (Real.sqrt (Θ.EpiPlug C T ξ₀ ϱ ρ) - 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ) 0 ^ 2
        ≤ Θ.Dpi Θπ.cand
      ∧ Θ.Dpi Θπ.cand ≤ constRelOfRank G (10 * L ^ 2) T α β₁ β₂
        * (Real.sqrt (Θ.EpiPlug C T ξ₀ ϱ ρ) + 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ) ^ 2 := by
  have hT := (pos_of_div_pos_natCast hτ).le
  obtain ⟨hlow, hup⟩ := two_sided_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hG hm hn hc hN hJ hτs
    hπs hπ hξ Θ
  have hbr := (plugIn_bridge_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hN.lipschitz
    hN.terminalLipschitz hJ hC Θ ξ₀ ϱ ρ).1
  exact two_sided_of_abs_sqrt_sub_le
    (inv_nonneg.mpr (GridTuple.effConst_pos (by positivity) hT).le)
    (constRelOfRank_nonneg hG hm hn (by positivity) hT hc.α_nonneg hc.β₂_nonneg)
    (Θ.Epi_nonneg C T ξ₀) hlow hup hbr

end HVecCand

end APosteriori.CoupledFBSDEJ
