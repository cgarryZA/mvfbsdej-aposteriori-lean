/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecPlugInEnl
import Dissertation.Aposteriori.Spec.DiscreteTheorems

/-!
# Scoring with an estimated law under the printed assumptions

The stochastic basis is the usual augmentation `ℱ = enlJoint 𝒢₀ D h𝒢₀` of the filtration generated
by an initial σ-algebra `𝒢₀` and a Lévy driver `D = (W, N)` independent of it; the discrete drivers
on `N ≥ 1` uniform steps of size `τ = T / N > 0` are `levyL2GridDriversEnl`. For a candidate
`Θ ∈ 𝒮_π`, an initial datum `ξ₀`, a law flow `ϱ = (ϱᵢ)_{i<N} ⊂ P₂(H)` and a terminal law
`ϱ_N ∈ P₂(ℝⁿ)`, `Eπ^plug(ϱ)` is the estimator of Definition 3.9 with the node laws of the candidate
replaced by `ϱ` and `𝒲(ϱ) = max(maxᵢ W₂(μ̂ᵢ, ϱᵢ), W₂(Law X̂_N, ϱ_N))`.

**Proposition C.2** assumes Assumption C.1 with a constant `L_μ`, besides the standing Assumption
2.3, imposed at the nodes by Convention 3.1: along a candidate the coefficient evaluations at the
nodes are then square integrable. The statement below takes (2.3), Assumption 2.3 with a constant
`L`, its interior bound at the nodes (Convention 3.1 for Assumption 2.3, the field
`Convention31.lipschitz`) and `AssumptionC1`, and gives
`|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`; the two squared forms follow
(`HVecCand.Epi_le_two_mul_EpiPlug_add`, `HVecCand.EpiPlug_le_two_mul_Epi_add`).

**Remark C.3** combines Proposition C.2 with Theorems 4.1 and 4.2: under Assumptions 2.2–2.5,
Convention 3.1 and Assumption C.1, below `τ_stab = meshOfRank G (10 L²) T α β₁ β₂`, with
`K_μ = (5/2) L_μ (1 + T)`,
`C_eff⁻¹ ((√Eπ^plug(ϱ) − K_μ 𝒲(ϱ))₊)² ≤ Dπ ≤ C_rel (√Eπ^plug(ϱ) + K_μ 𝒲(ϱ))²`.

## Main statements

* `abs_sqrt_EpiPlug_sub_le_of_lipTerminal` — Proposition C.2 under the nodewise and terminal
  Lipschitz bounds.
* `abs_sqrt_EpiPlug_sub_le_of_assumptions` — Proposition C.2 under Assumption 2.3.
* `two_sided_plugIn_of_assumptions` — Remark C.3.
-/

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver Dissertation.Law
  Dissertation.WellPosedness Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec
  Dissertation.WellPosedness.Enlarged Dissertation.CoupledFBSDEJ

namespace Dissertation.Aposteriori.Spec

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {T L Lμ α β₁ β₂ : ℝ} {N : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-- **Proposition C.2 under the nodewise and terminal bounds.** Over `enlJoint 𝒢₀ D h𝒢₀`, with
`N ≥ 1` steps of size `τ = T / N > 0`, let the coefficients satisfy (2.3), the interior bound of
Assumption 2.3 at the nodes with a constant `L`, the terminal bound (2.6) with `L` and
Assumption C.1 with a constant `L_μ`. For every candidate `Θ ∈ 𝒮_π`, initial datum `ξ₀`, law flow
`ϱ ⊂ P₂(H)` and terminal law `ρ ∈ P₂(ℝⁿ)`, `|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`. -/
theorem abs_sqrt_EpiPlug_sub_le_of_lipTerminal
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) [NeZero N] (hτ : 0 < T / N)
    (hJ : JointBorel T C) (hLT : LipTerminal (enlJoint 𝒢₀ D h𝒢₀) P T L C.g)
    (h31 : ∀ i < N, LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt T N i) L C)
    (hC : AssumptionC1 T Lμ C) (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)) (ϱ : Fin N → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    |Real.sqrt (Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ)
        - Real.sqrt (Θ.Epi C T fun a ω => ξ₀ ω a)|
      ≤ 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ :=
  HVecCand.abs_sqrt_EpiPlug_sub_le
    (Θ := Θ)
    (hT := (pos_of_div_pos_natCast hτ).le)
    (hJ := hJ)
    (hD := levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ)
    (hL := fun i hi => lipInteriorAt_iff_diagonalLipschitzHAt.mp (h31 i hi))
    (hLT := lipTerminal_iff_terminalLipschitz.mp hLT)
    (hC := hC)
    (ϱ := ϱ)
    (ρ := ρ)
    (hNT := (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le)
    (ξ₀ := fun a ω => ξ₀ ω a)

/-- **Proposition C.2 under the printed assumptions.** Over `enlJoint 𝒢₀ D h𝒢₀`, with `N ≥ 1`
steps of size `τ = T / N > 0`, let the coefficients satisfy (2.3), Assumption 2.3 with a constant
`L`, its interior bound at the nodes (Convention 3.1 for Assumption 2.3) and Assumption C.1 with a
constant `L_μ`. For every candidate `Θ ∈ 𝒮_π`, initial datum `ξ₀`, law flow `ϱ ⊂ P₂(H)` and
terminal law `ρ ∈ P₂(ℝⁿ)`, `|√Eπ^plug(ϱ) − √Eπ| ≤ (5/2) L_μ (1 + T) 𝒲(ϱ)`. -/
theorem abs_sqrt_EpiPlug_sub_le_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) [NeZero N] (hτ : 0 < T / N)
    (hJ : JointBorel T C) (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (h31 : ∀ i < N, LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt T N i) L C)
    (hC : AssumptionC1 T Lμ C) (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)) (ϱ : Fin N → P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    |Real.sqrt (Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ)
        - Real.sqrt (Θ.Epi C T fun a ω => ξ₀ ω a)|
      ≤ 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ :=
  abs_sqrt_EpiPlug_sub_le_of_lipTerminal D h𝒢₀ hind₀ hτ hJ h23.terminal h31 hC Θ ξ₀ ϱ ρ

/-- **Remark C.3 under the printed assumptions.** Over `enlJoint 𝒢₀ D h𝒢₀`, with `n, m ≥ 1` and
`N ≥ 1` steps of size `τ = T / N > 0`, let the coefficients satisfy (2.3), Assumption 2.2 with the
initial datum `ξ₀`, Assumption 2.3 with a constant `L`, Assumption 2.4 (`G` of full rank),
Assumption 2.5 with `G` and constants `α, β₁, β₂`, Convention 3.1 with `G, L, β₁, β₂` and
Assumption C.1 with a constant `L_μ`. For an exact discrete solution `Θπ` following `C` with
initial value `ξ₀`, for `τ ≤ τ_stab = meshOfRank G (10 L²) T α β₁ β₂`, every candidate
`Θ ∈ 𝒮_π`, law flow `ϱ ⊂ P₂(H)` and terminal law `ρ ∈ P₂(ℝⁿ)`, with `K_μ = (5/2) L_μ (1 + T)`,
`C_eff⁻¹ ((√Eπ^plug(ϱ) − K_μ 𝒲(ϱ))₊)² ≤ Dπ ≤ C_rel (√Eπ^plug(ϱ) + K_μ 𝒲(ϱ))²`, with
`C_eff = effConst (10 L²) T` and `C_rel = constRelOfRank G (10 L²) T α β₁ β₂`. -/
theorem two_sided_plugIn_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hn : 0 < n) (hm : 0 < m) [NeZero N]
    (hτ : 0 < T / N) (hJ : JointBorel T C) (h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (h31 : Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C) (hC : AssumptionC1 T Lμ C)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
    (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    (GridTuple.effConst (10 * L ^ 2) T)⁻¹
        * max (Real.sqrt (Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ)
          - 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ) 0 ^ 2
        ≤ Θ.Dpi Θπ.cand
      ∧ Θ.Dpi Θπ.cand ≤ constRelOfRank G (10 * L ^ 2) T α β₁ β₂
        * (Real.sqrt (Θ.EpiPlug C T (fun a ω => ξ₀ ω a) ϱ ρ)
          + 5 / 2 * Lμ * (1 + T) * Θ.lawGap ϱ ρ) ^ 2 :=
  HVecCand.two_sided_plugIn_levyL2GridDriversEnl
    (𝒢₀ := 𝒢₀)
    (D := D)
    (h𝒢₀ := h𝒢₀)
    (hind₀ := hind₀)
    (hτ := hτ)
    (hG := hG)
    (hm := hm.ne')
    (hn := hn.ne')
    (hc := h25.constants)
    (hN := h31.nodeHyps h23.terminal h25.terminalMonotone)
    (hJ := hJ)
    (hC := hC)
    (hτs := hτs)
    (hπs := hπs)
    (hπ := hπ)
    (hξ := hξ)
    (Θ := Θ)
    (ϱ := ϱ)
    (ρ := ρ)

end Dissertation.Aposteriori.Spec
