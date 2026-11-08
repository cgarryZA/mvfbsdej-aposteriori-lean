/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecEffConst
import APosteriori.HVecExistence

/-!
# The discrete estimates with explicit constants

For coefficients `C` satisfying the node conditions `NodeHyps` with constants `L` and
`G, α, β₁, β₂`, `G` of full rank and the constants satisfying the rank clauses of Assumption 2.5,
the thresholds and constants of the discrete theory are the following explicit functions:

* Proposition 3.5 and the uniqueness in Theorem 3.6: the threshold
  `τ_stab = meshOfRank G (10 L²) T α β₁ β₂` and the constant
  `C_stab = constOfRank G (10 L²) T α β₁ β₂`;
* Theorem 4.1(i): the constant `C_eff = effConst (10 L²) T`, on every grid;
* Theorem 4.1(ii): the threshold `τ_stab` and the constant
  `C_rel = constRelOfRank G (10 L²) T α β₁ β₂ = 4 + 2 C_stab (9 + 40 L² + 60 L² T)`;
* Theorem 4.1: `c = C_eff⁻¹` and `C = C_rel` below `τ_stab`;
* Theorem 3.6: the threshold `τ⋆ = wpMesh G L T α β₁ β₂`, and with
  Theorem 4.1 the threshold `τ₀ = apostMesh G L T α β₁ β₂ = min(τ_stab, τ⋆)`.

Inside them the Young parameter, the parameter `θ = 1/2` and the discrete Grönwall factors
`K_F = exp(6 (1 + K) T)`, `K_B = exp(2 C_{1/2}(K) T)` at the squared Lipschitz constant `K = 10 L²`
are fixed functions of the same data, so no free parameter remains. The branch of the closure is
Case A when `β₁ > 0` and `m ≤ n` and Case B otherwise, and `G` enters through `‖G‖` and
`c_G = s_min(G)⁻²` only: every threshold and constant is the value at
`(L, T, ‖G‖, c_G, α, β₁, β₂, m ≤ n)` of a function of real data and a boolean
(`meshOfRank_eq_ofData`, …, `apostMesh_eq_ofData`).

The estimates hold on every grid of horizon `N τ ≤ T` and mesh `τ` below the threshold, for
drivers whose node σ-algebras lie inside the filtration of the node conditions at the nodes.

## Main definitions

* `constRelOfRank` — the reliability constant by branch.
* `apostMesh` — the threshold of Theorems 3.6 and 4.1 together.
* `meshOfData`, `constOfData`, `constRelOfData`, `wpMeshOfData`, `apostMeshOfData` — the
  thresholds and constants as functions of `(L, T, g, c_G, α, β₁, β₂)` and the rank case.

## Main statements

* `HVecTuple.reliability_of_rank_mesh` — Theorem 4.1(ii) below `meshOfRank`, both branches.
* `HVecTuple.stability_of_nodeHyps_mesh` — Proposition 3.5 with explicit constants.
* `HVecTuple.initial_datum_stability_of_nodeHyps_mesh` — initial-datum stability and the
  uniqueness in Theorem 3.6, with explicit constants.
* `HVecTuple.efficiency_of_nodeHyps_horizon` — Theorem 4.1(i) with `C_eff(10 L², T)`.
* `HVecTuple.reliability_of_nodeHyps_mesh` — Theorem 4.1(ii) with explicit constants.
* `meshOfRank_eq_ofData`, `constOfRank_eq_ofData`, `constRelOfRank_eq_ofData`,
  `wpMesh_eq_ofData`, `apostMesh_eq_ofData` — the dependence on `G` through `‖G‖`, `c_G` and the
  rank case only.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The reliability constant and the threshold of the two-sided estimate -/

section Rank

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)

/-- The reliability constant of Theorem 4.1(ii) for `G` of full rank,
`C_rel = 4 + 2 C_stab (9 + 4L + 6LT)`, with `C_stab = constOfRank G L T α β₁ β₂` the constant of
Proposition 3.5 by the branch of the closure. -/
noncomputable def constRelOfRank : ℝ :=
  4 + 2 * constOfRank G L T α β₁ β₂ * (9 + 4 * L + 6 * L * T)

/-- The threshold of discrete well-posedness together with the two-sided estimate:
`τ₀ = min(τ_stab, τ⋆)`, with `τ_stab = meshOfRank G (10 L²) T α β₁ β₂` the threshold of
Proposition 3.5 at the squared Lipschitz constant `10 L²` and `τ⋆ = wpMesh G L T α β₁ β₂` the
threshold of Theorem 3.6. -/
noncomputable def apostMesh : ℝ :=
  min (meshOfRank G (10 * L ^ 2) T α β₁ β₂) (wpMesh G L T α β₁ β₂)

variable {G L T α β₁ β₂}

theorem apostMesh_pos (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hT : 0 ≤ T)
    (hc : Constants n m α β₁ β₂) : 0 < apostMesh G L T α β₁ β₂ :=
  lt_min (meshOfRank_pos hG hm hn (by positivity) hT hc.α_nonneg hc.β₂_nonneg)
    (wpMesh_pos hG hm hn hT hc)

theorem apostMesh_le_meshOfRank : apostMesh G L T α β₁ β₂ ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂ :=
  min_le_left _ _

theorem apostMesh_le_wpMesh : apostMesh G L T α β₁ β₂ ≤ wpMesh G L T α β₁ β₂ :=
  min_le_right _ _

end Rank

/-! ### Reliability below the explicit threshold -/

namespace HVecTuple
open MVFBSDEJ APosteriori

section Tuple

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  [NeZero N] {HB HJ : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
  [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ] {D : HGridDrivers μ N (WithLp 2 (HB × HJ))}
  {n m : ℕ} {Θ Θπ : HVecTuple D n m} {c : HVecCoeffData D n m} {G : Matrix (Fin m) (Fin n) ℝ}

/-- **Reliability below the explicit threshold** (Theorem 4.1(ii), both branches): for `G` of full
rank, `m, n ≥ 1`, and constants satisfying the rank clauses of Assumption 2.5, under the squared
Lipschitz bounds with constant `L` of the candidate and of the exact solution against the
scheme-following tuple and the `G`-monotonicity of the exact solution against it, on every grid of
horizon `N τ ≤ T` and mesh `τ ≤ meshOfRank G L T α β₁ β₂`,
`Dπ ≤ constRelOfRank G L T α β₁ β₂ Eπ`. -/
theorem reliability_of_rank_mesh (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    {α β₁ β₂ : ℝ} (hc : Constants n m α β₁ β₂) (hΘπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L)
    (hLipC : Θ.LipschitzDiff (Θ.aux c) L) (hLipπ : Θπ.LipschitzDiff (Θ.aux c) L)
    (hmono : Θπ.MonotoneDiff (Θ.aux c) G α β₁ β₂) {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshOfRank G L T α β₁ β₂) :
    (Θ.apostOf Θπ).Dpi ≤ constRelOfRank G L T α β₁ β₂ * (Θ.apostOf Θπ).Epi := by
  unfold meshOfRank at hτ
  unfold constRelOfRank constOfRank
  split_ifs at hτ ⊢ with hcase
  · exact Θ.reliability_mesh_of_rank Θπ c hG hcase.2 hm hn hΘπ hL hLipC hLipπ hc.α_nonneg
      hcase.1 hc.β₂_nonneg hmono hT hτ
  · have hBcase : n ≤ m ∧ 0 < α ∧ 0 < β₂ := by
      rcases lt_trichotomy m n with hlt | heq | hgt
      · exact absurd ⟨hc.rank_lt hlt, hlt.le⟩ hcase
      · have hb1 : β₁ = 0 := by
          by_contra hne
          exact hcase ⟨lt_of_le_of_ne hc.β₁_nonneg (Ne.symm hne), heq.le⟩
        have h1 := hc.terminal_or_backward
        have h2 := hc.backward_or_forward
        exact ⟨heq.ge, by linarith, by linarith⟩
      · exact ⟨hgt.le, hc.rank_gt hgt⟩
    exact Θ.reliabilityB_mesh_of_rank Θπ c hG hBcase.1 hm hn hΘπ hL hLipC hLipπ hBcase.2.1
      hc.β₁_nonneg hBcase.2.2 hmono hT hτ

end Tuple

/-! ### The estimates for the coefficients of the model -/

section Model

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {C : Coeffs ν n m d} {T L : ℝ} {ℱ : Filtration ℝ mΩ} {G : Matrix (Fin m) (Fin n) ℝ}
  {α β₁ β₂ : ℝ}

/-- **Efficiency (Theorem 4.1(i)) on a grid of horizon `N τ ≤ T`**: for a vector candidate `Θ` and
an exact vector solution `Θπ`, both following `C`, under the interior bound of Assumption 2.3 with
constant `L` at the nodes and the terminal bound of Assumption 2.3 with constant `L`,
`Eπ ≤ C_eff(10 L², T) Dπ`, with no mesh restriction. -/
theorem efficiency_of_nodeHyps_horizon [NeZero N] (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
    (hLT : TerminalLipschitz ℱ μ T L C.g) {Θ Θπ : HVecTuple D n m} (hΘ : Θ.Follows C T)
    (hπ : Θπ.Follows C T) (hπs : Θπ.IsScheme) (hNT : (N : ℝ) * D.τ ≤ T) :
    (Θ.apostOf Θπ).Epi ≤ GridTuple.effConst (10 * L ^ 2) T * (Θ.apostOf Θπ).Dpi :=
  Θ.efficiency_horizon Θπ hπs (by positivity) (lipschitzDiff_of_follows hT hD hL hLT hΘ hπ) hNT

variable (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hc : Constants n m α β₁ β₂)
  (hT : 0 ≤ T) (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C) (hD : D.LeFiltration ℱ T)
  (hNT : (N : ℝ) * D.τ ≤ T)
include hG hm hn hc hT hN hD hNT

/-- **Coefficient-perturbation stability (Proposition 3.5) with explicit constants**: for every
exact vector solution `Θ` and perturbed vector tuple `Θ'` with perturbation data `pert`, both
following `C`, below `τ_stab = meshOfRank G (10 L²) T α β₁ β₂`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C_stab (E|δX₀|² + E|ζ|² + P)`,
`C_stab = constOfRank G (10 L²) T α β₁ β₂`. -/
theorem stability_of_nodeHyps_mesh {Θ Θ' : HVecTuple D n m} {pert : HVecPert D n m}
    (hΘ : Θ.Follows C T) (hΘ' : Θ'.Follows C T) (hs : Θ.IsScheme)
    (hp : Θ'.IsPerturbedScheme pert) (hτ : D.τ ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ constOfRank G (10 * L ^ 2) T α β₁ β₂ * Θ.dataSq Θ' pert :=
  stability_of_rank_mesh hG hm hn hc hs hp (by positivity)
    (lipschitzDiff_of_follows hT hD hN.lipschitz hN.terminalLipschitz hΘ hΘ')
    (monotoneDiff_of_follows G hT hD hN.monotone hN.terminalMonotone hΘ hΘ') hNT hτ

/-- **Initial-datum stability and uniqueness (the uniqueness in Theorem 3.6) with explicit
constants**: for two exact vector solutions `Θ, Θ'` following `C`, below `τ_stab`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C_stab E|δX₀|²`, and for almost
everywhere equal initial values the two solutions agree coordinate by coordinate almost
everywhere. -/
theorem initial_datum_stability_of_nodeHyps_mesh {Θ Θ' : HVecTuple D n m}
    (hΘ : Θ.Follows C T) (hΘ' : Θ'.Follows C T) (hs : Θ.IsScheme) (hs' : Θ'.IsScheme)
    (hτ : D.τ ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
        ≤ constOfRank G (10 * L ^ 2) T α β₁ β₂ * Θ.eX Θ' 0
      ∧ ((∀ a, (Θ.fwd a).X 0 =ᵐ[μ] (Θ'.fwd a).X 0) →
        (∀ a i, (Θ.fwd a).X i =ᵐ[μ] (Θ'.fwd a).X i)
          ∧ (∀ c i, (Θ.bwd c).Y i =ᵐ[μ] (Θ'.bwd c).Y i)
          ∧ (∀ c i, (Θ.bwd c).M i =ᵐ[μ] (Θ'.bwd c).M i)
          ∧ ∀ c i, (Θ.bwd c).Z i =ᵐ[μ] (Θ'.bwd c).Z i) := by
  have hst := stability_of_nodeHyps_mesh hG hm hn hc hT hN hD hNT hΘ hΘ' hs
    hs'.isPerturbedScheme_zero hτ
  rw [dataSq_zero] at hst
  exact ⟨hst, fun h0 => eq_of_stability Θ Θ' hst h0⟩

/-- **Reliability (Theorem 4.1(ii)) with explicit constants**: for every vector candidate `Θ` and
exact vector solution `Θπ`, both following `C`, under the joint Borel measurability of §2.2, below
`τ_stab = meshOfRank G (10 L²) T α β₁ β₂`, `Dπ ≤ C_rel Eπ`,
`C_rel = constRelOfRank G (10 L²) T α β₁ β₂`. -/
theorem reliability_of_nodeHyps_mesh [NeZero N] (hJ : JointBorel T C) {Θ Θπ : HVecTuple D n m}
    (hΘ : Θ.Follows C T) (hπ : Θπ.Follows C T) (hπs : Θπ.IsScheme)
    (hτ : D.τ ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂) :
    (Θ.apostOf Θπ).Dpi ≤ constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * (Θ.apostOf Θπ).Epi := by
  have haux := Θ.follows_auxFollowing hT hJ hD hN.lipschitz hN.terminalLipschitz
  exact reliability_of_rank_mesh hG hm hn hc hπs (by positivity)
    (lipschitzDiff_of_follows hT hD hN.lipschitz hN.terminalLipschitz hΘ haux)
    (lipschitzDiff_of_follows hT hD hN.lipschitz hN.terminalLipschitz hπ haux)
    (monotoneDiff_of_follows G hT hD hN.monotone hN.terminalMonotone hπ haux) hNT hτ

end Model

end HVecTuple

/-! ### The constants as functions of the structural data -/

section Data

/-- The Lipschitz constant along the homotopy of Theorem 3.6, `max(L, β₁ g, β₂ g, g)`, as a
function of `g = ‖G‖`. -/
noncomputable def homConstOfData (g L β₁ β₂ : ℝ) : ℝ := max L (max (max (β₁ * g) (β₂ * g)) g)

/-- The threshold of Proposition 3.5 as a function of `L, T`, `g = ‖G‖`, `c_G`, `α, β₁, β₂` and
the rank case `r = (m ≤ n)`: `meshStab` at `β₁ / (c_G (g² + 1))` when `β₁ > 0` and `r`, and
`meshStabB` at `c_G (g² + 1) α⁻¹`, `c_G (g² + 1) β₂⁻¹` otherwise. -/
noncomputable def meshOfData (L T g cG α β₁ β₂ : ℝ) (r : Bool) : ℝ :=
  if 0 < β₁ ∧ r = true then meshStab L T (β₁ / (cG * (g ^ 2 + 1)))
  else meshStabB L T (cG * (g ^ 2 + 1) * α⁻¹) (cG * (g ^ 2 + 1) * β₂⁻¹)

/-- The constant of Proposition 3.5 as a function of `L, T, g, c_G, α, β₁, β₂` and the rank
case. -/
noncomputable def constOfData (L T g cG α β₁ β₂ : ℝ) (r : Bool) : ℝ :=
  if 0 < β₁ ∧ r = true then constStab L T (β₁ / (cG * (g ^ 2 + 1)))
  else constStabB L T (cG * (g ^ 2 + 1) * α⁻¹) (cG * (g ^ 2 + 1) * β₂⁻¹)

/-- The reliability constant of Theorem 4.1(ii) as a function of `L, T, g, c_G, α, β₁, β₂` and the
rank case. -/
noncomputable def constRelOfData (L T g cG α β₁ β₂ : ℝ) (r : Bool) : ℝ :=
  4 + 2 * constOfData L T g cG α β₁ β₂ r * (9 + 4 * L + 6 * L * T)

/-- The threshold of Theorem 3.6 as a function of `L, T, g, c_G, α, β₁, β₂` and the rank case. -/
noncomputable def wpMeshOfData (L T g cG α β₁ β₂ : ℝ) (r : Bool) : ℝ :=
  meshOfData (10 * homConstOfData g L β₁ β₂ ^ 2) T g cG (min 1 α) β₁ β₂ r

/-- The threshold of Theorems 3.6 and 4.1 together as a function of `L, T, g, c_G, α, β₁, β₂` and
the rank case. -/
noncomputable def apostMeshOfData (L T g cG α β₁ β₂ : ℝ) (r : Bool) : ℝ :=
  min (meshOfData (10 * L ^ 2) T g cG α β₁ β₂ r) (wpMeshOfData L T g cG α β₁ β₂ r)

/-- The threshold of Proposition 3.4 for both rank cases, as a function of
`L, T, g, c_G, α, β₁, β₂`: the smaller of the thresholds of the two branches. -/
noncomputable def meshBothOfData (L T g cG α β₁ β₂ : ℝ) : ℝ :=
  min (meshOfData L T g cG α β₁ β₂ true) (meshOfData L T g cG α β₁ β₂ false)

/-- The constant of Proposition 3.4 for both rank cases, as a function of
`L, T, g, c_G, α, β₁, β₂`: the larger of the constants of the two branches. -/
noncomputable def constBothOfData (L T g cG α β₁ β₂ : ℝ) : ℝ :=
  max (constOfData L T g cG α β₁ β₂ true) (constOfData L T g cG α β₁ β₂ false)

/-- The reliability constant of Theorem 4.1(ii) for both rank cases, as a function of
`L, T, g, c_G, α, β₁, β₂`: the larger of the constants of the two branches. -/
noncomputable def constRelBothOfData (L T g cG α β₁ β₂ : ℝ) : ℝ :=
  max (constRelOfData L T g cG α β₁ β₂ true) (constRelOfData L T g cG α β₁ β₂ false)

variable {L T g cG α β₁ β₂ : ℝ} {r : Bool}

theorem meshOfData_pos (hL : 0 ≤ L) (hT : 0 ≤ T) (hcG : 0 < cG) (hα : 0 ≤ α) (hβ₂ : 0 ≤ β₂) :
    0 < meshOfData L T g cG α β₁ β₂ r := by
  unfold meshOfData
  split_ifs with hcase
  · have := hcase.1
    exact meshStab_pos hL hT (by positivity)
  · exact meshStabB_pos hL hT (by positivity) (by positivity)

theorem meshBothOfData_pos (hL : 0 ≤ L) (hT : 0 ≤ T) (hcG : 0 < cG) (hα : 0 ≤ α)
    (hβ₂ : 0 ≤ β₂) : 0 < meshBothOfData L T g cG α β₁ β₂ :=
  lt_min (meshOfData_pos hL hT hcG hα hβ₂) (meshOfData_pos hL hT hcG hα hβ₂)

theorem meshBothOfData_le (r : Bool) :
    meshBothOfData L T g cG α β₁ β₂ ≤ meshOfData L T g cG α β₁ β₂ r := by
  cases r
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem constOfData_le_constBothOfData (r : Bool) :
    constOfData L T g cG α β₁ β₂ r ≤ constBothOfData L T g cG α β₁ β₂ := by
  cases r
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem constRelOfData_le_constRelBothOfData (r : Bool) :
    constRelOfData L T g cG α β₁ β₂ r ≤ constRelBothOfData L T g cG α β₁ β₂ := by
  cases r
  · exact le_max_right _ _
  · exact le_max_left _ _

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)

/-- The threshold of Proposition 3.5 depends on `G` through `‖G‖`, `c_G = s_min(G)⁻²` and the rank
case only. -/
theorem meshOfRank_eq_ofData :
    meshOfRank G L T α β₁ β₂
      = meshOfData L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (decide (m ≤ n)) := by
  unfold meshOfRank meshOfData
  by_cases h : 0 < β₁ ∧ m ≤ n
  · rw [if_pos h, if_pos (by simpa using h)]
  · rw [if_neg h, if_neg (by simpa using h)]

/-- The constant of Proposition 3.5 depends on `G` through `‖G‖`, `c_G` and the rank case only. -/
theorem constOfRank_eq_ofData :
    constOfRank G L T α β₁ β₂
      = constOfData L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (decide (m ≤ n)) := by
  unfold constOfRank constOfData
  by_cases h : 0 < β₁ ∧ m ≤ n
  · rw [if_pos h, if_pos (by simpa using h)]
  · rw [if_neg h, if_neg (by simpa using h)]

/-- The reliability constant depends on `G` through `‖G‖`, `c_G` and the rank case only. -/
theorem constRelOfRank_eq_ofData :
    constRelOfRank G L T α β₁ β₂
      = constRelOfData L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (decide (m ≤ n)) := by
  unfold constRelOfRank constRelOfData
  rw [constOfRank_eq_ofData]

/-- The threshold of Theorem 3.6 depends on `G` through `‖G‖`, `c_G` and the rank case only. -/
theorem wpMesh_eq_ofData :
    wpMesh G L T α β₁ β₂ = wpMeshOfData L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (decide (m ≤ n)) := by
  unfold wpMesh wpMeshOfData
  rw [meshOfRank_eq_ofData]
  rfl

/-- The threshold of Theorems 3.6 and 4.1 depends on `G` through `‖G‖`, `c_G` and the rank case
only. -/
theorem apostMesh_eq_ofData :
    apostMesh G L T α β₁ β₂
      = apostMeshOfData L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (decide (m ≤ n)) := by
  unfold apostMesh apostMeshOfData
  rw [meshOfRank_eq_ofData, wpMesh_eq_ofData]

end Data

end APosteriori.CoupledFBSDEJ
