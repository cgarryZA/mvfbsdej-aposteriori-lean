/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecEnlTheorems
import APosteriori.Spec.Examples
import MVFBSDEJ.WellPosedness.Spec.Bridge22

/-!
# The discrete theory of the a-posteriori paper under the printed assumptions

The stochastic basis is the usual augmentation `ℱ = enlJoint 𝒢₀ D h𝒢₀` of the filtration generated
by an initial σ-algebra `𝒢₀` and a Lévy driver `D = (W, N)` independent of it; the discrete drivers
on `N ≥ 1` uniform steps of size `τ = T / N > 0` are `levyL2GridDriversEnl`. Propositions 3.5 and
3.7, Corollary 3.6 and Theorems 3.8, 4.2 and 4.3 of the a-posteriori paper are stated under
Assumptions 2.2–2.5, and Theorem 4.1 under Assumption 2.3; by Convention 3.1 the discrete results
impose the interior conditions of these assumptions at the nodes `t_i`, `i < N`. The statements
below take:

* the joint Borel measurability of §2.3, `JointBorel`;
* Assumption 2.2 for the initial datum `ξ₀ : Ω → ℝⁿ`, `Assumption22`;
* Assumption 2.3 with a constant `L`, `Assumption23`;
* Assumption 2.4, `G` of full rank;
* Assumption 2.5 with `G` and constants `α, β₁, β₂`, `Assumption25`;
* Convention 3.1, `Convention31`, with the constants `G, L, β₁, β₂` of Assumptions 2.3 and 2.5;
  for Theorem 4.1, which assumes Assumption 2.3 only, its interior bound at the nodes, the field
  `Convention31.lipschitz`.

The node conditions `NodeHyps` consumed by the discrete theory are Convention 3.1 together with
the terminal bound of Assumption 2.3 and the terminal inequality of Assumption 2.5
(`Convention31.nodeHyps`), and the node Lipschitz bound of Theorem 4.1 is the interior bound of
Assumption 2.3 at the nodes in the form `DiagonalLipschitzHAt`
(`lipInteriorAt_iff_diagonalLipschitzHAt`). The explicit thresholds
`τ_stab = meshOfRank G (10 L²) T α β₁ β₂`, `τ⋆ = wpMesh G L T α β₁ β₂` and
`τ₀ = apostMesh G L T α β₁ β₂` are positive under Assumptions 2.4 and 2.5 (`meshOfRank_pos`,
`wpMesh_pos`, `apostMesh_pos`), so each statement gives the printed form "there is `τ₀ > 0` such
that for `τ < τ₀`". Assumption 2.2 enters Proposition 3.7 and Theorem 3.8 only, through
`ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ)`.

## Main statements

* `gridStep_pos_iff` — on `N ≥ 1` steps, `T / N > 0` if and only if `T > 0`.
* `Assumption22.memLp_coord`, `Assumption22.stronglyMeasurable_coord` — the coordinates of the
  initial datum under Assumption 2.2.
* `stability_of_assumptions` — Proposition 3.5.
* `initial_datum_stability_of_assumptions` — Corollary 3.6.
* `exists_isScheme_follows_of_assumptions` — Proposition 3.7.
* `wellPosed_two_sided_of_assumptions` — Theorems 3.8 and 4.3.
* `efficiency_of_assumptions` — Theorem 4.1.
* `reliability_of_assumptions` — Theorem 4.2.
* `two_sided_of_assumptions` — Theorem 4.3.
* `decide_compare_ne_gt` — the rank case `compare m n` determines whether `m ≤ n`.
-/

open MeasureTheory ProbabilityTheory LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence
                APosteriori.WellPosedness.Existence APosteriori.CoupledFBSDEJ

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {T L α β₁ β₂ : ℝ} {N : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-! ### The grid step and the initial datum -/

/-- On `N ≥ 1` steps, the step `T / N` of the uniform grid is positive if and only if the horizon
`T` is. -/
theorem gridStep_pos_iff [NeZero N] : 0 < T / N ↔ 0 < T :=
  div_pos_iff_of_pos_right (Nat.cast_pos.mpr (NeZero.pos N))

omit [IsProbabilityMeasure P] in
/-- Under Assumption 2.2 each coordinate of the initial datum is square integrable. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.Assumption22.memLp_coord
    {ℱ : Filtration ℝ mΩ} (h : Assumption22 ℱ P T C ξ₀) (a : Fin n) :
    MemLp (fun ω => ξ₀ ω a) 2 P :=
  memLp_iff_forall_coord.mp h.initial_memLp a

omit [IsProbabilityMeasure P] in
/-- Under Assumption 2.2 each coordinate of the initial datum is strongly `ℱ₀`-measurable. -/
theorem _root_.MVFBSDEJ.WellPosedness.Spec.Assumption22.stronglyMeasurable_coord
    {ℱ : Filtration ℝ mΩ} (h : Assumption22 ℱ P T C ξ₀) (a : Fin n) :
    StronglyMeasurable[ℱ 0] fun ω => ξ₀ ω a :=
  (stronglyMeasurable_iff_forall_coord.mp h.initial_meas a).stronglyMeasurable

/-! ### Proposition 3.5 and Corollary 3.6 -/

/-- **Proposition 3.5 under the printed assumptions.** Over `enlJoint 𝒢₀ D h𝒢₀`, with `n, m ≥ 1`
and `N ≥ 1` steps of size `τ = T / N > 0`, let the coefficients satisfy the joint Borel
measurability of §2.3, Assumption 2.2 with the initial datum `ξ₀`, Assumption 2.3 with a constant
`L`, Assumption 2.4 (`G` of full rank), Assumption 2.5 with `G` and constants `α, β₁, β₂`, and
Convention 3.1 with `G, L, β₁, β₂`. Let `Θ` be an exact discrete solution following `C` with initial
value `ξ₀`, and `Θ'` a perturbed tuple following `C` with perturbation data `pert`. For
`τ ≤ τ_stab = meshOfRank G (10 L²) T α β₁ β₂`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C_stab (E|δX₀|² + E|ζ|² + P)`, with
`C_stab = constOfRank G (10 L²) T α β₁ β₂`. -/
theorem stability_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hn : 0 < n) (hm : 0 < m) [NeZero N]
    (hτ : 0 < T / N) (_hJ : JointBorel T C) (_h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (h31 : Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C)
    {Θ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m}
    {pert : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hs : Θ.IsScheme)
    (hΘ : Θ.Follows C T) (_hξ : ∀ a, (Θ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
    (hp : Θ'.IsPerturbedScheme pert) (hΘ' : Θ'.Follows C T)
    (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
      ≤ constOfRank G (10 * L ^ 2) T α β₁ β₂ * Θ.dataSq Θ' pert :=
  HVecTuple.stability_levyL2GridDriversEnl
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
    (hΘ := hΘ)
    (hΘ' := hΘ')
    (hs := hs)
    (hp := hp)
    (hτs := hτs)

/-- **Corollary 3.6 under the printed assumptions.** Under the hypotheses of
`stability_of_assumptions`, let `Θ` be an exact discrete solution following `C` with initial value
`ξ₀` and `Θ'` another exact discrete solution following `C`. For `τ ≤ τ_stab`,
`max E|δXₖ|² + max E|δYₖ|² + ∑ τ ∑_c E‖δZ_{c,i}‖² + E|δM_N|² ≤ C_stab E|δX₀|²`, and if the initial
values agree almost everywhere, the two solutions agree coordinate by coordinate almost
everywhere. -/
theorem initial_datum_stability_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hn : 0 < n) (hm : 0 < m) [NeZero N]
    (hτ : 0 < T / N) (_hJ : JointBorel T C) (_h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (h31 : Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C)
    {Θ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hs : Θ.IsScheme)
    (hΘ : Θ.Follows C T) (_hξ : ∀ a, (Θ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
    (hs' : Θ'.IsScheme) (hΘ' : Θ'.Follows C T)
    (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂) :
    Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' + Θ.eMN Θ'
        ≤ constOfRank G (10 * L ^ 2) T α β₁ β₂ * Θ.eX Θ' 0
      ∧ ((∀ a, (Θ.fwd a).X 0 =ᵐ[P] (Θ'.fwd a).X 0) →
        (∀ a i, (Θ.fwd a).X i =ᵐ[P] (Θ'.fwd a).X i)
          ∧ (∀ c i, (Θ.bwd c).Y i =ᵐ[P] (Θ'.bwd c).Y i)
          ∧ (∀ c i, (Θ.bwd c).M i =ᵐ[P] (Θ'.bwd c).M i)
          ∧ ∀ c i, (Θ.bwd c).Z i =ᵐ[P] (Θ'.bwd c).Z i) :=
  HVecTuple.initial_datum_stability_levyL2GridDriversEnl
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
    (hΘ := hΘ)
    (hΘ' := hΘ')
    (hs := hs)
    (hs' := hs')
    (hτs := hτs)

/-! ### Proposition 3.7 and Theorem 3.8 -/

/-- **Proposition 3.7 under the printed assumptions.** Under the hypotheses of
`stability_of_assumptions` on the coefficients, for `τ ≤ τ⋆ = wpMesh G L T α β₁ β₂` the discrete
scheme has an exact solution following `C` with initial value `ξ₀`. -/
theorem exists_isScheme_follows_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hn : 0 < n) (hm : 0 < m) [NeZero N]
    (hτ : 0 < T / N) (hJ : JointBorel T C) (h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (h31 : Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C)
    (hτs : T / N ≤ wpMesh G L T α β₁ β₂) :
    ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      Θπ.IsScheme ∧ Θπ.Follows C T ∧ ∀ a, (Θπ.fwd a).X 0 = fun ω => ξ₀ ω a :=
  HVecTuple.exists_isScheme_follows_levyL2GridDriversEnl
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
    (hτs := hτs)
    (hξ := h22.memLp_coord)
    (hξm := h22.stronglyMeasurable_coord)

/-- **Theorems 3.8 and 4.3 under the printed assumptions.** Under the hypotheses of
`stability_of_assumptions` on the coefficients, for `τ ≤ τ₀ = apostMesh G L T α β₁ β₂` the
discrete scheme has an exact solution `Θπ` following `C` with initial value `ξ₀`, unique up to
almost everywhere agreement among exact solutions following `C`, and every candidate `Θ ∈ 𝒮_π`
satisfies `C_eff⁻¹ Eπ ≤ Dπ ≤ C_rel Eπ` against it, with `C_eff = effConst (10 L²) T` and
`C_rel = constRelOfRank G (10 L²) T α β₁ β₂`. -/
theorem wellPosed_two_sided_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hn : 0 < n) (hm : 0 < m) [NeZero N]
    (hτ : 0 < T / N) (hJ : JointBorel T C) (h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (h31 : Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C)
    (hτs : T / N ≤ apostMesh G L T α β₁ β₂) :
    ∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      Θπ.IsScheme ∧ Θπ.Follows C T ∧ (∀ a, (Θπ.fwd a).X 0 = fun ω => ξ₀ ω a)
      ∧ (∀ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θ'.IsScheme →
        Θ'.Follows C T → (∀ a, (Θ'.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
        (∀ a i, (Θ'.fwd a).X i =ᵐ[P] (Θπ.fwd a).X i)
          ∧ (∀ c i, (Θ'.bwd c).Y i =ᵐ[P] (Θπ.bwd c).Y i)
          ∧ (∀ c i, (Θ'.bwd c).M i =ᵐ[P] (Θπ.bwd c).M i)
          ∧ ∀ c i, (Θ'.bwd c).Z i =ᵐ[P] (Θπ.bwd c).Z i)
      ∧ ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        (GridTuple.effConst (10 * L ^ 2) T)⁻¹ * Θ.Epi C T (fun a ω => ξ₀ ω a) ≤ Θ.Dpi Θπ.cand
          ∧ Θ.Dpi Θπ.cand
            ≤ constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * Θ.Epi C T fun a ω => ξ₀ ω a :=
  HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl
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
    (hτs := hτs)
    (hξ := h22.memLp_coord)
    (hξm := h22.stronglyMeasurable_coord)

/-! ### Theorems 4.1, 4.2 and 4.3 -/

/-- **Theorem 4.1 under the printed assumptions.** Over `enlJoint 𝒢₀ D h𝒢₀`, with `N ≥ 1` steps of
size `τ = T / N > 0`, let the coefficients satisfy the joint Borel measurability of §2.3, Assumption
2.3 with a constant `L`, and its interior bound at the nodes (Convention 3.1 for Assumption 2.3).
For an exact discrete solution `Θπ` following `C` with initial value `ξ₀` and every candidate
`Θ ∈ 𝒮_π`, `Eπ ≤ C_eff Dπ`, with `C_eff = effConst (10 L²) T ≤ 240 (1 + T)² (1 + L)²`
(`GridTuple.effConst_ten_sq_le`). -/
theorem efficiency_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) [NeZero N] (hτ : 0 < T / N)
    (hJ : JointBorel T C) (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (h31 : ∀ i < N, LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P (gridPt T N i) L C)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) :
    Θ.Epi C T (fun a ω => ξ₀ ω a) ≤ GridTuple.effConst (10 * L ^ 2) T * Θ.Dpi Θπ.cand :=
  HVecCand.efficiency_levyL2GridDriversEnl
    (𝒢₀ := 𝒢₀)
    (D := D)
    (h𝒢₀ := h𝒢₀)
    (hind₀ := hind₀)
    (hτ := hτ)
    (hL := fun i hi => lipInteriorAt_iff_diagonalLipschitzHAt.mp (h31 i hi))
    (hLT := lipTerminal_iff_terminalLipschitz.mp h23.terminal)
    (hJ := hJ)
    (hπs := hπs)
    (hπ := hπ)
    (hξ := hξ)
    (Θ := Θ)

/-- **Theorem 4.2 under the printed assumptions.** Under the hypotheses of
`stability_of_assumptions` on the coefficients, for an exact discrete solution `Θπ` following `C`
with initial value `ξ₀`, for `τ ≤ τ_stab` and every candidate `Θ ∈ 𝒮_π`, `Dπ ≤ C_rel Eπ`, with
`C_rel = constRelOfRank G (10 L²) T α β₁ β₂`. -/
theorem reliability_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hn : 0 < n) (hm : 0 < m) [NeZero N]
    (hτ : 0 < T / N) (hJ : JointBorel T C) (_h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (h31 : Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
    (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) :
    Θ.Dpi Θπ.cand ≤ constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * Θ.Epi C T fun a ω => ξ₀ ω a :=
  HVecCand.reliability_levyL2GridDriversEnl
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
    (hτs := hτs)
    (hπs := hπs)
    (hπ := hπ)
    (hξ := hξ)
    (Θ := Θ)

/-- **Theorem 4.3 under the printed assumptions.** Under the hypotheses of
`reliability_of_assumptions`, `C_eff⁻¹ Eπ ≤ Dπ ≤ C_rel Eπ`, with `C_eff = effConst (10 L²) T` and
`C_rel = constRelOfRank G (10 L²) T α β₁ β₂`. -/
theorem two_sided_of_assumptions
    (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hn : 0 < n) (hm : 0 < m) [NeZero N]
    (hτ : 0 < T / N) (hJ : JointBorel T C) (_h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (h31 : Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a)
    (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) :
    (GridTuple.effConst (10 * L ^ 2) T)⁻¹ * Θ.Epi C T (fun a ω => ξ₀ ω a) ≤ Θ.Dpi Θπ.cand
      ∧ Θ.Dpi Θπ.cand ≤ constRelOfRank G (10 * L ^ 2) T α β₁ β₂ * Θ.Epi C T fun a ω => ξ₀ ω a :=
  HVecCand.two_sided_levyL2GridDriversEnl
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
    (hτs := hτs)
    (hπs := hπs)
    (hπ := hπ)
    (hξ := hξ)
    (Θ := Θ)

/-! ### The linear benchmark -/

/-- The rank case `compare m n` determines whether `m ≤ n`. -/
theorem decide_compare_ne_gt (m n : ℕ) : decide (compare m n ≠ .gt) = decide (m ≤ n) := by
  by_cases h : m ≤ n
  · have : compare m n ≠ .gt := fun h' => absurd (compare_gt_iff_gt.mp h') (not_lt.mpr h)
    simp [h, this]
  · have : compare m n = .gt := compare_gt_iff_gt.mpr (not_le.mp h)
    simp [h, this]

end APosteriori.Spec
