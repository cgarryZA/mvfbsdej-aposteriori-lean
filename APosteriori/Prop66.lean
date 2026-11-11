/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Discgap
import APosteriori.HVecCoords
import APosteriori.Spec.Remark32
import MVFBSDEJ.WellPosedness.Spec.Bridge22
import APosteriori.WellPosedness.Spec.Bridge25

/-!
# Proposition 5.5: the discretisation error

Let `Θ = (X, Y, Z, U)` be the solution of (1.1) in `𝒮` over the enlarged filtration and `Θπ` an
exact discrete solution of the Euler scheme at the grid drivers `levyL2GridDriversEnl` with step
`τ = T / N`, with the same initial datum `ξ₀`. Proposition 5.5 of the a-posteriori paper bounds

`maxᵢ 𝔼|X_{tᵢ} − Xπᵢ|² + maxᵢ 𝔼|Y_{tᵢ} − Yπᵢ|²
  + ∑ᵢ τ (𝔼|Žᵢ − Zπᵢ|²_F + 𝔼‖Ǔᵢ − Uπᵢ‖²_{L²(ν)}) + 𝔼|Mπ_N|² ≤ C (ω(τ)² + Reg(τ))`

for `τ` below the threshold of the discrete theory. The left side is the true discrete error
`Dπ(Θ̌, Θπ)` of (1.2) of the grid sampling `Θ̌ = (X̌, Y̌, Ž, Ǔ, 0)` against `Θπ`; reliability
(Theorem 4.1(ii)) bounds `Dπ(Θ̌, Θπ)` by `C_rel Eπ(Θ̌)`, and (B.3) bounds `Eπ(Θ̌)` by
`K (ω(τ)² + Reg(τ))`. So

`C = C_rel · K`,   `C_rel = constRelOfRank G (10 L²) T α β₁ β₂`,   `K = discGapConst L T M`,

with `M` the moment constant of the solution; `C` is finite and does not depend on `N`.

## Main definitions

* `discErr` — the left side of Proposition 5.5.
* `prop66Const` — the constant `C_rel · K`.

## Main statements

* `discErr_le_Dpi` — the left side is at most `Dπ(Θ̌, Θπ)`, with which it agrees.
* `Dpi_sampledCand_le` — `Dπ(Θ̌, Θπ) ≤ C (ω(τ)² + Reg(τ))`, under `NodeHyps`.
* `prop66Const_lt_top` — the constant is finite.
* `discErr_le` — Proposition 5.5 under `NodeHyps`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec APosteriori.CoupledFBSDEJ LevyStochCalc
                LevyStochCalc.Driver
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

/-- **The left side of Proposition 5.5**: for a solution `(X, Y, Z, U)` and a vector tuple `Θπ`
over grid drivers with step `τ`,
`maxₖ 𝔼|X_{tₖ} − Xπₖ|² + maxₖ 𝔼|Y_{tₖ} − Yπₖ|²
  + ∑ᵢ τ (𝔼|Žᵢ − Zπᵢ|²_F + 𝔼‖Ǔᵢ − Uπᵢ‖²_{L²(ν; ℝᵐ)}) + 𝔼|Mπ_N|²`, with
`(Zπᵢ, Uπᵢ) ∈ ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` the integrand state of `Θπ`. -/
noncomputable def discErr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*}
    [MeasurableSpace E] {ν : Measure E} {N n m d : ℕ}
    {D' : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
    (ℱ : Filtration ℝ mΩ) (T : ℝ) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) (Θπ : HVecTuple D' n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) =>
      ∑ a, ∫ ω, (X a (gridPt T N k) ω - (Θπ.fwd a).X k ω) ^ 2 ∂P)
    + Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) =>
      ∑ c, ∫ ω, (Y c (gridPt T N k) ω - (Θπ.bwd c).Y k ω) ^ 2 ∂P)
    + ∑ i : Fin N, D'.τ * (∫ ω, ‖zCell ℱ P T N Z i ω - (Θπ.zuAt i ω).fst‖ ^ 2 ∂P
        + ∫ ω, ‖uCell ℱ P ν T N U i ω - (Θπ.zuAt i ω).snd‖ ^ 2 ∂P)
    + ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P

/-- The constant `C_rel · K` of Proposition 5.5. -/
noncomputable def prop66Const {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)
    (M : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (constRelOfRank G (10 * L ^ 2) T α β₁ β₂) * discGapConst L T M

/-- The constant of Proposition 5.5 is finite for a finite moment constant. -/
theorem prop66Const_lt_top {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)
    {M : ℝ≥0∞} (hM : M < ⊤) : prop66Const G L T α β₁ β₂ M < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (discGapConst_lt_top_of_lt_top L T hM)

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L α β₁ β₂ : ℝ} {N : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N)

/-- **The left side of Proposition 5.5 is at most the true discrete error of the grid sampling**
against the exact discrete solution. -/
theorem discErr_le_Dpi (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) :
    discErr (enlJoint 𝒢₀ D h𝒢₀) T X Y Z U Θπ ≤ (sampledCand h hτ).Dpi Θπ.cand := by
  set Θ := sampledCand h hτ with hΘ
  have hstate : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) =>
      ∑ a, ∫ ω, (X a (gridPt T N k) ω - (Θπ.fwd a).X k ω) ^ 2 ∂P)
      + Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) =>
        ∑ c, ∫ ω, (Y c (gridPt T N k) ω - (Θπ.bwd c).Y k ω) ^ 2 ∂P)
      ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θπ.cand.X a k ω) ^ 2 ∂P)
        + Finset.univ.sup' Finset.univ_nonempty
          (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θπ.cand.Y c k ω) ^ 2 ∂P) :=
    add_le_add
      (Finset.sup'_le _ _ fun k _ =>
        Finset.le_sup' (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θπ.cand.X a k ω) ^ 2 ∂P)
          (Finset.mem_univ k))
      (Finset.sup'_le _ _ fun k _ =>
        Finset.le_sup' (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θπ.cand.Y c k ω) ^ 2 ∂P)
          (Finset.mem_univ k))
  have hzu : ∀ i : Fin N, ∫ ω, ‖zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω - (Θπ.zuAt i ω).fst‖ ^ 2 ∂P
        + ∫ ω, ‖uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω - (Θπ.zuAt i ω).snd‖ ^ 2 ∂P
      = ∑ c, ∫ ω, ‖Θ.Z c i ω - Θπ.cand.Z c i ω‖ ^ 2 ∂P := fun i => by
    have hA : ∀ (c : Fin m) (i : Fin N) (ω : Ω), (Θ.toTuple.bwd c).Z i ω
        = integrandCoordEquiv ν (Fin m) (Fin d) (toLp 2 (zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω,
          uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω)) c := fun _ _ _ => rfl
    have hB : ∀ (c : Fin m) (i : Fin N) (ω : Ω), (Θπ.bwd c).Z i ω
        = integrandCoordEquiv ν (Fin m) (Fin d)
          (toLp 2 ((Θπ.zuAt i ω).fst, (Θπ.zuAt i ω).snd)) c := fun c i ω =>
      (Θπ.integrandCoordEquiv_zuAt i ω c).symm
    rw [← HVecTuple.eZ_eq_integral_of_coords hA hB i, ← HVecTuple.eU_eq_integral_of_coords hA hB i,
      HVecTuple.eZ_add_eU]
    rfl
  have hM : ∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P
      = ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂P :=
    Finset.sum_congr rfl fun c _ => integral_congr_ae (Eventually.of_forall fun ω => by
      change _ = ((0 : ℝ) - _) ^ 2
      rw [zero_sub, neg_sq]
      rfl)
  unfold discErr HVecCand.Dpi
  rw [hM]
  refine add_le_add (add_le_add hstate (le_of_eq ?_)) le_rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hzu i]

variable (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hc : Constants n m α β₁ β₂)
  (hN : NodeHyps (enlJoint 𝒢₀ D h𝒢₀) P T N G L α β₁ β₂ C) (hJ : JointBorel T C)
  (hLa : DiagonalLipschitzH (enlJoint 𝒢₀ D h𝒢₀) P T L C)
  (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)

include hG hm hn hc hN hJ hLa hτs in
/-- **The true discrete error of the grid sampling against the exact discrete solution**: under
the node conditions `NodeHyps` (Convention 3.1 with the terminal halves of Assumptions 2.3 and
2.5), the joint Borel measurability of §2.2 and Assumption 2.3 along the diagonal, for
`T / N ≤ τ_stab`, an exact discrete solution `Θπ` following `C` with the initial datum `ξ₀` of the
solution satisfies `Dπ(Θ̌, Θπ) ≤ C (ω(τ)² + Reg(τ))`, `C = prop66Const G L T α β₁ β₂ M`. -/
theorem Dpi_sampledCand_le [NeZero N]
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) :
    ENNReal.ofReal ((sampledCand h hτ).Dpi Θπ.cand)
      ≤ prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
        * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) := by
  have hrel := HVecCand.reliability_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hG hm hn hc hN hJ hτs
    hπs hπ hξ (sampledCand h hτ)
  have hgap := Epi_sampledCand_le h hτ hJ (HVecTuple.evalMemLp_of_lipschitzAt
    (Θ := (sampledCand h hτ).toTuple) (pos_of_div_pos hτ).le hJ
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ) hN.lipschitz) hLa
  calc ENNReal.ofReal ((sampledCand h hτ).Dpi Θπ.cand)
      ≤ ENNReal.ofReal (constRelOfRank G (10 * L ^ 2) T α β₁ β₂
          * (sampledCand h hτ).Epi C T ξ₀) := ENNReal.ofReal_le_ofReal hrel
    _ = ENNReal.ofReal (constRelOfRank G (10 * L ^ 2) T α β₁ β₂)
          * ENNReal.ofReal ((sampledCand h hτ).Epi C T ξ₀) :=
        ENNReal.ofReal_mul' (HVecCand.Epi_nonneg _ _ _ _)
    _ ≤ _ := by
        rw [prop66Const, mul_assoc]
        gcongr

include h hG hm hn hc hN hJ hLa hτs in
/-- **Proposition 5.5 under the node conditions**: for `T / N ≤ τ_stab` and an exact discrete
solution `Θπ` following `C` with the initial datum `ξ₀` of the solution,
`maxᵢ (𝔼|X_{tᵢ} − Xπᵢ|² + 𝔼|Y_{tᵢ} − Yπᵢ|²) + ∑ᵢ τ (𝔼|Žᵢ − Zπᵢ|²_F + 𝔼‖Ǔᵢ − Uπᵢ‖²_{L²(ν)})
  + 𝔼|Mπ_N|² ≤ C (ω(τ)² + Reg(τ))`, `C = prop66Const G L T α β₁ β₂ M`. -/
theorem discErr_le [NeZero N]
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) :
    ENNReal.ofReal (discErr (enlJoint 𝒢₀ D h𝒢₀) T X Y Z U Θπ)
      ≤ prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
        * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) :=
  (ENNReal.ofReal_le_ofReal (discErr_le_Dpi h hτ Θπ)).trans
    (Dpi_sampledCand_le h hτ hG hm hn hc hN hJ hLa hτs hπs hπ hξ)

end APosteriori
