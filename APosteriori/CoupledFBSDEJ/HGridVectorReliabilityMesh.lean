/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridVectorReliability

/-!
# Reliability below a mesh threshold

Let `H = HB × HJ` with the `L²` product norm — at a Lévy driver `H = ℝᵈ × L²(ν)` — with an `L²`
increment step at each node, and let `G ∈ ℝ^{m×n}` be the coupling matrix. Below the mesh
threshold `τ_stab` of Proposition 3.5, on a grid of horizon `N τ ≤ T`, reliability
(Theorem 4.1(ii)) holds with the constant

`C_rel = 4 + 2 C_stab (9 + 4L + 6LT)`,

`C_stab` the stability constant below the mesh threshold: at the effective coercivity
`β = β₁ / (c_G (g² + 1))` on Case A, and at the effective constants `a = c_G (g² + 1) α⁻¹` and
`b = c_G (g² + 1) β₂⁻¹` on Case B, for any `g ≥ ‖G‖`, the operator norm. The efficiency constant
`C_eff(L, T)` is monotone in the horizon, so efficiency holds with `C_eff(L, T)` on every grid of
horizon `N τ ≤ T`. The constants and the threshold depend on `L`, `T`, `α`, `β₁`, `β₂`, `g` and
`c_G` only; for `G` of full rank, `g = ‖G‖` and `c_G = s_min(G)⁻²`.

## Main definitions

* `constRel`, `constRelB` — the reliability constants of Cases A and B below the mesh threshold.

## Main statements

* `constStab_nonneg`, `constStabB_nonneg` — signs of the stability constants.
* `GridTuple.effConst_mono`, `GridTuple.effConst_pos` — the efficiency constant is monotone in
  the horizon and positive.
* `HVecTuple.reliability_mesh`, `HVecTuple.reliabilityB_mesh` — Theorem 4.1(ii) below the mesh
  threshold, on the two branches.
* `HVecTuple.efficiency_horizon` — efficiency on a grid of horizon `N τ ≤ T`.
* `HVecTuple.reliability_mesh_of_rank`, `HVecTuple.reliabilityB_mesh_of_rank` — the two branches
  for `G` of full rank.
-/

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

/-! ### The constants -/

section Constants

/-- The reliability constant of Case A below the mesh threshold,
`C_rel(L, T, β) = 4 + 2 C_stab(L, T, β) (9 + 4L + 6LT)`. -/
noncomputable def constRel (L T β : ℝ) : ℝ :=
  4 + 2 * constStab L T β * (9 + 4 * L + 6 * L * T)

/-- The reliability constant of Case B below the mesh threshold,
`C_rel,B(L, T, a, b) = 4 + 2 C_stab,B(L, T, a, b) (9 + 4L + 6LT)`. -/
noncomputable def constRelB (L T a b : ℝ) : ℝ :=
  4 + 2 * constStabB L T a b * (9 + 4 * L + 6 * L * T)

variable {L T T' β a b : ℝ}

/-- The stability constant is nonnegative. -/
theorem constStab_nonneg (hL : 0 ≤ L) (hT : 0 ≤ T) (hβ : 0 < β) : 0 ≤ constStab L T β :=
  stabConst_nonneg zero_le_one hT hL (by norm_num) (stabε_pos hL hT hβ) stabKF_nonneg
    stabKB_nonneg hβ

/-- The stability constant on the `(α, β₂)`-branch is nonnegative. -/
theorem constStabB_nonneg (hL : 0 ≤ L) (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ constStabB L T a b :=
  stabConstB_nonneg zero_le_one hT hL (by norm_num) (stabεB_pos hL hT ha hb) stabKF_nonneg
    stabKB_nonneg ha hb

/-- The efficiency constant `C_eff(L, T)` is monotone in the horizon. -/
theorem GridTuple.effConst_mono (hL : 0 ≤ L) (hT : 0 ≤ T) (hTT : T ≤ T') :
    GridTuple.effConst L T ≤ GridTuple.effConst L T' := by
  have hT' : 0 ≤ T' := hT.trans hTT
  unfold GridTuple.effConst
  gcongr

/-- The efficiency constant is positive. -/
theorem GridTuple.effConst_pos (hL : 0 ≤ L) (hT : 0 ≤ T) : 0 < GridTuple.effConst L T := by
  unfold GridTuple.effConst
  positivity

/-- The factor `4 + 2 C (9 + 4L + 6LT)` is monotone in the horizon. -/
theorem relFactor_mono {C : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hTT : T ≤ T') :
    4 + 2 * C * (9 + 4 * L + 6 * L * T) ≤ 4 + 2 * C * (9 + 4 * L + 6 * L * T') := by
  gcongr

end Constants

/-! ### Theorem 4.1(ii) below the mesh threshold, and efficiency on a horizon -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  [NeZero N]

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {HB HJ : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
  [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ] {D : HGridDrivers μ N (WithLp 2 (HB × HJ))}
  {n m : ℕ} (Θ Θπ : HVecTuple D n m) (c : HVecCoeffData D n m) {G : Matrix (Fin m) (Fin n) ℝ}

/-- Reliability of the a posteriori estimator below the mesh threshold (Theorem 4.1(ii), Case A:
`n ≥ m`, `β₁ > 0`, `|v|² ≤ c_G |Gᵀv|²`): under the squared Lipschitz bounds with constant `L` of
the candidate and of the exact solution against the scheme-following tuple and the
`G`-monotonicity of the exact solution against it, on a grid of horizon `N τ ≤ T` and mesh
`τ ≤ τ_stab(L, T, β)`, `β = β₁ / (c_G (g² + 1))`, `g ≥ ‖G‖`, `Dπ ≤ C_rel(L, T, β) Eπ`. -/
theorem reliability_mesh (hΘπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L)
    (hLipC : Θ.LipschitzDiff (Θ.aux c) L) (hLipπ : Θπ.LipschitzDiff (Θ.aux c) L) {g : ℝ}
    (hg : ‖GX G‖ ≤ g) {cG : ℝ} (hcG : 0 < cG) (hA : VecTuple.RankA G cG) {α β₁ β₂ : ℝ}
    (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hmono : Θπ.MonotoneDiff (Θ.aux c) G α β₁ β₂)
    {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T) (hτ : D.τ ≤ meshStab L T (β₁ / (cG * (g ^ 2 + 1)))) :
    (Θ.apostOf Θπ).Dpi ≤ constRel L T (β₁ / (cG * (g ^ 2 + 1))) * (Θ.apostOf Θπ).Epi := by
  have hβ : 0 < β₁ / (cG * (g ^ 2 + 1)) := by positivity
  have hNτ : 0 ≤ (N : ℝ) * D.τ := by have := D.τ_nonneg; positivity
  have hC := constStab_nonneg hL (hNτ.trans hT) hβ
  have h := Θ.reliability_of_stability Θπ c hL hLipC hC
    (stability_mesh hΘπ (Θ.aux_isPerturbedScheme c) hL hLipπ hg hcG hA hα hβ₁ hβ₂ hmono hT hτ)
  exact h.trans (mul_le_mul_of_nonneg_right (relFactor_mono hC hL hT) (Θ.Epi_nonneg Θπ))

/-- Reliability of the a posteriori estimator below the mesh threshold (Theorem 4.1(ii), Case B:
`m ≥ n`, `α, β₂ > 0`, `|x|² ≤ c_G |Gx|²`): under the hypotheses of the first case, on a grid of
horizon `N τ ≤ T` and mesh `τ ≤ τ_stab(L, T, a, b)`, `a = c_G (g² + 1) α⁻¹`,
`b = c_G (g² + 1) β₂⁻¹`, `g ≥ ‖G‖`, `Dπ ≤ C_rel,B(L, T, a, b) Eπ`. -/
theorem reliabilityB_mesh (hΘπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L)
    (hLipC : Θ.LipschitzDiff (Θ.aux c) L) (hLipπ : Θπ.LipschitzDiff (Θ.aux c) L) {g : ℝ}
    (hg : ‖GX G‖ ≤ g) {cG : ℝ} (hcG : 0 < cG) (hB : VecTuple.RankB G cG) {α β₁ β₂ : ℝ}
    (hα : 0 < α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hmono : Θπ.MonotoneDiff (Θ.aux c) G α β₁ β₂)
    {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshStabB L T (cG * (g ^ 2 + 1) * α⁻¹) (cG * (g ^ 2 + 1) * β₂⁻¹)) :
    (Θ.apostOf Θπ).Dpi
      ≤ constRelB L T (cG * (g ^ 2 + 1) * α⁻¹) (cG * (g ^ 2 + 1) * β₂⁻¹)
        * (Θ.apostOf Θπ).Epi := by
  have ha : 0 ≤ cG * (g ^ 2 + 1) * α⁻¹ := by positivity
  have hb : 0 ≤ cG * (g ^ 2 + 1) * β₂⁻¹ := by positivity
  have hNτ : 0 ≤ (N : ℝ) * D.τ := by have := D.τ_nonneg; positivity
  have hC := constStabB_nonneg hL (hNτ.trans hT) ha hb
  have h := Θ.reliability_of_stability Θπ c hL hLipC hC
    (stabilityB_mesh hΘπ (Θ.aux_isPerturbedScheme c) hL hLipπ hg hcG hB hα hβ₁ hβ₂ hmono hT hτ)
  exact h.trans (mul_le_mul_of_nonneg_right (relFactor_mono hC hL hT) (Θ.Epi_nonneg Θπ))

/-- Efficiency on a grid of horizon `N τ ≤ T`: `Eπ ≤ C_eff(L, T) Dπ`. -/
theorem efficiency_horizon (hΘπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L)
    (hLip : Θ.LipschitzDiff Θπ L) {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T) :
    (Θ.apostOf Θπ).Epi ≤ GridTuple.effConst L T * (Θ.apostOf Θπ).Dpi := by
  have hNτ : 0 ≤ (N : ℝ) * D.τ := by have := D.τ_nonneg; positivity
  exact (Θ.efficiency Θπ hΘπ hL hLip).trans
    (mul_le_mul_of_nonneg_right (GridTuple.effConst_mono hL hNτ hT) (Θ.Dpi_nonneg Θπ))

/-! ### Full rank -/

/-- Theorem 4.1(ii), Case A, below the mesh threshold for `G` of full rank with `1 ≤ m ≤ n`: the
threshold and the constant depend on `L`, `T`, `β₁`, the operator norm `‖G‖` and
`c_G = s_min(G)⁻²` only. -/
theorem reliability_mesh_of_rank (hG : G.rank = min m n) (hmn : m ≤ n) (hm : m ≠ 0)
    (hn : n ≠ 0) (hΘπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L)
    (hLipC : Θ.LipschitzDiff (Θ.aux c) L) (hLipπ : Θπ.LipschitzDiff (Θ.aux c) L) {α β₁ β₂ : ℝ}
    (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hmono : Θπ.MonotoneDiff (Θ.aux c) G α β₁ β₂)
    {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshStab L T (β₁ / ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1)))) :
    (Θ.apostOf Θπ).Dpi
      ≤ constRel L T (β₁ / ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1))) * (Θ.apostOf Θπ).Epi :=
  Θ.reliability_mesh Θπ c hΘπ hL hLipC hLipπ le_rfl
    (inv_pos.mpr (pow_pos (sMin_pos G hG hn hm) 2)) (rankA_of_rank G hG hmn) hα hβ₁ hβ₂ hmono hT
    hτ

/-- Theorem 4.1(ii), Case B, below the mesh threshold for `G` of full rank with `1 ≤ n ≤ m`: the
threshold and the constant depend on `L`, `T`, `α`, `β₂`, the operator norm `‖G‖` and
`c_G = s_min(G)⁻²` only. -/
theorem reliabilityB_mesh_of_rank (hG : G.rank = min m n) (hnm : n ≤ m) (hm : m ≠ 0)
    (hn : n ≠ 0) (hΘπ : Θπ.IsScheme) {L : ℝ} (hL : 0 ≤ L)
    (hLipC : Θ.LipschitzDiff (Θ.aux c) L) (hLipπ : Θπ.LipschitzDiff (Θ.aux c) L) {α β₁ β₂ : ℝ}
    (hα : 0 < α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hmono : Θπ.MonotoneDiff (Θ.aux c) G α β₁ β₂)
    {T : ℝ} (hT : (N : ℝ) * D.τ ≤ T)
    (hτ : D.τ ≤ meshStabB L T ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * α⁻¹)
      ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * β₂⁻¹)) :
    (Θ.apostOf Θπ).Dpi
      ≤ constRelB L T ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * α⁻¹)
        ((sMin G ^ 2)⁻¹ * (‖GX G‖ ^ 2 + 1) * β₂⁻¹) * (Θ.apostOf Θπ).Epi :=
  Θ.reliabilityB_mesh Θπ c hΘπ hL hLipC hLipπ le_rfl
    (inv_pos.mpr (pow_pos (sMin_pos G hG hn hm) 2)) (rankB_of_rank G hG hnm) hα hβ₁ hβ₂ hmono
    hT hτ

end HVecTuple

end APosteriori.CoupledFBSDEJ
