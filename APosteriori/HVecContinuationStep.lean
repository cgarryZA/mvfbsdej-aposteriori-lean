/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecEnlTheorems

/-!
# The continuation step with a mesh-independent step size

Let `C` be coefficients on the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)` satisfying the node
conditions `NodeHyps` with constants `L` and `G, α, β₁, β₂` and the joint Borel measurability
the joint Borel measurability of §2.2, with `G` of full rank, `m, n ≥ 1` and the constants
satisfying the rank clauses of Assumption 2.5, and let `E_λ` be the scheme of
`C_λ = (1 − λ) C_lin + λ C`, `C_lin = (−β₁ Gᵀ y, −β₁ Gᵀ z, −β₁ Gᵀ u, β₂ G x, G x)`, on a grid of
horizon `N τ ≤ T` and mesh `τ ≤ τ⋆ = wpMesh G L T α β₁ β₂`.

By step (i) of Appendix A.3 and Proposition 3.5 every level `E_λ`, `λ ∈ [0, 1]`, is stable between
sources with the constant `C_s = wpConst G L T α β₁ β₂`, so its solution map is Lipschitz from the
perturbation norm to the norm of `𝒮_π` with the constant `K⋆ = C_s^{1/2}`; the source read from
`C − C_lin` along a tuple is Lipschitz from the norm of `𝒮_π` to the perturbation norm with the
constant `L_hom = homLip(L_lin, L, T)^{1/2}`, `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)`. The continuation
step size (Lemma A.1) is

`c⋆ = ½ (K⋆ L_hom)⁻¹ ∈ (0, ∞]`,

with `c⋆ = ∞` when `K⋆ L_hom = 0`: if `E_λ₀` is solvable for every square-integrable adapted
source and every square-integrable `ℱ₀`-measurable datum, then so is `E_{λ₀+c}` for every
`c ∈ (0, min(c⋆, 1 − λ₀)]`, and `E_{λ₀+c}` is stable between sources with the constant `C_s`, so
its solution for a given source and datum is unique up to almost everywhere agreement. The step
size `c⋆` depends on `G, L, T, α, β₁, β₂` only; it does not depend on `λ₀`, on the mesh `τ` or on
the number of steps `N`.

## Main definitions

* `linLip` — the Lipschitz constant `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` of the linear generator.
* `contStep` — the continuation step size `c⋆ = ½ (K⋆ L_hom)⁻¹ ∈ (0, ∞]`.

## Main statements

* `HVecTuple.continuation_step_of_nodeHyps` — Lemma A.1 with the step size `c⋆`.
* `HVecTuple.continuation_step_levyL2GridDriversEnl` — Lemma A.1 at the grid drivers of the
  enlarged filtration with step `T / N`.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.Law
    APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
            MVFBSDEJ.WellPosedness.Enlarged APosteriori
open scoped ENNReal

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

section Step

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)

/-- The Lipschitz constant `L_lin = max(β₁ ‖G‖, β₂ ‖G‖, ‖G‖)` of the linear generator at the
nodes and in the terminal bound of Assumption 2.3. -/
noncomputable def linLip : ℝ := max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖

/-- **The continuation step size** `c⋆ = ½ (K⋆ L_hom)⁻¹ ∈ (0, ∞]`, with `K⋆² = C_s` the constant of
Proposition 3.5 along the homotopy and `L_hom² = homLip(L_lin, L, T)`; `c⋆ = ∞` when
`K⋆ L_hom = 0`. -/
noncomputable def contStep : ℝ≥0∞ :=
  (2 * ENNReal.ofReal (Real.sqrt (wpConst G L T α β₁ β₂ * homLip (linLip G β₁ β₂) L T)))⁻¹

variable {G L T α β₁ β₂}

/-- A step `c ≥ 0` with `c ≤ ½ A^{-1/2}`, `A ≥ 0` (`c⋆ = ∞` when `A = 0`), satisfies
`c² A < 1`. -/
theorem sq_mul_lt_one_of_le_inv {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (h : ENNReal.ofReal c ≤ (2 * ENNReal.ofReal (Real.sqrt A))⁻¹) : c ^ 2 * A < 1 := by
  rcases hA.lt_or_eq with hA | hA
  · have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have e : (2 * ENNReal.ofReal (Real.sqrt A))⁻¹ = ENNReal.ofReal (2 * Real.sqrt A)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat]
    rw [e, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    have h2 : c * (2 * Real.sqrt A) ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt A)
      rwa [inv_mul_cancel₀ (by positivity)] at h3
    have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
    nlinarith [mul_nonneg hc hs.le]
  · rw [← hA, mul_zero]
    exact one_pos

end Step

/-! ### Lemma A.1 -/

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))} {T L : ℝ}
  {ℱ : Filtration ℝ mΩ} {G : Matrix (Fin m) (Fin n) ℝ} {α β₁ β₂ : ℝ} {C : Coeffs ν n m d}

/-- **The continuation step** (Lemma A.1): under `NodeHyps` with constants `L` and `G, α, β₁, β₂`
and the joint Borel measurability of §2.2, for `G` of full rank, `m, n ≥ 1`, and constants
satisfying the rank clauses of Assumption 2.5, on a grid of horizon `N τ ≤ T` and mesh `τ ≤ τ⋆`, if
the scheme of `C_λ₀ = (1 − λ₀) C_lin + λ₀ C`, `λ₀ ∈ [0, 1]`, is solvable for every square-integrable
adapted source and every square-integrable `ℱ₀`-measurable datum, then for every
`c ∈ (0, min(c⋆, 1 − λ₀)]` the scheme of `C_{λ₀+c}` is solvable for every such source and datum
and stable between sources with the constant `C_s = wpConst G L T α β₁ β₂`. -/
theorem continuation_step_of_nodeHyps (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T)
    (hNT : (N : ℝ) * D.τ ≤ T) (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C) (hJ : JointBorel T C)
    (hτ : D.τ ≤ wpMesh G L T α β₁ β₂) {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hWP : WellPosedFor D ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 - l) (hcs : ENNReal.ofReal c ≤ contStep G L T α β₁ β₂) :
    WellPosedFor D ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C (l + c)) T
      ∧ StableLevel D ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C (l + c)) T
        (wpConst G L T α β₁ β₂) := by
  have hC₀ := nodeLipschitz_linearGenerator (ℱ := ℱ) (P := μ) (T := T) (N := N) (ν := ν)
    (d := d) G hc.β₁_nonneg hc.β₂_nonneg
  have hC₁ := hN.nodeLipschitz hJ
  have hCs := wpConst_nonneg (L := L) hG hm hn hT hc
  have hA := mul_nonneg hCs (homLip_nonneg (linLip G β₁ β₂) L T)
  have hsmall := sq_mul_lt_one_of_le_inv hA hc0.le hcs
  exact ⟨continuation_step hT hD hNT _ C hC₀ hC₁ l c hCs hWP
      (stableLevel_interp hG hm hn hc hT hD hNT hN hJ hτ hl hl1) hsmall,
    stableLevel_interp hG hm hn hc hT hD hNT hN hJ hτ (by linarith) (by linarith)⟩

end HVecTuple

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν)
  (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {T : ℝ} {N : ℕ} [NeZero N]
  (hτ : 0 < T / N) {n m : ℕ} {C : Coeffs ν n m d} {L : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {α β₁ β₂ : ℝ}

/-- **The continuation step (Lemma A.1) over the enlarged filtration**: at the grid drivers with
step `T / N`, under `NodeHyps` on the enlarged filtration and the joint Borel measurability of §2.2,
for `G` of full rank, `m, n ≥ 1`, constants satisfying the rank clauses of Assumption 2.5 and
`T / N ≤ τ⋆`, if the scheme of `C_λ₀`, `λ₀ ∈ [0, 1]`, is solvable for every square-integrable
adapted source and every square-integrable `ℱ₀`-measurable datum, then for every
`c ∈ (0, min(c⋆, 1 − λ₀)]` the scheme of `C_{λ₀+c}` is solvable for every such source and datum and
stable between sources with the constant `C_s = wpConst G L T α β₁ β₂`. -/
theorem continuation_step_levyL2GridDriversEnl (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hN : NodeHyps (enlJoint 𝒢₀ D h𝒢₀) P T N G L α β₁ β₂ C)
    (hJ : JointBorel T C) (hτs : T / N ≤ wpMesh G L T α β₁ β₂) {l : ℝ} (hl : 0 ≤ l)
    (hl1 : l ≤ 1)
    (hWP : WellPosedFor (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
      ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C l) T) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 - l) (hcs : ENNReal.ofReal c ≤ contStep G L T α β₁ β₂) :
    WellPosedFor (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
        ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C (l + c)) T
      ∧ StableLevel (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N)
        ((linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C (l + c)) T
        (wpConst G L T α β₁ β₂) :=
  continuation_step_of_nodeHyps hG hm hn hc (pos_of_div_pos_natCast hτ).le
    (levyL2GridDriversEnl_leFiltration 𝒢₀ D h𝒢₀ hind₀ hτ)
    (natCast_mul_levyL2GridDriversEnl_τ 𝒢₀ D h𝒢₀ hind₀ hτ).le hN hJ hτs hl hl1 hWP hc0 hc1 hcs

end HVecTuple

end APosteriori.CoupledFBSDEJ
