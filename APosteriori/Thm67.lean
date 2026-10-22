/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.ContError
import APosteriori.HVecDpiTriangle
import APosteriori.Lemma63

/-!
# Theorem 6.7: the continuous-time two-sided a-posteriori estimate

Let `Θ = (X, Y, Z, U)` be the solution of (1.1) in `𝒮` over the enlarged filtration, `Θ̂` a bare
candidate over the grid drivers `levyL2GridDriversEnl` with step `τ = T / N`, `Θπ` the exact
discrete solution with the initial datum `ξ₀` of `Θ`, and `Θ̌ = (X̌, Y̌, Ž, Ǔ, 0)` the grid
sampling of `Θ`. With `R(τ) = ω(τ)² + Reg(τ)`, the three comparisons

* `Dc(Θ̂) ≤ 3 Dπ(Θ̂, Θ̌) + 2 Reg(τ)` and `Dπ(Θ̂, Θ̌) ≤ 2 Dc(Θ̂)` (Definition 6.1 against the grid
  sampling),
* `Dπ(Θ̌, Θπ) ≤ K R(τ)` (Proposition 6.6 in the form of `Dpi_sampledCand_le`),
* `Dπ(Θ̂, Θπ) ≤ C_rel Eπ(Θ̂)` and `Eπ(Θ̂) ≤ C_eff Dπ(Θ̂, Θπ)` (Theorems 4.2 and 4.1),

joined by the triangle inequality `Dπ(Θ, Θ'') ≤ 2 Dπ(Θ, Θ') + 2 Dπ(Θ', Θ'')`, give

`Dc(Θ̂) ≤ 6 C_rel Eπ(Θ̂) + (6 K + 2) R(τ)`   and   `Eπ(Θ̂) ≤ C_eff (4 Dc(Θ̂) + 2 K R(τ))`,

so `(c Eπ(Θ̂) − C R(τ))₊ ≤ Dc(Θ̂) ≤ C (Eπ(Θ̂) + R(τ))` with `c = (4 C_eff)⁻¹` and
`C = max (6 C_rel) (6 K + 2)`, where `C_rel = constRelOfRank G (10 L²) T α β₁ β₂`,
`C_eff = effConst (10 L²) T` and `K = prop66Const G L T α β₁ β₂ M`, `M` the moment constant of the
solution. The constants do not depend on `N`, and under Assumption 6.4 and Lemma 6.3 the
remainder `C R(T / N)` tends to `0` as `N → ∞`.

## Main definitions

* `thm67Const` — the constant `C = max (6 C_rel) (6 K + 2)`.
* `thm67LowConst` — the constant `c = (4 C_eff)⁻¹`.

## Main statements

* `contErr_le_Epi` — the upper bound `Dc ≤ 6 C_rel Eπ + (6 K + 2) R(τ)`, under `NodeHyps`.
* `Epi_le_contErr` — the lower bound `Eπ ≤ C_eff (4 Dc + 2 K R(τ))`, under `NodeHyps`.
* `tendsto_remainder` — `C R(T / N) → 0` as `N → ∞`.
* `Spec.thm67` — Theorem 6.7 under the printed Assumptions 2.2–2.5 and 6.4, with the node
  conditions supplied by Remark 3.2.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec APosteriori.CoupledFBSDEJ LevyStochCalc
                LevyStochCalc.Driver
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

/-- The constant `C = max (6 C_rel) (6 K + 2)` of Theorem 6.7, with
`C_rel = constRelOfRank G (10 L²) T α β₁ β₂` and `K = prop66Const G L T α β₁ β₂ M`. -/
noncomputable def thm67Const {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)
    (M : ℝ≥0∞) : ℝ≥0∞ :=
  max (6 * ENNReal.ofReal (constRelOfRank G (10 * L ^ 2) T α β₁ β₂))
    (6 * prop66Const G L T α β₁ β₂ M + 2)

/-- The constant `c = (4 C_eff)⁻¹` of Theorem 6.7, with `C_eff = effConst (10 L²) T`. -/
noncomputable def thm67LowConst (L T : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * GridTuple.effConst (10 * L ^ 2) T)⁻¹

theorem thm67Const_lt_top {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L T α β₁ β₂ : ℝ)
    {M : ℝ≥0∞} (hM : M < ⊤) : thm67Const G L T α β₁ β₂ M < ⊤ :=
  max_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
      (prop66Const_lt_top G L T α β₁ β₂ hM), by norm_num⟩)

/-- For `L' ≥ 0` and `T ≥ 0`, `1 ≤ effConst L' T`. -/
theorem one_le_effConst {L' T : ℝ} (hL : 0 ≤ L') (hT : 0 ≤ T) : 1 ≤ GridTuple.effConst L' T := by
  have h1 : 0 ≤ (T + 1) * (2 * T + 1) * L' := by positivity
  have h2 : 0 ≤ 2 * T * (2 * T + 1) * L' := by positivity
  unfold GridTuple.effConst
  linarith

theorem thm67LowConst_pos (L : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 < thm67LowConst L T := by
  have h := one_le_effConst (L' := 10 * L ^ 2) (by positivity) hT
  exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith))

theorem thm67LowConst_le_thm67Const {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (L α β₁ β₂ : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (M : ℝ≥0∞) : thm67LowConst L T ≤ thm67Const G L T α β₁ β₂ M := by
  have h := one_le_effConst (L' := 10 * L ^ 2) (by positivity) hT
  have hc : thm67LowConst L T ≤ 1 := by
    rw [thm67LowConst, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by linarith))
  refine hc.trans ((?_ : (1 : ℝ≥0∞) ≤ 6 * prop66Const G L T α β₁ β₂ M + 2).trans
    (le_max_right _ _))
  exact (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans le_add_self

/-- `c · C_eff = 4⁻¹` for the constants of Theorem 6.7. -/
theorem thm67LowConst_mul_effConst (L : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    thm67LowConst L T * ENNReal.ofReal (GridTuple.effConst (10 * L ^ 2) T) = 4⁻¹ := by
  have h := one_le_effConst (L' := 10 * L ^ 2) (by positivity) hT
  rw [thm67LowConst, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)), mul_inv,
    mul_assoc, inv_mul_cancel₀ (by linarith), mul_one, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **The remainder of Theorem 6.7 vanishes**: under Assumption 6.4, if `Reg(T / N) → 0` then
`K (ω(T / N)² + Reg(T / N)) → 0` as `N → ∞` for every finite `K`. -/
theorem tendsto_remainder {d n m : ℕ} {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {C : Coeffs ν n m d} {T : ℝ}
    (hT : 0 < T) (h64 : CoeffTimeRegular T C)
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0)) {K : ℝ≥0∞} (hK : K < ⊤) :
    Tendsto (fun N : ℕ => K * (timeModulus T C (T / N) ^ 2 + r N)) atTop (𝓝 0) := by
  have hτ : Tendsto (fun N : ℕ => T / (N : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat T,
      (eventually_gt_atTop 0).mono fun N hN => div_pos hT (Nat.cast_pos.mpr hN)⟩
  have hω : Tendsto (fun N : ℕ => timeModulus T C (T / N) ^ 2) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_pow 2).tendsto 0).comp (h64.comp hτ)
    rw [zero_pow two_ne_zero] at this
    exact this
  have hsum := hω.add hr
  rw [add_zero] at hsum
  have := ENNReal.Tendsto.const_mul hsum (Or.inr hK.ne)
  rwa [mul_zero] at this

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L α β₁ β₂ : ℝ} {N : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N)
  (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0) (hc : Constants n m α β₁ β₂)
  (hN : NodeHyps (enlJoint 𝒢₀ D h𝒢₀) P T N G L α β₁ β₂ C) (hJ : JointBorel T C)
  (hLa : DiagonalLipschitzH (enlJoint 𝒢₀ D h𝒢₀) P T L C)
  (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)

include h hG hm hn hc hN hJ hLa hτs in
/-- **The upper bound of Theorem 6.7 under the node conditions**: for `T / N ≤ τ_stab`, an exact
discrete solution `Θπ` following `C` with the initial datum `ξ₀` of the solution, and every bare
candidate `Θ̂`, `Dc(Θ̂) ≤ 6 C_rel Eπ(Θ̂) + (6 K + 2) (ω(τ)² + Reg(τ))`, with
`C_rel = constRelOfRank G (10 L²) T α β₁ β₂` and `K = prop66Const G L T α β₁ β₂ M`. -/
theorem contErr_le_Epi [NeZero N]
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) :
    contErr T X Y Z U Θ
      ≤ 6 * ENNReal.ofReal (constRelOfRank G (10 * L ^ 2) T α β₁ β₂)
          * ENNReal.ofReal (Θ.Epi C T ξ₀)
        + (6 * prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U) + 2)
          * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) := by
  set Θc := sampledCand h hτ with hΘc
  set Cr := ENNReal.ofReal (constRelOfRank G (10 * L ^ 2) T α β₁ β₂) with hCr
  set K := prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U) with hK
  set Rg := reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U with hRg
  set R := timeModulus T C (T / N) ^ 2 + Rg with hR
  have h1 := contErr_le h hτ Θ
  have hrel : ENNReal.ofReal (Θ.Dpi Θπ.cand) ≤ Cr * ENNReal.ofReal (Θ.Epi C T ξ₀) := by
    rw [hCr, ← ENNReal.ofReal_mul' (HVecCand.Epi_nonneg _ _ _ _)]
    exact ENNReal.ofReal_le_ofReal (HVecCand.reliability_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀
      hτ hG hm hn hc hN hJ hτs hπs hπ hξ Θ)
  have hgap : ENNReal.ofReal (Θc.Dpi Θπ.cand) ≤ K * R :=
    Dpi_sampledCand_le h hτ hG hm hn hc hN hJ hLa hτs hπs hπ hξ
  have htri : ENNReal.ofReal (Θ.Dpi Θc)
      ≤ 2 * ENNReal.ofReal (Θ.Dpi Θπ.cand) + 2 * ENNReal.ofReal (Θc.Dpi Θπ.cand) := by
    have e := Θ.Dpi_le_two_mul Θπ.cand Θc
    rw [HVecCand.Dpi_comm Θπ.cand Θc] at e
    calc ENNReal.ofReal (Θ.Dpi Θc)
        ≤ ENNReal.ofReal (2 * Θ.Dpi Θπ.cand + 2 * Θc.Dpi Θπ.cand) := ENNReal.ofReal_le_ofReal e
      _ = _ := by
          rw [ENNReal.ofReal_add (by linarith [Θ.Dpi_nonneg Θπ.cand])
              (by linarith [Θc.Dpi_nonneg Θπ.cand]),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hRg : Rg ≤ R := le_add_self
  calc contErr T X Y Z U Θ ≤ 3 * ENNReal.ofReal (Θ.Dpi Θc) + 2 * Rg := h1
    _ ≤ 3 * (2 * (Cr * ENNReal.ofReal (Θ.Epi C T ξ₀)) + 2 * (K * R)) + 2 * R := by
        gcongr
        exact htri.trans (by gcongr)
    _ = 6 * Cr * ENNReal.ofReal (Θ.Epi C T ξ₀) + (6 * K + 2) * R := by ring

include h hN hJ in
/-- **The lower bound of Theorem 6.7 under the node conditions**: for `T / N ≤ τ_stab`, an exact
discrete solution `Θπ` following `C` with the initial datum `ξ₀` of the solution, and every bare
candidate `Θ̂`, `Eπ(Θ̂) ≤ C_eff (4 Dc(Θ̂) + 2 K (ω(τ)² + Reg(τ)))`, with
`C_eff = effConst (10 L²) T` and `K = prop66Const G L T α β₁ β₂ M`. -/
theorem Epi_le_contErr [NeZero N] (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : Constants n m α β₁ β₂) (hLa : DiagonalLipschitzH (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (hτs : T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂)
    {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m} (hπs : Θπ.IsScheme)
    (hπ : Θπ.Follows C T) (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a)
    (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) :
    ENNReal.ofReal (Θ.Epi C T ξ₀)
      ≤ ENNReal.ofReal (GridTuple.effConst (10 * L ^ 2) T)
        * (4 * contErr T X Y Z U Θ
          + 2 * prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
            * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)) := by
  set Θc := sampledCand h hτ with hΘc
  set K := prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U) with hK
  set R := timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U with hR
  have hT := (pos_of_div_pos_natCast hτ).le
  have hCe : 0 ≤ GridTuple.effConst (10 * L ^ 2) T :=
    zero_le_one.trans (one_le_effConst (by positivity) hT)
  have heff := HVecCand.efficiency_levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ hN.lipschitz
    hN.terminalLipschitz hJ hπs hπ hξ Θ
  have hgap : ENNReal.ofReal (Θc.Dpi Θπ.cand) ≤ K * R :=
    Dpi_sampledCand_le h hτ hG hm hn hc hN hJ hLa hτs hπs hπ hξ
  have hproj := Dpi_le_contErr h hτ Θ
  have htri : ENNReal.ofReal (Θ.Dpi Θπ.cand)
      ≤ 2 * ENNReal.ofReal (Θ.Dpi Θc) + 2 * ENNReal.ofReal (Θc.Dpi Θπ.cand) := by
    have e := Θ.Dpi_le_two_mul Θc Θπ.cand
    calc ENNReal.ofReal (Θ.Dpi Θπ.cand)
        ≤ ENNReal.ofReal (2 * Θ.Dpi Θc + 2 * Θc.Dpi Θπ.cand) := ENNReal.ofReal_le_ofReal e
      _ = _ := by
          rw [ENNReal.ofReal_add (by linarith [Θ.Dpi_nonneg Θc])
              (by linarith [Θc.Dpi_nonneg Θπ.cand]),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          norm_num
  calc ENNReal.ofReal (Θ.Epi C T ξ₀)
      ≤ ENNReal.ofReal (GridTuple.effConst (10 * L ^ 2) T * Θ.Dpi Θπ.cand) :=
        ENNReal.ofReal_le_ofReal heff
    _ = ENNReal.ofReal (GridTuple.effConst (10 * L ^ 2) T) * ENNReal.ofReal (Θ.Dpi Θπ.cand) :=
        ENNReal.ofReal_mul hCe
    _ ≤ ENNReal.ofReal (GridTuple.effConst (10 * L ^ 2) T)
          * (2 * (2 * contErr T X Y Z U Θ) + 2 * (K * R)) := by
        gcongr
        exact htri.trans (by gcongr)
    _ = _ := by ring

end APosteriori

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open APosteriori

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {T L α β₁ β₂ : ℝ} {N : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d} {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **Theorem 6.7 (continuous-time two-sided a-posteriori estimate) under the printed
assumptions.** Over the enlarged filtration `enlJoint 𝒢₀ D h𝒢₀` of a Lévy driver `D` and a
σ-algebra `𝒢₀` independent of it, with `n, m ≥ 1`, `N ≥ 1` steps of size `τ = T / N > 0`, let the
coefficients satisfy the joint Borel measurability of §2.3, Assumption 2.2 with the initial datum
`ξ₀`, Assumption 2.3 with the constant `L`, Assumption 2.4 (`G` of full rank), Assumption 2.5 with
`G, α, β₁, β₂` and Assumption 6.4, and let `(X, Y, Z, U)` be a solution of (1.1) in `𝒮` with initial
datum `ξ₀`. With `c = thm67LowConst L T`, `C = thm67Const G L T α β₁ β₂ M` (`M` the moment constant
of the solution) and `τ₀ = apostMesh G L T α β₁ β₂`: `0 < c ≤ C < ∞`, the remainder
`C (ω(T / N')² + Reg(T / N'))` tends to `0` as `N' → ∞`, and for `τ ≤ τ₀` every bare candidate
`Θ̂` over the grid drivers satisfies
`(c Eπ(Θ̂) − C (ω(τ)² + Reg(τ)))₊ ≤ Dc(Θ̂) ≤ C (Eπ(Θ̂) + ω(τ)² + Reg(τ))`,
with `Eπ` the estimator of Definition 3.9 at the initial datum `ξ₀` and `Dc` the true continuous
error of Definition 6.1. -/
theorem thm67 (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hm : m ≠ 0) (hn : n ≠ 0) [NeZero N]
    (hτ : 0 < T / N) (hJ : JointBorel T C) (h22 : Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (h64 : CoeffTimeRegular T C)
    (h : SolutionSEnl D h𝒢₀ hind₀ T C (fun i ω => ξ₀ ω i) X Y Z U γ)
    (hτs : T / N ≤ apostMesh G L T α β₁ β₂) :
    0 < thm67LowConst L T
      ∧ thm67LowConst L T ≤ thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
      ∧ thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U) < ⊤
      ∧ Tendsto (fun N' : ℕ => thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
          * (timeModulus T C (T / N') ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N' X Y Z U))
          atTop (𝓝 0)
      ∧ ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        thm67LowConst L T * ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i)
            - thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
              * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)
          ≤ contErr T X Y Z U Θ
        ∧ contErr T X Y Z U Θ
          ≤ thm67Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U)
            * (ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i)
              + (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)) := by
  have hN := nodeHyps_of_assumptions (pos_of_div_pos_natCast hτ) hJ h23 h25 h64 N
  have hLa := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  have hξ : ∀ a, MemLp (fun ω => ξ₀ ω a) 2 P := memLp_iff_forall_coord.mp h22.initial_memLp
  have hξm : ∀ a, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ 0] (fun ω => ξ₀ ω a) := fun a =>
    (stronglyMeasurable_iff_forall_coord.mp h22.initial_meas a).stronglyMeasurable
  obtain ⟨Θπ, hs, hf, h0, -, -⟩ := HVecTuple.wellPosed_two_sided_levyL2GridDriversEnl 𝒢₀ D h𝒢₀
    hind₀ hτ hG hm hn h25.constants hN hJ hτs hξ hξm
  have hτs' := hτs.trans apostMesh_le_meshOfRank
  have hξ' : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a := fun a =>
    Filter.EventuallyEq.of_eq (h0 a)
  have hT := pos_of_div_pos_natCast hτ
  set M := freezeMoment P ν T X Y Z U with hMdef
  have hM : M < ⊤ := freezeMoment_lt_top h
  set c := thm67LowConst L T with hc
  set Cc := thm67Const G L T α β₁ β₂ M with hCc
  set K := prop66Const G L T α β₁ β₂ M with hK
  set R := timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U with hR
  have hKC : K ≤ Cc := by
    refine le_trans ?_ (le_max_right _ _)
    calc K = 1 * K := (one_mul K).symm
      _ ≤ 6 * K := by gcongr; norm_num
      _ ≤ 6 * K + 2 := le_self_add
  refine ⟨thm67LowConst_pos L hT.le, thm67LowConst_le_thm67Const G L α β₁ β₂ hT.le M,
    thm67Const_lt_top G L T α β₁ β₂ hM,
    tendsto_remainder hT h64 (SolutionS.tendsto_reg h hT).1 (thm67Const_lt_top G L T α β₁ β₂ hM),
    fun Θ => ⟨?_, ?_⟩⟩
  · rw [tsub_le_iff_right]
    have hl := Epi_le_contErr h hτ hN hJ hG hm hn h25.constants hLa hτs' hs hf hξ' Θ
    have e4 : (4 : ℝ≥0∞)⁻¹ * 4 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    calc c * ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i)
        ≤ c * (ENNReal.ofReal (GridTuple.effConst (10 * L ^ 2) T)
          * (4 * contErr T X Y Z U Θ + 2 * K * R)) := by gcongr
      _ = 4⁻¹ * (4 * contErr T X Y Z U Θ + 2 * K * R) := by
          rw [← mul_assoc, hc, thm67LowConst_mul_effConst L hT.le]
      _ = contErr T X Y Z U Θ + 4⁻¹ * (2 * (K * R)) := by
          rw [mul_add, ← mul_assoc, e4, one_mul, mul_assoc 2 K R]
      _ ≤ contErr T X Y Z U Θ + 4⁻¹ * (4 * (K * R)) := by
          gcongr
          norm_num
      _ = contErr T X Y Z U Θ + K * R := by rw [← mul_assoc, e4, one_mul]
      _ ≤ contErr T X Y Z U Θ + Cc * R := by gcongr
  · have hu := contErr_le_Epi h hτ hG hm hn h25.constants hN hJ hLa hτs' hs hf hξ' Θ
    calc contErr T X Y Z U Θ
        ≤ 6 * ENNReal.ofReal (constRelOfRank G (10 * L ^ 2) T α β₁ β₂)
            * ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i) + (6 * K + 2) * R := hu
      _ ≤ Cc * ENNReal.ofReal (Θ.Epi C T fun i ω => ξ₀ ω i) + Cc * R := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = _ := (mul_add _ _ _).symm

end APosteriori.Spec
