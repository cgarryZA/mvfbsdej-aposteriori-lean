/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.PaperSpec.Setting
import APosteriori.Prop66
import APosteriori.ContError
import APosteriori.TimeModulusExamples
import APosteriori.PaperSpec.Sec4
import APosteriori.PaperSpec.Setting

/-!
# §6 of the a-posteriori paper: the continuous-time estimate

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. The constants of each
statement are quantified before the stochastic basis and the grid, as functions of the structural
data and of the moment bound of the continuous solution. Quantities in `[0, ∞]` express the positive
part by truncated subtraction.

## Main definitions

* `APosteriori.PaperSpec.lem_regvanish` — Lemma 6.3.
* `APosteriori.PaperSpec.rem_omega_holder`, `rem_omega_independent`, `rem_omega_not_implied` —
  Remark 6.5.
* `APosteriori.PaperSpec.prop_discerr` — Proposition 6.6.
* `APosteriori.PaperSpec.thm_cont` — Theorem 6.7.
* `APosteriori.PaperSpec.rem_cont_rate` — Remark 6.8.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Lemma 6.3: the modulus of every square-integrable solution tends to zero. -/
def lem_regvanish : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L : ℝ) (C : Coeffs ν n m d) (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    Tendsto (fun N : ℕ => reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) atTop (𝓝 0)

/-- Proposition 6.6: the discretisation error, including the exact grid martingale, is
bounded uniformly over all sufficiently fine grids and every exact discrete solution. -/
def prop_discerr : Prop :=
  ∃ τ₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ,
  ∃ K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ≥0∞ → ℝ≥0∞,
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    CoeffTimeRegular T C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    0 < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n)
      ∧ K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U) < ⊤ ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      T / N < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) →
    ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
    Θπ.IsScheme → Θπ.Follows C T →
    (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] fun ω => ξ₀ ω a) →
    ENNReal.ofReal (discErr (enlJoint 𝒢₀ D h𝒢₀) T X Y Z U Θπ)
      ≤ K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U)
        * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)

/-- Theorem 6.7: the two-sided continuous error bound and the vanishing remainder. -/
def thm_cont : Prop :=
  ∃ τ₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ,
  ∃ c K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ≥0∞ → ℝ≥0∞,
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    CoeffTimeRegular T C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    0 < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n)
      ∧ 0 < c L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U) ∧
    c L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U)
      ≤ K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U)
      ∧ K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U) < ⊤ ∧
    Tendsto (fun N : ℕ =>
        (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)) atTop (𝓝 0) ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
      T / N < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) →
    ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
    c L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U)
        * ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a)
      - K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U)
        * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)
      ≤ contErr T X Y Z U Θ
    ∧ contErr T X Y Z U Θ
      ≤ K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) (freezeMoment P ν T X Y Z U)
      * (ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a)
        + (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U))

/-- Remark 6.8: the `O(τ)` remainder, with `c` from Theorem 6.7 and a possibly larger `C`.
There are the constants `τ₀`, `c`, `K` of Theorem 6.7, functions of
`(L, T, ‖G‖, c_G, α, β₁, β₂)`, the rank case and the solution's moment, and a constant `K_rate`
that may also depend on the rate constants, such that for every model and solution as in
Theorem 6.7 the two-sided estimate of Theorem 6.7 holds with `τ₀, c, K`, and if moreover
`ω(τ) ≤ K_ω τ^{1/2}` and `Reg(τ) ≤ K_R τ` on all fine enough uniform grids, then on all fine
enough grids `(c Eπ − K_rate τ)₊ ≤ Dc ≤ K_rate (Eπ + τ)` with the same `c`. -/
def rem_cont_rate : Prop :=
  ∃ τ₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ,
  ∃ c K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ≥0∞ → ℝ≥0∞,
  ∃ Kr : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ≥0∞ → ℝ → ℝ → ℝ≥0∞,
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    CoeffTimeRegular T C →
    ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
    ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U →
    let t₀ := τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n)
    let mom := freezeMoment P ν T X Y Z U
    let cc := c L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) mom
    let KK := K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) mom
    (0 < t₀ ∧ 0 < cc ∧ cc ≤ KK ∧ KK < ⊤ ∧
      ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N < t₀ →
      ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      cc * ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a)
          - KK * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)
        ≤ contErr T X Y Z U Θ
      ∧ contErr T X Y Z U Θ ≤ KK * (ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a)
          + (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U))) ∧
    ∀ Kω KR : ℝ, 0 ≤ Kω → 0 ≤ KR →
    (∀ᶠ N : ℕ in atTop, timeModulus T C (T / N)
      ≤ ENNReal.ofReal (Kω * (T / N) ^ (1 / 2 : ℝ))) →
    (∀ᶠ N : ℕ in atTop, reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U ≤ ENNReal.ofReal (KR * (T / N))) →
    let KR' := Kr L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) mom Kω KR
    cc ≤ KR' ∧ KR' < ⊤ ∧
    ∀ᶠ N : ℕ in atTop, ∀ (_hN : NeZero N) (hτ : 0 < T / N),
    ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
    cc * ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a) - KR' * ENNReal.ofReal (T / N)
      ≤ contErr T X Y Z U Θ
    ∧ contErr T X Y Z U Θ ≤ KR'
      * (ENNReal.ofReal (Θ.Epi C T fun a ω => ξ₀ ω a) + ENNReal.ofReal (T / N))

/-- Remark 6.5: Hölder time regularity gives the exact maximum-of-four modulus bound,
its vanishing, and the half-order bound on meshes at most one. -/
def rem_omega_holder : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (T a Kb Kσ Kh Kf : ℝ)
    (C : Coeffs ν n m d), 0 < a → 0 ≤ Kb → 0 ≤ Kσ → 0 ≤ Kh → 0 ≤ Kf →
    GrowthHolder T a Kb C.b → GrowthHolder T a Kσ C.σ →
    GrowthHolder T a Kh C.h → GrowthHolder T a Kf C.f →
    CoeffTimeRegular T C ∧
    (∀ τ : ℝ, 0 ≤ τ → timeModulus T C τ
      ≤ ENNReal.ofReal (max (max Kb Kσ) (max Kh Kf) * τ ^ a)) ∧
    (1 / 2 ≤ a → ∀ τ ∈ Set.Icc (0 : ℝ) 1, timeModulus T C τ
      ≤ ENNReal.ofReal (max (max Kb Kσ) (max Kh Kf) * τ ^ (1 / 2 : ℝ)))

/-- Remark 6.5: time independence makes the time modulus identically zero. -/
def rem_omega_independent : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (n m d : ℕ) (T : ℝ) (C : Coeffs ν n m d),
    TimeIndependent T C → ∀ τ : ℝ, timeModulus T C τ = 0

/-- Remark 6.5: the standing assumptions do not imply time regularity. -/
def rem_omega_not_implied : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (_hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P), ∀ T : ℝ, 0 < T →
    ∃ (C : Coeffs ν 1 1 1) (L α β₁ β₂ : ℝ)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
      JointBorel T C ∧ Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ ∧
      Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C ∧
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T (1 : Matrix (Fin 1) (Fin 1) ℝ) α β₁ β₂ C ∧
      ¬ CoeffTimeRegular T C

end APosteriori.PaperSpec
