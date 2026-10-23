/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.PaperSpec.Setting
import APosteriori.Spec.Remark32
import APosteriori.RedefineInvariant
import APosteriori.Spec.Rem32YAbsY
import APosteriori.PaperSpec.Sec4
import APosteriori.PaperSpec.Setting

/-!
# Convention 3.1 and Remark 3.2 of the a-posteriori paper: nodewise representatives

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`.

## Main definitions

* `APosteriori.PaperSpec.rem_nodewise_regular` — Remark 3.2, under Assumption 5.4.
* `APosteriori.PaperSpec.rem_nodewise_redefine_exceptional` — Remark 3.2, the representatives
  fixed on any exceptional null set satisfy Convention 3.1 with `L̂`.
* `APosteriori.PaperSpec.rem_nodewise_redefined_hypotheses` — Remark 3.2, the redefined
  coefficients satisfy the joint Borel measurability of §2.2 and Assumptions 2.2–2.5 with `L̂`.
* `APosteriori.PaperSpec.rem_nodewise_linear_Lhat` — the linear representatives.
* `APosteriori.PaperSpec.rem_nodewise_choices_model` — the modification on a null set of times
  leaves the continuous-time model unchanged.
* `APosteriori.PaperSpec.conv_nodewise_not_implied` — Convention 3.1, the `dt`-a.e. conditions do
  not give the conditions at the nodes.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Remark 3.2, first paragraph: time regularity extends the structural inequalities to every
`t < T` ("Under Assumption 5.4, continuity in the growth-weighted norm … extends the structural
inequalities to every `t < T` … Convention 3.1 then holds at every coefficient evaluation time
`tᵢ < T`"). On the enlarged basis, for `n, m ≥ 1` and `T > 0`, if the coefficients with initial
datum `ξ₀` satisfy the joint Borel measurability of §2.2, Assumptions 2.2–2.5 with constants
`L, α, β₁, β₂` and coupling matrix `G`, and the time regularity of Assumption 5.4, then the
interior conditions of Assumptions 2.3 and 2.5 hold with `L, G, β₁, β₂` at every `t ∈ [0, T)`, and
Convention 3.1 holds on every grid with the same constants. -/
def rem_nodewise_regular : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (_hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    CoeffTimeRegular T C →
    (∀ t ∈ Set.Ico (0 : ℝ) T,
      LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t L C ∧
      Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ C) ∧
    ∀ N : ℕ, Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C

/-- Remark 3.2, the representatives fixed on the exceptional null set: on the enlarged basis, for
`n, m ≥ 1`, `T > 0` and coefficients satisfying the joint Borel measurability of §2.2 and
Assumptions 2.2–2.5 with `L, G, α, β₁, β₂`, there is a measurable Lebesgue-null set `S ⊆ [0, T]`
off which the coefficients satisfy the interior conditions of Assumptions 2.3 and 2.5, with these
constants, at every `t ∈ [0, T]`; and for every such set `S`, the coefficients equal to
`(−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx)` on `S` and to the given ones off it satisfy Convention 3.1 on
every grid with `L̂ = max(L, β₁‖G‖, β₂‖G‖)` and `G, β₁, β₂`. -/
def rem_nodewise_redefine_exceptional : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (_hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    (∃ S : Set ℝ, S ⊆ Set.Icc 0 T ∧ MeasurableSet S ∧ volume S = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, t ∉ S →
        LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t L C ∧
        Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ C) ∧
    ∀ S : Set ℝ, S ⊆ Set.Icc 0 T → MeasurableSet S → volume S = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, t ∉ S →
        LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t L C ∧
        Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ C) →
      ∀ N : ℕ, Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G
        (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))) β₁ β₂ (redefineOn C S G β₁ β₂)

/-- Remark 3.2, "The discrete constants and mesh restrictions then use `L̂` in place of `L`": on the
enlarged basis, for `n, m ≥ 1`, `T > 0`, coefficients satisfying the joint Borel measurability of
§2.2 and Assumptions 2.2–2.5 with `ξ₀, L, G, α, β₁, β₂`, and every measurable Lebesgue-null set
`S ⊆ [0, T]`, the coefficients equal to `(−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx)` on `S` and to the given
ones off it satisfy the joint Borel measurability of §2.2, Assumption 2.2 with `ξ₀`, Assumption 2.3
with `L̂ = max(L, β₁‖G‖, β₂‖G‖)` and Assumption 2.5 with `G, α, β₁, β₂`. With the rank condition on
`G` and Convention 3.1 on every grid with `G, L̂, β₁, β₂`, which
`rem_nodewise_redefine_exceptional` gives when the given coefficients satisfy the interior
conditions off `S`, these are the hypotheses of Proposition 3.5 and Theorems 3.6 and 4.1 with `L̂`
in place of `L`. -/
def rem_nodewise_redefined_hypotheses : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (_hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (L α β₁ β₂ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (C : Coeffs ν n m d)
      (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)),
    JointBorel T C → Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T C ξ₀ →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C → G.rank = min m n →
    Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C →
    ∀ S : Set ℝ, S ⊆ Set.Icc 0 T → MeasurableSet S → volume S = 0 →
      JointBorel T (redefineOn C S G β₁ β₂) ∧
      Assumption22 (enlJoint 𝒢₀ D h𝒢₀) P T (redefineOn C S G β₁ β₂) ξ₀ ∧
      Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)))
        (redefineOn C S G β₁ β₂) ∧
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ (redefineOn C S G β₁ β₂)

/-- Remark 3.2, the linear representatives `(b, σ, h, f) = (−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx)`: for
`β₁, β₂ ≥ 0` and every `L`, at every time, tuple and pair of laws, their differences are bounded
by `L̂ = max(L, β₁‖G‖, β₂‖G‖)` times `|δx| + |δy| + |δz| + ‖δu‖`, and the integrand of the interior
inequality of Assumption 2.5 equals `−β₁(|Gᵀδy|² + |Gᵀδz|² + ‖Gᵀδu‖²) − β₂|Gδx|²`. -/
def rem_nodewise_linear_Lhat : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) (n m d : ℕ)
    (G : Matrix (Fin m) (Fin n) ℝ) (L β₁ β₂ t : ℝ), 0 ≤ β₁ → 0 ≤ β₂ →
    ∀ (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)),
    let C : Coeffs ν n m d := linearGenerator G β₁ β₂
    (‖C.b t θ μ - C.b t θ' μ'‖ + ‖C.σ t θ μ - C.σ t θ' μ'‖ +
      ‖C.h t θ μ - C.h t θ' μ'‖ + ‖C.f t θ μ - C.f t θ' μ'‖ ≤
      max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) *
        (‖θ.1 - θ'.1‖ + ‖θ.2.1 - θ'.2.1‖ + ‖θ.2.2.1 - θ'.2.2.1‖ + ‖θ.2.2.2 - θ'.2.2.2‖)) ∧
    pairing27 G C t θ θ' μ μ' =
      -β₁ * (‖GX Gᵀ (θ.2.1 - θ'.2.1)‖ ^ 2 + ‖GZ Gᵀ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2 +
        ‖GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2)‖ ^ 2) - β₂ * ‖GX G (θ.1 - θ'.1)‖ ^ 2

/-- Remark 3.2, "This modification leaves the continuous model unchanged": on the enlarged basis,
for `T > 0`, let `C` satisfy the joint Borel measurability of §2.2, the origin values of Assumption
2.2 and Assumption 2.3 with some `L`, and let `C'` be jointly Borel and agree with `C` at every time
off a Lebesgue-null set `S`, with the same terminal function. Then `C` and `C'` have the same
solutions of (1.1) in `𝒮` from every initial datum. -/
def rem_nodewise_choices_model : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    ∀ T : ℝ, 0 < T →
    ∀ (L : ℝ) (C C' : Coeffs ν n m d) (S : Set ℝ), volume S = 0 → AgreeOff S C C' →
    JointBorel T C → JointBorel T C' → OriginValues T C →
    Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C →
    ∀ (ξ₀ : Ω → EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
      (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U ↔
        ContinuousSolution D h𝒢₀ hind₀ T C' ξ₀ X Y Z U

/-- Convention 3.1, "This is needed because the corresponding assumptions hold only `dt`-a.e.": the
`dt`-a.e. conditions of Assumptions 2.3 and 2.5 do not give the corresponding conditions at the
grid nodes. Over every filtered probability space and σ-finite, countably generated mark space,
for every `d` and `T > 0`, there are coefficients with `n = m = 1` satisfying the joint Borel
measurability of §2.2, Assumption 2.2 for every `ξ₀ ∈ L²(Ω, ℱ₀)`, Assumption 2.3 with `L`, the
rank condition and Assumption 2.5 with `G, α, β₁, β₂`, and a grid on which Convention 3.1 fails for
every coupling matrix and all constants. -/
def conv_nodewise_not_implied : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] (d : ℕ) (T : ℝ),
    0 < T →
    ∃ (C : Coeffs ν 1 1 d) (G : Matrix (Fin 1) (Fin 1) ℝ) (L α β₁ β₂ : ℝ) (N : ℕ),
      JointBorel T C ∧ (∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin 1), StronglyMeasurable[ℱ 0] ξ₀ →
        MemLp ξ₀ 2 P → Assumption22 ℱ P T C ξ₀) ∧ Assumption23 ℱ P T L C ∧
      G.rank = min 1 1 ∧ Assumption25 ℱ P T G α β₁ β₂ C ∧
      ∀ (G' : Matrix (Fin 1) (Fin 1) ℝ) (L' β₁' β₂' : ℝ), ¬ Convention31 ℱ P T N G' L' β₁' β₂' C

end APosteriori.PaperSpec
