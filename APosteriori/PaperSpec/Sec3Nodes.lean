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
# Remark 3.2 of the a-posteriori paper: nodewise representatives

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`.

## Main definitions

* `APosteriori.PaperSpec.rem_nodewise_regular` — Remark 3.2(i).
* `APosteriori.PaperSpec.rem_nodewise_redefine` — Remark 3.2(ii).
* `APosteriori.PaperSpec.rem_nodewise_linear` — the linear replacement.
* `APosteriori.PaperSpec.rem_nodewise_counterexample`, `rem_nodewise_counterexample_model` — the
  `y|y|` perturbation at `T/2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori MVFBSDEJ.PaperSpec APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Remark 3.2(i): time regularity extends the structural inequalities to every t < T. -/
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

/-- Remark 3.2(ii): a single null-set redefinition serves all grids and leaves the
continuous equation unchanged. The printed enlarged Lipschitz constant is retained. -/
def rem_nodewise_redefine : Prop :=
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
    ∃ S : Set ℝ, MeasurableSet S ∧ volume S = 0 ∧
      AgreeOff S C (redefineOn C S G β₁ β₂) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        LipInteriorAt (enlJoint 𝒢₀ D h𝒢₀) P t (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)))
          (redefineOn C S G β₁ β₂) ∧
        Mono27At (enlJoint 𝒢₀ D h𝒢₀) P t G β₁ β₂ (redefineOn C S G β₁ β₂)) ∧
      (∀ N : ℕ, Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G
        (max L (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))) β₁ β₂ (redefineOn C S G β₁ β₂)) ∧
      ∀ (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
        (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ),
        ContinuousSolution D h𝒢₀ hind₀ T C ξ₀ X Y Z U ↔
        ContinuousSolution D h𝒢₀ hind₀ T (redefineOn C S G β₁ β₂) ξ₀ X Y Z U

/-- Remark 3.2: the linear replacement has the printed Lipschitz constant and exact
interior pairing, pointwise at every tuple and pair of laws. -/
def rem_nodewise_linear : Prop :=
  ∀ {E : Type v} [MeasurableSpace E] (ν : Measure E) (n m d : ℕ)
    (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ t : ℝ), 0 ≤ β₁ → 0 ≤ β₂ →
    ∀ (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)),
    let C : Coeffs ν n m d := linearGenerator G β₁ β₂
    (‖C.b t θ μ - C.b t θ' μ'‖ + ‖C.σ t θ μ - C.σ t θ' μ'‖ +
      ‖C.h t θ μ - C.h t θ' μ'‖ + ‖C.f t θ μ - C.f t θ' μ'‖ ≤
      max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖) *
        (‖θ.1 - θ'.1‖ + ‖θ.2.1 - θ'.2.1‖ + ‖θ.2.2.1 - θ'.2.2.1‖ + ‖θ.2.2.2 - θ'.2.2.2‖)) ∧
    pairing27 G C t θ θ' μ μ' =
      -β₁ * (‖GX Gᵀ (θ.2.1 - θ'.2.1)‖ ^ 2 + ‖GZ Gᵀ (θ.2.2.1 - θ'.2.2.1)‖ ^ 2 +
        ‖GU Gᵀ ν (θ.2.2.2 - θ'.2.2.2)‖ ^ 2) - β₂ * ‖GX G (θ.1 - θ'.1)‖ ^ 2

/-- Remark 3.2, the `y|y|` perturbation at `T/2` ("Take the linear benchmark of Section 8.1.1
with `m = n = d = 1` and `G = 1`, which satisfies the conditions at every `t`, and replace `b` at
the single time `T/2` by `b(T/2, θ, μ) + y|y|`. As `{T/2}` is Lebesgue-null, the continuous-time
model and its constants are unchanged. For every even `N`, however, `T/2` is the node `t_{N/2}`,
and there the interior conditions fail for every choice of constants"). Over a filtered
probability space, for a horizon `T > 0`, take the linear benchmark `C₀` with `m = n = d = 1`,
`G = 1`, couplings `ā, c̄, Ḡ` and parameters `β₁, β₂` under the hypotheses of Remark D.2
(`β₁ > 0`, `β₂, Ḡ ≥ 0`, `ā²/4 < (β₂ + c̄) β₁`), any diffusion and jump floors `σ₀, h₀` and any
initial datum `ξ₀ ∈ L²(Ω, ℱ₀)` (the reported benchmark: `ā = c̄ = Ḡ = 0.2`, `β₁ = β₂ = 1`,
`σ₀ = h₀ = 0.5`, `X₀ ∼ N(0, 1)`), and let `C` be `C₀` with `y |y|` added to the drift at `T/2`.
Then for some constants `L, α, β₁', β₂'`, `C₀` satisfies the joint Borel measurability of §2.3,
Assumptions 2.2, 2.3 with `L`, 2.5 with `G = 1, α, β₁', β₂'` and Convention 3.1 on every grid, and
`C` satisfies Assumptions 2.3 and 2.5 with the same constants; `C` satisfies the joint Borel
measurability of §2.3 and Assumption 2.2, and Assumptions 2.3 and 2.5 hold for `C` with given
constants exactly when they hold for `C₀`; and for every `k ≥ 1`, at the node `t_k = T/2` of the
grid with `2k` steps, the interior bound of Assumption 2.3 fails for `C` with every constant `L'`,
and the interior inequality of Assumption 2.5 with `G = 1` fails for all `β₁', β₂' ≥ 0`. -/
def rem_nodewise_counterexample : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (T abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    0 < T → 0 < β₁ → 0 ≤ β₂ → 0 ≤ Gbar → abar ^ 2 / 4 < (β₂ + cbar) * β₁ →
    StronglyMeasurable[ℱ 0] ξ₀ → MemLp ξ₀ 2 P →
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C₀ := benchCoeffs ν I abar cbar Gbar β₁ β₂ σ₀ h₀
    let C := benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀
    (∃ L α b₁ b₂ : ℝ,
      (JointBorel T C₀ ∧ Assumption22 ℱ P T C₀ ξ₀ ∧ Assumption23 ℱ P T L C₀
        ∧ Assumption25 ℱ P T I α b₁ b₂ C₀ ∧ ∀ N, Convention31 ℱ P T N I L b₁ b₂ C₀)
      ∧ Assumption23 ℱ P T L C ∧ Assumption25 ℱ P T I α b₁ b₂ C)
    ∧ JointBorel T C ∧ Assumption22 ℱ P T C ξ₀
    ∧ (∀ L : ℝ, Assumption23 ℱ P T L C ↔ Assumption23 ℱ P T L C₀)
    ∧ (∀ (G : Matrix (Fin 1) (Fin 1) ℝ) (α b₁ b₂ : ℝ),
      Assumption25 ℱ P T G α b₁ b₂ C ↔ Assumption25 ℱ P T G α b₁ b₂ C₀)
    ∧ ∀ k : ℕ, 0 < k →
      (∀ L' : ℝ, ¬ LipInteriorAt ℱ P (gridPt T (2 * k) k) L' C) ∧
      ∀ b₁ b₂ : ℝ, 0 ≤ b₁ → 0 ≤ b₂ → ¬ Mono27At ℱ P (gridPt T (2 * k) k) I b₁ b₂ C

/-- Remark 3.2, the `y|y|` perturbation at `T/2`: "As `{T/2}` is Lebesgue-null, the
continuous-time model … unchanged". On the enlarged basis of every Lévy driver with `d = 1`, for
a horizon `T > 0` and the linear benchmark `C₀` of `rem_nodewise_counterexample` (`m = n = 1`,
`G = 1`, couplings `ā, c̄, Ḡ`, parameters `β₁, β₂` under the hypotheses of Remark D.2, any floors
`σ₀, h₀`), the perturbed coefficients `C` and `C₀` have the same solutions of (1.1) in `𝒮` from
every initial datum. -/
def rem_nodewise_counterexample_model : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P)
    (T abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) (ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)),
    0 < T → 0 < β₁ → 0 ≤ β₂ → 0 ≤ Gbar → abar ^ 2 / 4 < (β₂ + cbar) * β₁ →
    ∀ (X : Fin 1 → ℝ → Ω → ℝ) (Y : Fin 1 → ℝ → Ω → ℝ)
      (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ) (U : Fin 1 → ℝ → Ω → E → ℝ),
      ContinuousSolution D h𝒢₀ hind₀ T (benchYAbsYCoeffs T abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀
          X Y Z U ↔
        ContinuousSolution D h𝒢₀ hind₀ T
          (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀) ξ₀ X Y Z U

end APosteriori.PaperSpec
