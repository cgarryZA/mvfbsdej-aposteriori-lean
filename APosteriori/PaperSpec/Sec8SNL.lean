/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkSNL
import APosteriori.HVecStatPlugIn

/-!
# §6.2.5 of the a-posteriori paper: the state-nonlinear benchmark

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. The benchmark is

`b(y) = −tanh y`, `σ = σ₀`, `h = h₀`, `f(x) = g(x) = x + ½ tanh x`,

with `σ₀ = h₀ = ½`, `ν(E) = 1`, `T = 1`, `X₀ ∼ N(0, 1)` and `N = 40` (`snlCoeffs ν σ₀ h₀`, over
any finite mark measure, the jump coefficient being the constant `h₀` on the marks).

## Main definitions

* `APosteriori.PaperSpec.sec8_snl_admiss` — (A4) with `G = 1`, `β₁ = 0`, `β₂ = 1`, `α = 1`, with
  the two printed pointwise inequalities, and the hypotheses (A1)–(A3), Convention 3.1 and (A6)
  under which the paper applies its theorems to the benchmark.
* `APosteriori.PaperSpec.sec8_snl_plugin` — for law-independent coefficients `Eπ^plug = Eπ`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec APosteriori APosteriori.Spec APosteriori.CoupledFBSDEJ
        MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §6.2.5, the monotonicity of the state-nonlinear benchmark ("Since `tanh` is increasing,
`δb δY − δf δX ≤ −|δX|²`, `δg δX ≥ |δX|²`, so Assumption (A4) holds with `G = 1`, `β₁ = 0`,
`β₂ = 1`, `α = 1`"), with the hypotheses under which the paper applies Theorem 4.1 to the
benchmark. Over every filtered probability space and finite mark measure, for `T > 0`, every
`σ₀, h₀` and `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`: the two printed inequalities hold at all points,
`(−tanh y + tanh y')(y − y') − (f(x) − f(x'))(x − x') ≤ −|x − x'|²` and
`(g(x) − g(x'))(x − x') ≥ |x − x'|²`; the benchmark satisfies (A4) with `G = 1`, `α = 1`,
`β₁ = 0`, `β₂ = 1`; and it satisfies the joint Borel measurability of §2.2, (A1) with `ξ₀`, (A2)
with `L = 3/2`, (A3) (`G = 1` has full rank), Convention 3.1 on every grid with these constants
and (A6) with `L_μ = 0`. -/
def sec8_snl_admiss : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] (T σ₀ h₀ : ℝ), 0 < T →
    ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin 1), StronglyMeasurable[ℱ 0] ξ₀ → MemLp ξ₀ 2 P →
    let C := snlCoeffs ν σ₀ h₀
    (∀ x x' y y' : ℝ, (-Real.tanh y - -Real.tanh y') * (y - y')
        - (snlF x - snlF x') * (x - x') ≤ -|x - x'| ^ 2)
    ∧ (∀ x x' : ℝ, |x - x'| ^ 2 ≤ (snlF x - snlF x') * (x - x'))
    ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 C
    ∧ JointBorel T C ∧ Assumption22 ℱ P T C ξ₀ ∧ Assumption23 ℱ P T (3 / 2) C
    ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
    ∧ (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ) (3 / 2) 0 1 C)
    ∧ AssumptionC1 T 0 C

/-- §6.2.5, the plug-in estimator of the state-nonlinear benchmark ("Since the coefficients are
law-independent, `Eπ^plug = Eπ`"). For drivers carrying integrands in `ℝᵈ ⊕₂ L²(ν)`, a candidate
`Θ`, coefficients none of which depends on its law argument, and an initial datum `ξ₀`: the
plug-in estimator of Proposition C.1 is `Eπ` at every law flow `ϱ` and terminal law `ρ`; and the
statistic plug-in estimator of Corollary C.2 is `Eπ` at every statistic path `s`, for maps
`b̃, f̃, g̃` reading the statistics that agree with `b, f, g` whatever the statistic. -/
def sec8_snl_plugin : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Type v} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (N n m d : ℕ) [NeZero N]
    (D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)))
    (Θ : HVecCand D n m) (C : Coeffs ν n m d) (T : ℝ) (ξ₀ : Fin n → Ω → ℝ),
    (∀ t θ (μ' ϱ : P2 (TupleH ν n m d)), C.b t θ μ' = C.b t θ ϱ ∧ C.σ t θ μ' = C.σ t θ ϱ
      ∧ C.h t θ μ' = C.h t θ ϱ ∧ C.f t θ μ' = C.f t θ ϱ) →
    (∀ x (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))), C.g x ρ = C.g x ρ') →
    (∀ (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n))),
      Θ.EpiPlug C T ξ₀ ϱ ρ = Θ.Epi C T ξ₀)
    ∧ ∀ (V W : Type w) (bt : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin n))
      (ft : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin m))
      (gt : EuclideanSpace ℝ (Fin n) → W → EuclideanSpace ℝ (Fin m)),
      (∀ t θ v (μ' : P2 (TupleH ν n m d)), bt t θ v = C.b t θ μ') →
      (∀ t θ v (μ' : P2 (TupleH ν n m d)), ft t θ v = C.f t θ μ') →
      (∀ x w (ρ : P2 (EuclideanSpace ℝ (Fin n))), gt x w = C.g x ρ) →
      ∀ (s : Fin N → V) (sN : W), Θ.EpiStat C T bt ft gt s sN ξ₀ = Θ.Epi C T ξ₀

end APosteriori.PaperSpec
