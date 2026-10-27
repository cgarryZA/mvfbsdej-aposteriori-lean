/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearMean
import APosteriori.HVecBare
import APosteriori.EnlGridDrivers

/-!
# §6.2.2 of the a-posteriori paper: nonlinear mean dependence

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. Section 6.2 adds
nonlinear mean dependence to the scalar benchmark, with `T = 1`, `X₀ ∼ N(0.75, 1)`, `m = 𝔼[X]` and
unit-rate Poisson noise:

`b = 0.2 m − y`, `σ = 0.5 − z`, `h = 0.5 − u`, `f = x + 0.2 m + λ tanh(m / 0.5)`,
`g = x + 0.2 m`, `λ ∈ {0, 1}`

(`nonlinMeanCoeffs ν λ`, over any finite mark measure `ν`). The standing setting of the discrete
statement is that of `APosteriori.PaperSpec.rem_exact_effectivity`: a Brownian motion and an
independent Poisson random measure with intensity `dt ν(de)`, the augmented filtration with an
independent initial σ-field, and the uniform grid of `N ≥ 1` steps of size `τ = T / N > 0`.

## Main definitions

* `APosteriori.PaperSpec.sec8_nonlinmean_lawterm` — the added law term is Lipschitz and
  contributes `−λ (m₁ − m₂)[tanh(m₁ / 0.5) − tanh(m₂ / 0.5)] ≤ 0` to the monotonicity pairing.
* `APosteriori.PaperSpec.sec8_nonlinmean_admiss` — the benchmark satisfies the hypotheses of
  the paper with the monotonicity bound of the scalar benchmark.
* `APosteriori.PaperSpec.sec8_nonlinmean_reference` — the exact discrete reference.
* `APosteriori.PaperSpec.sec8_nonlinmean_numerics` — the numbers of the reference at `λ = 1` on
  the grid `N = 40`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec APosteriori APosteriori.Spec APosteriori.CoupledFBSDEJ
        MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- §6.2.2, the added law term ("The added law term is globally Lipschitz and contributes
`−λ(m₁ − m₂)[tanh(m₁/0.5) − tanh(m₂/0.5)] ≤ 0` to the monotonicity pairing"). For `λ ≥ 0`: the
map `m ↦ λ tanh(m / 0.5)` is Lipschitz; `−λ (m₁ − m₂)[tanh(m₁ / 0.5) − tanh(m₂ / 0.5)] ≤ 0` for
all `m₁, m₂`; and over any filtered probability space and finite mark measure, at every time `t`
and for any two diagonal inputs `(Θ, Law Θ)`, `(Θ', Law Θ')` of `𝒟_t` with state means `m₁, m₂`,
if the pairing of the interior inequality of Assumption 2.5 for the scalar linear benchmark is
integrable, so is the pairing for the benchmark with nonlinear mean dependence, and its expectation
is that of the scalar linear benchmark plus `−λ (m₁ − m₂)[tanh(m₁ / 0.5) − tanh(m₂ / 0.5)]`. -/
def sec8_nonlinmean_lawterm : Prop :=
  ∀ lam : ℝ, 0 ≤ lam →
    (∃ K, LipschitzWith K fun m : ℝ => lam * Real.tanh (m / (1 / 2)))
    ∧ (∀ m₁ m₂ : ℝ,
        -lam * (m₁ - m₂) * (Real.tanh (m₁ / (1 / 2)) - Real.tanh (m₂ / (1 / 2))) ≤ 0)
    ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ) (P : Measure Ω)
      [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E] (ν : Measure E)
      [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] (t : ℝ),
      ∀ p ∈ diagonalInputs ν 1 1 1 ℱ P t, ∀ p' ∈ diagonalInputs ν 1 1 1 ℱ P t,
      let base := benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 5) (1 / 5) (1 / 5) 1 1
        (EuclideanSpace.single (0, 0) (1 / 2))
        (Lp.const 2 ν (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
      let m₁ := ∫ ω, (p.1 ω).1 0 ∂P
      let m₂ := ∫ ω, (p'.1 ω).1 0 ∂P
      Integrable (fun ω => pairing27 1 base t (p.1 ω) (p'.1 ω) p.2 p'.2) P →
        Integrable (fun ω => pairing27 1 (nonlinMeanCoeffs ν lam) t (p.1 ω) (p'.1 ω) p.2 p'.2) P
        ∧ ∫ ω, pairing27 1 (nonlinMeanCoeffs ν lam) t (p.1 ω) (p'.1 ω) p.2 p'.2 ∂P
          = ∫ ω, pairing27 1 base t (p.1 ω) (p'.1 ω) p.2 p'.2 ∂P
            + -lam * (m₁ - m₂) * (Real.tanh (m₁ / (1 / 2)) - Real.tanh (m₂ / (1 / 2)))

/-- §6.2.2, "so the base monotonicity bound is preserved", with the hypotheses Convention 3.1
asserts for the benchmark coefficients. Over any filtered probability space and finite mark measure,
for a horizon `T > 0`, `λ ≥ 0` and `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`, the benchmark with nonlinear mean dependence
satisfies, with the dissipation floor `λ̂ = 1 + (1 − √2) / 10` of the scalar benchmark
(Remark D.1, `β = 1`) and `L = 1 + 2λ`: the joint Borel measurability of §2.2, Assumption 2.2 with
`ξ₀`, Assumption 2.3 with `L`, Assumption 2.5 with `G = 1`, `α = 1` and `β₁ = β₂ = λ̂`, Convention
3.1 on every grid with `L` and `λ̂`, Assumption C.1 with `L_μ = L`, and zero time modulus. -/
def sec8_nonlinmean_admiss : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] (T lam : ℝ), 0 < T → 0 ≤ lam →
    ∀ ξ₀ : Ω → EuclideanSpace ℝ (Fin 1), StronglyMeasurable[ℱ 0] ξ₀ → MemLp ξ₀ 2 P →
    let C := nonlinMeanCoeffs ν lam
    let lamF := 1 + (1 - Real.sqrt 2) / 10
    JointBorel T C ∧ Assumption22 ℱ P T C ξ₀ ∧ Assumption23 ℱ P T (1 + 2 * lam) C ∧
    Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 lamF lamF C ∧
    (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 + 2 * lam) lamF lamF C) ∧
    AssumptionC1 T (1 + 2 * lam) C ∧ (∀ τ, timeModulus T C τ = 0)

/-- §6.2.2, the exact discrete reference ("The discrete reference has `Yᵢ = Aᵢ Xᵢ + Cᵢ`, with the
same Riccati recursion as the scalar linear benchmark and coupled mean/offset recurrences …
Here `Aᵢ = 1` and `Zᵢ^π = Uᵢ^π = 1/4`"). In the standing setting with a one-dimensional Brownian
motion and a finite mark measure, on the grid `τ = T / N`, let `Aᵢ` be the scalar Riccati
recursion of the scalar linear benchmark, `A_N = 1`, `Aᵢ = (A_{i+1} + τ) / (1 + τ A_{i+1})`. Every
exact discrete solution with `X₀ ∼ N(0.75, 1)`, with `mᵢ = 𝔼Xᵢ`, has `Aᵢ = 1` at every node,
`m₀ = 0.75`, and deterministic offsets `Cᵢ` with `Yᵢ = Aᵢ Xᵢ + Cᵢ` almost surely at every node,

`C_N = 0.2 m_N`,
`Cᵢ = ((0.2 A_{i+1} + 0.2) mᵢ τ + λ τ tanh(mᵢ / 0.5) + C_{i+1}) / (1 + A_{i+1} τ)`,
`m_{i+1} = mᵢ + τ (0.2 mᵢ − (Aᵢ mᵢ + Cᵢ))`,

the Brownian integrand `Zᵢ = 1/4` and the jump integrand `Uᵢ(e) = 1/4` for `ν`-almost every mark,
almost surely at every step, and no orthogonal martingale. -/
def sec8_nonlinmean_reference : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (lam : ℝ) (A : Fin (N + 1) → ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    A (Fin.last N) = 1 →
    (∀ i : Fin N, A i.castSucc = (A i.succ + T / N) / (1 + T / N * A i.succ)) →
    Θ.IsScheme → Θ.Follows (nonlinMeanCoeffs ν lam) T →
    HasLaw ((Θ.fwd 0).X 0) (gaussianReal (3 / 4) 1) P →
    let m : Fin (N + 1) → ℝ := fun k => ∫ ω, (Θ.fwd 0).X k ω ∂P
    (∀ k, A k = 1) ∧ m 0 = 3 / 4 ∧
    ∃ C : Fin (N + 1) → ℝ,
      (∀ k, (Θ.bwd 0).Y k =ᵐ[P] fun ω => A k * (Θ.fwd 0).X k ω + C k)
      ∧ C (Fin.last N) = 1 / 5 * m (Fin.last N)
      ∧ (∀ i : Fin N, C i.castSucc
          = ((1 / 5 * A i.succ + 1 / 5) * m i.castSucc * (T / N)
            + lam * (T / N) * Real.tanh (m i.castSucc / (1 / 2)) + C i.succ)
            / (1 + A i.succ * (T / N)))
      ∧ (∀ i : Fin N, m i.succ
          = m i.castSucc + T / N * (1 / 5 * m i.castSucc - (A i.castSucc * m i.castSucc
            + C i.castSucc)))
      ∧ (∀ i : Fin N, ∀ᵐ ω ∂P, ((Θ.bwd 0).Z i ω).fst 0 = 1 / 4
          ∧ ∀ᵐ e ∂ν, ((Θ.bwd 0).Z i ω).snd e = 1 / 4)
      ∧ ∀ k, (Θ.bwd 0).M k =ᵐ[P] 0

/-- §6.2.2, the numbers of the exact discrete reference at `λ = 1` ("For `λ = 1`, the mean falls
from `0.75` to approximately `0.174`, and the added driver term remains above `0.3`"), on the grid
`N = 40` of Table 3 (`T = 1`, `τ = 1/40`). In the standing setting with a one-dimensional Brownian
motion and a finite mark measure, every exact discrete solution of the benchmark with nonlinear
mean dependence at `λ = 1` with `X₀ ∼ N(0.75, 1)` has, with `mₖ = 𝔼Xₖ`: `m₀ = 0.75` and
`m_{i+1} < mᵢ` at every step; `|m₄₀ − 0.174| < 5 · 10⁻⁴`, "approximately `0.174`" read as
agreement to the three printed decimals; and `λ tanh(mₖ / 0.5) > 0.3` at every node `k ≤ 40`,
which contains the interior nodes at which the driver is evaluated. -/
def sec8_nonlinmean_numerics : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P 1 ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (hτ : 0 < (1 : ℝ) / (40 : ℕ))
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ 40) 1 1),
    Θ.IsScheme → Θ.Follows (nonlinMeanCoeffs ν 1) 1 →
    HasLaw ((Θ.fwd 0).X 0) (gaussianReal (3 / 4) 1) P →
    let m : Fin (40 + 1) → ℝ := fun k => ∫ ω, (Θ.fwd 0).X k ω ∂P
    m 0 = 3 / 4 ∧ (∀ i : Fin 40, m i.succ < m i.castSucc)
      ∧ |m (Fin.last 40) - 0.174| < 5 / 10000
      ∧ ∀ k : Fin (40 + 1), 3 / 10 < 1 * Real.tanh (m k / (1 / 2))

end APosteriori.PaperSpec
