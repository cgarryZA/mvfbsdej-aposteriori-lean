/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecFollows
import APosteriori.Def33
import APosteriori.EnlGridDrivers

/-!
# §6.2.3 of the a-posteriori paper: the conditional-expectation identities of Picard/LSMC

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The Picard/LSMC
solver fits `(Yᵢ, Zᵢ, Uᵢ)` by least squares from the discrete backward equation and Lemma 3.4,
which in the scalar single-mark benchmark give

`Yᵢ = Eᵢ[Yᵢ₊₁] + fᵢ τ`,   `Zᵢ = τ⁻¹ Eᵢ[Yᵢ₊₁ ΔWᵢ]`,   `Uᵢ = (τ ν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ]`.

Here `Eᵢ[·] = 𝔼[· | ℱ_{tᵢ}]` over the enlarged filtration `ℱ = enlJoint 𝒢₀ D h𝒢₀` of a Lévy
driver, along the uniform grid `tᵢ = iτ`, `τ = T / N`.

## Main definitions

* `APosteriori.PaperSpec.sec8_lsmc_identities` — the identities for `Y` and `Z` and the weak
  identity for `U` along an exact discrete solution, for any mark space.
* `APosteriori.PaperSpec.sec8_lsmc_single_mark` — the formula for `U` when the Lévy measure is
  a single atom.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System
  MVFBSDEJ.WellPosedness.Enlarged

universe u v w

/-- §6.2.3, the conditional-expectation identities of the backward scheme ("from the discrete
backward equation and Lemma 3.4, which in this scalar single-mark benchmark give
`Yᵢ = Eᵢ[Yᵢ₊₁] + fᵢτ`, `Zᵢ = τ⁻¹Eᵢ[Yᵢ₊₁ΔWᵢ]`"), with the weak identity for `U` of Lemma 3.4 on
every mark space. Let `Θπ` be an exact
discrete solution for coefficients `C` on the uniform grid `τ = T / N`: a vector tuple solving the
Euler scheme, with an admissible orthogonal martingale, whose drift, integrands, driver and
terminal value are the coefficients read along its node states and their laws. Then at every
interior node `i` and backward coordinate `c`, almost surely,

`Yᵢ = Eᵢ[Yᵢ₊₁] + τ f(tᵢ, Θᵢ, Law Θᵢ)`,   `Zᵢⱼ = τ⁻¹ Eᵢ[Yᵢ₊₁ ΔWᵢʲ]` for every `j`,

and `Eᵢ[Yᵢ₊₁ ∫ a ΔÑᵢ] = τ ∫ Uᵢ a dν` for every square-integrable random mark profile `a`
measurable at `tᵢ`, where `(Zᵢ, Uᵢ) ∈ ℝᵈ × L²(ν)` is the integrand of the coordinate. -/
def sec8_lsmc_identities : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) (hτ : 0 < T / N)
    {n m : ℕ} (C : Coeffs ν n m d)
    (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θπ.IsScheme → Θπ.Follows C T →
    ∀ (i : Fin N) (c : Fin m),
      (Θπ.bwd c).Y i.castSucc =ᵐ[P] (fun ω =>
        P[(Θπ.bwd c).Y i.succ | enlJoint 𝒢₀ D h𝒢₀ (gridNode (T / N) i)] ω
          + T / N * Θπ.evalF C T i c ω)
      ∧ (∀ j, (fun ω => ((Θπ.bwd c).Z i ω).fst j) =ᵐ[P] fun ω => (T / N)⁻¹ *
          P[fun ω => (Θπ.bwd c).Y i.succ ω * gridDW D (T / N) i j ω
            | enlJoint 𝒢₀ D h𝒢₀ (gridNode (T / N) i)] ω)
      ∧ ∀ (a : Ω → Lp ℝ 2 ν) (ha : MemLp a 2 P)
          (ham : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode (T / N) i)] a),
          P[fun ω => (Θπ.bwd c).Y i.succ ω * gridJump D h𝒢₀ hind₀ hτ i ha ham ω
            | enlJoint 𝒢₀ D h𝒢₀ (gridNode (T / N) i)]
            =ᵐ[P] fun ω => T / N * ∫ e, (((Θπ.bwd c).Z i ω).snd : E → ℝ) e * (a ω : E → ℝ) e ∂ν

/-- §6.2.3, the formula for `U` in the single-mark case ("from the discrete backward equation and
Lemma 3.4, which in this scalar single-mark benchmark give ... `Uᵢ = (τ ν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ]`"). Let
the Lévy measure be a single atom, `ν = λ δ_{e₀}` with `λ > 0`, and let `Θπ` be a vector tuple
solving the Euler scheme on the uniform grid `τ = T / N`. Then at every interior node `i` and
backward coordinate `c`, almost surely,

`Uᵢ = (τ ν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ]`   `ν`-almost everywhere,

with the compensated count `ΔÑᵢ = N((tᵢ, tᵢ₊₁] × E) − τ ν(E)` of the cell. -/
def sec8_lsmc_single_mark : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) (hτ : 0 < T / N) (e₀ : E)
    (lam : ℝ≥0), 0 < lam → ν = lam • Measure.dirac e₀ →
    ∀ {n m : ℕ} (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
    Θπ.IsScheme → ∀ (i : Fin N) (c : Fin m), ∀ᵐ ω ∂P, ∀ᵐ e ∂ν,
      (((Θπ.bwd c).Z i ω).snd : E → ℝ) e = (T / N * (ν Set.univ).toReal)⁻¹ *
        P[fun ω => (Θπ.bwd c).Y i.succ ω
            * ((D.N.N ω (Set.Ioc (gridNode (T / N) i) (gridNode (T / N) ((i : ℕ) + 1))
              ×ˢ Set.univ)).toReal - T / N * (ν Set.univ).toReal)
          | enlJoint 𝒢₀ D h𝒢₀ (gridNode (T / N) i)] ω

end APosteriori.PaperSpec
