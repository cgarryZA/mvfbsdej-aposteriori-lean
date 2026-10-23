/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CutoffCompletion
import APosteriori.HVecBare
import APosteriori.Benchmark
import APosteriori.EnlGridDrivers
import APosteriori.InfMarkLargeJumps

/-!
# §6.1.5 of the a-posteriori paper: the Gaussian completion of the small jumps

Statement and equation numbers refer to the a-posteriori paper at `8d96ee2b`. The Lévy measure is
`ν(de) = Λ e⁻² de` on `(0, 1]` (`nuInf`), the integrands lie in the span `V_J` of the weighted
features `qⱼ(e) = e φⱼ(e)` (`weightedFeature`, `J = 4`), and the marks `e > η` are simulated
exactly. The small-jump channel `(0, η]` has the Gram `Σ(η) = (∫_{(0,η]} qⱼ qₖ dν)ⱼₖ` and the large
marks the Gram `Γ(η) = (∫_{(η,∞)} qⱼ qₖ dν)ⱼₖ` (`markGram`).

On a cell of length `τ` the exactly simulated, compensated large-jump feature increments `L`
are conditionally centred, orthogonal to the Brownian increment `W` and satisfy the
compensated-Poisson isometry for the large-jump measure: given the node σ-algebra `m`,
`E[L | m] = 0`, `E[W Lⱼ | m] = 0` and `E[Lⱼ Lₖ | m] = τ Γ(η)ⱼₖ`. The cell is completed by an
independent Gaussian vector `G`, and the completed increment of the integrand `∑ⱼ aⱼ qⱼ` is
`∑ⱼ aⱼ (Lⱼ + Gⱼ)`.

## Main definitions

* `APosteriori.PaperSpec.sec8_infmark_completion` — with `G` of the cell covariance `τ Σ(η)`
  the completed increments are conditionally centred, orthogonal to `W` and satisfy the
  compensated-Poisson isometry for the full measure.
* `APosteriori.PaperSpec.sec8_infmark_completion_printed` — the same for the paper's driver,
  large-jump increments and node σ-algebras at the printed `Λ`, `d`, `T` and grids, with Gaussian
  increments independent across cells and of the driver, and nothing assumed of them and the
  initial σ-algebra.
* `APosteriori.PaperSpec.sec9_infmark_second_moments_printed` — its second-moment part, the
  orthogonality to `W` and the conditional isometry (§7.1.6).
* `APosteriori.PaperSpec.sec8_infmark_measure` — the moments of `ν` and the isometry of
  multiplication by `e`.
* `APosteriori.PaperSpec.sec8_infmark_gram` — the features `qⱼ` have the Gram matrix `Λ I`.
* `APosteriori.PaperSpec.sec8_infmark_cov` — `Σ(η) = O(η)`, entrywise.
* `APosteriori.PaperSpec.sec8_infmark_offprofile` — the off-profile ratio under
  truncation-only scoring.
* `APosteriori.PaperSpec.sec8_infmark_integrand` — the exact jump integrand
  `A_{i+1} h₀ χ_∞ / (1 + β₁ A_{i+1})` lies in `span{q₀, q₁} ⊆ V_4`.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u w

/-- §6.1.5, the Gaussian completion of the small jumps ("Each cell carries this contribution
through a Gaussian increment with covariance `τΣ(η)`; these increments are independent across
cells, of `ΔW` and of the simulated marks `e > η`. For integrands in `V_J`, the completed
increments are conditionally centred, orthogonal to `ΔWᵢ`, and satisfy the compensated-Poisson
isometry with respect to the full Lévy measure, for every `η`"). For `τ > 0`, `Λ > 0`,
`0 < η < 1`: let the square-integrable measurable large-jump feature increments `L` of the
simulated marks of a cell have, given the node σ-algebra `m`, the moments `E[L | m] = 0`,
`E[Lⱼ Lₖ | m] = τ Γ(η)ⱼₖ` and `E[W Lⱼ | m] = 0` for a square-integrable measurable `W` (the
Brownian increment of the cell), and let `G` have law `N(0, τ Σ(η))` and be independent of the
σ-algebra generated jointly by `m`, `L` and `W`. For one cell: beyond the printed independences of
`ΔW` and of the simulated marks, this takes `G` independent of the node σ-algebra, the initial
datum included, jointly with the cell's `ΔW` and simulated marks; the cross terms
`E[Lⱼ Gₖ | m] = 0` of the isometry also use the joint independence from `L` (with the printed
independences alone the statement fails, `sec8_infmark_completion_printed`).
Then for all `m`-measurable coefficient vectors `a`, `b` whose integrands `∑ⱼ aⱼ qⱼ`, `∑ₖ bₖ qₖ`
in `V_J` are square integrable (`E ‖∑ⱼ aⱼ qⱼ‖²_{L²(ν)} < ∞`), writing `Sⱼ = Lⱼ + Gⱼ`:

`E[∑ⱼ aⱼ Sⱼ | m] = 0`,   `E[W ∑ⱼ aⱼ Sⱼ | m] = 0`,
`E[(∑ⱼ aⱼ Sⱼ)(∑ₖ bₖ Sₖ) | m] = τ ∫ (∑ⱼ aⱼ qⱼ)(∑ₖ bₖ qₖ) dν`. -/
def sec8_infmark_completion : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ Λ η : ℝ), 0 < τ → 0 < Λ → 0 < η → η < 1 →
    ∀ (L : Fin 4 → Ω → ℝ) (W : Ω → ℝ) (G : Ω → EuclideanSpace ℝ (Fin 4)),
    (∀ j, MemLp (L j) 2 P) → (∀ j, Measurable (L j)) → MemLp W 2 P → Measurable W →
    Measurable G → P.map G = multivariateGaussian 0 (τ • markGram (nuInf Λ) (Set.Ioc 0 η) 4) →
    ∀ (m : MeasurableSpace Ω), m ≤ mΩ → (∀ j, P[L j | m] =ᵐ[P] 0) →
    (∀ j k, P[fun ω => L j ω * L k ω | m] =ᵐ[P]
      fun _ => τ * markGram (nuInf Λ) (Set.Ioi η) 4 j k) →
    (∀ j, P[fun ω => W ω * L j ω | m] =ᵐ[P] 0) →
    Indep (MeasurableSpace.comap G inferInstance)
      (m ⊔ (⨆ j, MeasurableSpace.comap (L j) inferInstance)
        ⊔ MeasurableSpace.comap W inferInstance) P →
    ∀ (a b : Fin 4 → Ω → ℝ), (∀ j, StronglyMeasurable[m] (a j)) →
    (∀ k, StronglyMeasurable[m] (b k)) →
    Integrable (fun ω => ∫ e, (∑ j, a j ω * weightedFeature j e) ^ 2 ∂nuInf Λ) P →
    Integrable (fun ω => ∫ e, (∑ k, b k ω * weightedFeature k e) ^ 2 ∂nuInf Λ) P →
      P[fun ω => ∑ j, a j ω * (L j ω + G ω j) | m] =ᵐ[P] 0
      ∧ P[fun ω => W ω * ∑ j, a j ω * (L j ω + G ω j) | m] =ᵐ[P] 0
      ∧ P[fun ω => (∑ j, a j ω * (L j ω + G ω j)) * (∑ k, b k ω * (L k ω + G ω k)) | m]
        =ᵐ[P] fun ω => τ * ∫ e, (∑ j, a j ω * weightedFeature j e)
          * (∑ k, b k ω * weightedFeature k e) ∂nuInf Λ

open MVFBSDEJ.WellPosedness.Enlarged in
/-- §6.1.5, the Gaussian completion of the small jumps as printed ("Each cell carries this
contribution through a Gaussian increment with covariance `τΣ(η)`; these increments are independent
across cells, of `ΔW` and of the simulated marks `e > η`. For integrands in `V_J`, the completed
increments are conditionally centred, orthogonal to `ΔWᵢ`, and satisfy the compensated-Poisson
isometry with respect to the full Lévy measure, for every `η`"), over the objects of the paper.
Let `D = (W, N)` be a Lévy driver with `d = 1` Brownian coordinate and Lévy measure
`ν(de) = Λ e⁻² de` on `(0, 1]` at `Λ = 1`, `𝒢₀` an initial σ-algebra independent of the driver and
`ℱ` the enlarged filtration; let `tᵢ = iτ` be the uniform grid of `N ∈ {20, 40, 80}` steps of
length `τ = T / N` on `[0, T]`, `T = 1`, and `0 < η < 1` the cutoff. Let the Gaussian increments
`G₀, …, G_{N−1}` have law `N(0, τ Σ(η))`, be independent across cells and, jointly, of the
σ-algebra `σ(W, N)` generated by the driver. On a cell `i`, let
`Lⱼ = ∫_{(tᵢ, tᵢ₊₁] × (η, 1]} qⱼ(e) Ñ(dt, de)` be the compensated large-jump feature increments of
the driver (its simulated marks), `W = ΔWᵢ` its Brownian increment over the cell and
`m = ℱ_{tᵢ}` the node σ-algebra. Then for all `m`-measurable coefficient vectors `a`,
`b` whose integrands `∑ⱼ aⱼ qⱼ`, `∑ₖ bₖ qₖ` in `V_J` are square integrable, writing
`Sⱼ = Lⱼ + (Gᵢ)ⱼ`:

`E[∑ⱼ aⱼ Sⱼ | m] = 0`,   `E[W ∑ⱼ aⱼ Sⱼ | m] = 0`,
`E[(∑ⱼ aⱼ Sⱼ)(∑ₖ bₖ Sₖ) | m] = τ ∫ (∑ⱼ aⱼ qⱼ)(∑ₖ bₖ qₖ) dν`.

`Λ = 1`, `d = 1`, `T = 1` and `N ∈ {20, 40, 80}` are the printed values, and `η` is general, as
the sentence writes it. The independence of the `Gᵢ` from the whole driver, its marks `e ≤ η`
included, is stronger than the printed independence of `ΔW` and of the simulated marks, so the
printed sentence implies this statement: an instance at which it fails refutes the sentence. Nothing is assumed of the `Gᵢ` and
`𝒢₀` or `ℱ_{tᵢ}`, as nothing is printed. -/
def sec8_infmark_completion_printed : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : LevyStochCalc.Driver.LevyDriver.{u, 0, w} P 1 (nuInf 1))
    (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (N : ℕ),
    (N = 20 ∨ N = 40 ∨ N = 80) → ∀ (hτ : 0 < (1 : ℝ) / N) (η : ℝ), 0 < η → η < 1 →
    ∀ G : Fin N → Ω → EuclideanSpace ℝ (Fin 4), (∀ i, Measurable (G i)) →
    (∀ i, P.map (G i)
      = multivariateGaussian 0 (((1 : ℝ) / N) • markGram (nuInf 1) (Set.Ioc 0 η) 4)) →
    iIndepFun G P →
    Indep (⨆ i, MeasurableSpace.comap (G i) inferInstance) (⨆ t, D.filtration t) P →
    ∀ (i : Fin N) (L : Fin 4 → Ω → ℝ) (W : Ω → ℝ),
    (∀ j, L j = gridJump D h𝒢₀ hind₀ hτ i (memLp_const (largeJumpFeature 1 η j))
      stronglyMeasurable_const) →
    W = gridDW D ((1 : ℝ) / N) i 0 →
    ∀ (a b : Fin 4 → Ω → ℝ),
    (∀ j, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)] (a j)) →
    (∀ k, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)] (b k)) →
    Integrable (fun ω => ∫ e, (∑ j, a j ω * weightedFeature j e) ^ 2 ∂nuInf 1) P →
    Integrable (fun ω => ∫ e, (∑ k, b k ω * weightedFeature k e) ^ 2 ∂nuInf 1) P →
      P[fun ω => ∑ j, a j ω * (L j ω + G i ω j)
          | enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)] =ᵐ[P] 0
      ∧ P[fun ω => W ω * ∑ j, a j ω * (L j ω + G i ω j)
          | enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)] =ᵐ[P] 0
      ∧ P[fun ω => (∑ j, a j ω * (L j ω + G i ω j)) * (∑ k, b k ω * (L k ω + G i ω k))
          | enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)]
        =ᵐ[P] fun ω => (1 : ℝ) / N * ∫ e, (∑ j, a j ω * weightedFeature j e)
          * (∑ k, b k ω * weightedFeature k e) ∂nuInf 1

open MVFBSDEJ.WellPosedness.Enlarged in
/-- §7.1.6, the second moments of the covariance-completed cutoff increments as printed ("Both the
covariance-completed cutoff increments and the exactly sampled NIG increments have the required
second moments", after "The compensated-Poisson `L²_ν` isometry makes the direct jump
contributions to `Eπ` and `Dπ` depend only on the driver's second moments over the feature span"),
read with the independences §6.1.5 prints. Over the objects, at the printed values and with the
independences of `sec8_infmark_completion_printed`: for all `m`-measurable coefficient vectors
`a`, `b` whose integrands `∑ⱼ aⱼ qⱼ`, `∑ₖ bₖ qₖ` in `V_J` are square integrable, writing
`Sⱼ = Lⱼ + (Gᵢ)ⱼ`,

`E[W ∑ⱼ aⱼ Sⱼ | m] = 0`,   `E[(∑ⱼ aⱼ Sⱼ)(∑ₖ bₖ Sₖ) | m] = τ ∫ (∑ⱼ aⱼ qⱼ)(∑ₖ bₖ qₖ) dν`.

This is the second-moment part of `sec8_infmark_completion_printed`, implied by the sentence under
any reading of "required second moments" that includes the conditional isometry. -/
def sec9_infmark_second_moments_printed : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : LevyStochCalc.Driver.LevyDriver.{u, 0, w} P 1 (nuInf 1))
    (h𝒢₀ : 𝒢₀ ≤ mΩ) (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (N : ℕ),
    (N = 20 ∨ N = 40 ∨ N = 80) → ∀ (hτ : 0 < (1 : ℝ) / N) (η : ℝ), 0 < η → η < 1 →
    ∀ G : Fin N → Ω → EuclideanSpace ℝ (Fin 4), (∀ i, Measurable (G i)) →
    (∀ i, P.map (G i)
      = multivariateGaussian 0 (((1 : ℝ) / N) • markGram (nuInf 1) (Set.Ioc 0 η) 4)) →
    iIndepFun G P →
    Indep (⨆ i, MeasurableSpace.comap (G i) inferInstance) (⨆ t, D.filtration t) P →
    ∀ (i : Fin N) (L : Fin 4 → Ω → ℝ) (W : Ω → ℝ),
    (∀ j, L j = gridJump D h𝒢₀ hind₀ hτ i (memLp_const (largeJumpFeature 1 η j))
      stronglyMeasurable_const) →
    W = gridDW D ((1 : ℝ) / N) i 0 →
    ∀ (a b : Fin 4 → Ω → ℝ),
    (∀ j, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)] (a j)) →
    (∀ k, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)] (b k)) →
    Integrable (fun ω => ∫ e, (∑ j, a j ω * weightedFeature j e) ^ 2 ∂nuInf 1) P →
    Integrable (fun ω => ∫ e, (∑ k, b k ω * weightedFeature k e) ^ 2 ∂nuInf 1) P →
      P[fun ω => W ω * ∑ j, a j ω * (L j ω + G i ω j)
          | enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)] =ᵐ[P] 0
      ∧ P[fun ω => (∑ j, a j ω * (L j ω + G i ω j)) * (∑ k, b k ω * (L k ω + G i ω k))
          | enlJoint 𝒢₀ D h𝒢₀ (gridNode ((1 : ℝ) / N) i)]
        =ᵐ[P] fun ω => (1 : ℝ) / N * ∫ e, (∑ j, a j ω * weightedFeature j e)
          * (∑ k, b k ω * weightedFeature k e) ∂nuInf 1

/-- §6.1.5, the moments of the Lévy measure ("`ν(E) = ∞`, `∫_E e ν(de) = ∞`,
`∫_E e² ν(de) = Λ`. Multiplication by `ρ(e) = e` is an isometry `L²(ρ²ν) → L²_ν`, since
`ρ²ν = Λ de`"). For `Λ > 0`, the measure `ν(de) = Λ e⁻² de` on `(0, 1]`, taken on `ℝ` and carried
by `(0, 1]`, has infinite total mass and infinite first moment, `∫ e² dν = Λ`, `ρ² ν` is `Λ de`
on `(0, 1]`, and `∫ |ρ f|² dν = ∫ |f|² d(ρ² ν)` for every measurable `f`. -/
def sec8_infmark_measure : Prop :=
  ∀ Λ : ℝ, 0 < Λ →
    nuInf Λ Set.univ = ⊤
    ∧ ∫⁻ e, ENNReal.ofReal e ∂nuInf Λ = ⊤
    ∧ ∫⁻ e, ENNReal.ofReal (e ^ 2) ∂nuInf Λ = ENNReal.ofReal Λ
    ∧ (nuInf Λ).withDensity (fun e => ENNReal.ofReal (e ^ 2))
      = ENNReal.ofReal Λ • volume.restrict (Set.Ioc 0 1)
    ∧ ∀ f : ℝ → ℝ, Measurable f →
      ∫⁻ e, ‖e * f e‖ₑ ^ 2 ∂nuInf Λ
        = ∫⁻ e, ‖f e‖ₑ ^ 2 ∂(nuInf Λ).withDensity (fun e => ENNReal.ofReal (e ^ 2))

/-- §6.1.5, the Gram matrix of the weighted features ("the weighted features
`q_j(e) := e φ_j(e)` have Gram `(⟨q_j, q_k⟩_{L²_ν})_{j,k} = Λ I`"). For `Λ > 0`, with the cosine
basis `φ₀ = 1`, `φⱼ(e) = √2 cos(jπe)` of §6.1.4, every `qⱼ` lies in `L²(ν)` and
`∫ qⱼ qₖ dν = Λ δⱼₖ` for all `j, k`. -/
def sec8_infmark_gram : Prop :=
  ∀ Λ : ℝ, 0 < Λ → ∀ j k : ℕ,
    MemLp (weightedFeature j) 2 (nuInf Λ)
    ∧ ∫ e, weightedFeature j e * weightedFeature k e ∂nuInf Λ = if j = k then Λ else 0

/-- §6.1.5, the size of the small-jump covariance ("The small-jump channel `(0, η]` contributes
the closed-form covariance `Σ(η) = O(η)` on `V_J`"). For `Λ > 0` and `0 ≤ η ≤ 1`, every entry
`Σ(η)ⱼₖ = ∫_{(0,η]} qⱼ qₖ dν` is at most `2 Λ η` in absolute value. -/
def sec8_infmark_cov : Prop :=
  ∀ Λ : ℝ, 0 < Λ → ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ j k : ℕ,
    |∫ e in Set.Ioc 0 η, weightedFeature j e * weightedFeature k e ∂nuInf Λ| ≤ 2 * Λ * η

/-- §6.1.5, the off-profile ratio under truncation-only scoring ("Discarding the sub-`η` marks
instead would mis-score mark-shape errors, charging them at the truncated Gram `ΛI − Σ(η)` only,
so that scoring the full-measure `Dπ` against its `Eπ` inflates the off-profile ratio over
matched scoring by exactly `Λ / (Λ − Σ(η)₂₂) = 1 + O(η)`"). For `Λ > 0`, `0 ≤ η < 1`, a feature
direction `qⱼ`, a grid of `N` steps of length `τ` and coefficients `aᵢ`, perturb the jump
integrand by `δUᵢ = aᵢ qⱼ`. Its energy `∑ᵢ τ E‖δUᵢ‖²` is `Λ S` in `L²(ν)`, the charge of
matched scoring, and `(Λ − Σ(η)ⱼⱼ) S` in `L²(ν|_{(η,∞)})`, the charge of truncation-only scoring,
`S = ∑ᵢ τ E aᵢ²` (both up to the common factor of an integrand-only perturbation); `Λ − Σ(η)ⱼⱼ >
0`; the ratio of the full-measure energy to any value is `Λ / (Λ − Σ(η)ⱼⱼ)` times that of the
truncated energy; and
`1 ≤ Λ / (Λ − Σ(η)ⱼⱼ)`, with `Λ / (Λ − Σ(η)ⱼⱼ) ≤ 1 + 4η` for `η ≤ 1/4`. -/
def sec8_infmark_offprofile : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Λ η : ℝ), 0 < Λ → 0 ≤ η → η < 1 →
    ∀ (j N : ℕ) (τ : ℝ) (a : Fin N → Ω → ℝ) (σjj S Dfull Dtrunc : ℝ),
    σjj = ∫ e in Set.Ioc 0 η, weightedFeature j e ^ 2 ∂nuInf Λ →
    S = ∑ i, τ * ∫ ω, a i ω ^ 2 ∂P →
    Dfull = ∑ i, τ * ∫ ω, ∫ e, (a i ω * weightedFeature j e) ^ 2 ∂nuInf Λ ∂P →
    Dtrunc = ∑ i, τ * ∫ ω, ∫ e in Set.Ioi η, (a i ω * weightedFeature j e) ^ 2 ∂nuInf Λ ∂P →
      Dfull = Λ * S ∧ Dtrunc = (Λ - σjj) * S ∧ 0 < Λ - σjj
      ∧ (∀ Epi : ℝ, Dfull / Epi = Λ / (Λ - σjj) * (Dtrunc / Epi))
      ∧ 1 ≤ Λ / (Λ - σjj) ∧ (η ≤ 1 / 4 → Λ / (Λ - σjj) ≤ 1 + 4 * η)

/-- §6.1.5, the exact jump integrand at infinite activity ("For the driving profile
`χ_∞(e) := e χ(e)`, the affine decoupling has the same form, while the pointwise
Kunita–Watanabe identification is independent of `ν(E)`. The exact jump integrand is
`U_i(e) = A_{i+1} h_0 χ_∞(e) / (1 + β_1 A_{i+1})`, an element of the feature span
`V_J := span{q_0, …, q_{J−1}}`, with `J = 4` throughout"). For `Λ > 0`, `ν(de) = Λ e⁻² de` on
`(0, 1]` and the linear benchmark at `n = m = 1`, `G = 1`, `β₁, β₂ ≥ 0`, any `ā, c̄, Ḡ` and `σ₀`,
on the uniform grid `τ = T / N`, with a jump floor `h₀ ∈ L²(ν)` equal to `h χ_∞` `ν`-almost
everywhere: let `A_N = 1`, `Aᵢ = (A_{i+1} + τ β₂) / (1 + τ β₁ A_{i+1})`. Then every exact
discrete solution has `Yᵢ = Aᵢ Xᵢ + pᵢ` almost surely for some `pᵢ ∈ ℝ`, and, almost surely, for
`ν`-almost every `e`, `Uᵢ(e) = κᵢ h χ_∞(e) = κᵢ h q₀(e) + ½ κᵢ h q₁(e)` with
`κᵢ = A_{i+1} / (1 + β₁ A_{i+1})`. -/
def sec8_infmark_integrand : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (Λ : ℝ), 0 < Λ →
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (D : LevyStochCalc.Driver.LevyDriver.{u, 0, w} P d (nuInf Λ)) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (abar cbar Gbar β₁ β₂ h : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (nuInf Λ)) (A : Fin (N + 1) → ℝ)
    (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) 1 1),
    0 ≤ β₁ → 0 ≤ β₂ → A (Fin.last N) = 1 →
    (∀ i : Fin N, A i.castSucc = (A i.succ + T / N * β₂) / (1 + T / N * β₁ * A i.succ)) →
    (∀ᵐ e ∂nuInf Λ, h₀ e 0 = h * (e * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)))) →
    Θ.IsScheme →
    Θ.Follows (benchCoeffs (nuInf Λ) (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀)
      T →
    (∀ k : Fin (N + 1), ∃ p : ℝ, (Θ.bwd 0).Y k =ᵐ[P] fun ω => A k * (Θ.fwd 0).X k ω + p)
    ∧ ∀ i : Fin N, ∀ᵐ ω ∂P, ∀ᵐ e ∂nuInf Λ,
      ((Θ.bwd 0).Z i ω).snd e = A i.succ * h / (1 + β₁ * A i.succ)
        * (e * (1 + Real.sqrt 2 / 2 * Real.cos (Real.pi * e)))
      ∧ ((Θ.bwd 0).Z i ω).snd e = A i.succ * h / (1 + β₁ * A i.succ) * weightedFeature 0 e
        + A i.succ * h / (1 + β₁ * A i.succ) / 2 * weightedFeature 1 e

end APosteriori.PaperSpec
