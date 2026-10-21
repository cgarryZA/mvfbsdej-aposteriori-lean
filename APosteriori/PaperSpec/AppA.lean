/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3
import APosteriori.HVecContinuationStep
import APosteriori.HVecCandSub
import APosteriori.HVecLinearBaseBound
import APosteriori.PaperSpec.Sec8Riccati
import APosteriori.PaperSpec.Sec4

/-!
# Appendix A.3 of the a-posteriori paper: the continuation

Statement and equation numbers refer to the a-posteriori paper at `9d76681b`. Well-posedness of the
discrete scheme is solvability for every adapted square-integrable source and initial datum, with
uniqueness up to almost sure agreement of all components (`Dπ = 0`). The continuation radius of
Lemma A.2 is `1/(2 K L_hom)`, with norm constants. The Riccati recursions of Appendix A.3 are in
`APosteriori.PaperSpec.AppARiccati`.

## Main definitions

* `APosteriori.PaperSpec.GridWP` — well-posedness of the discrete scheme.
* `APosteriori.PaperSpec.lem_contstep` — Lemma A.2.
* `APosteriori.PaperSpec.app_wp_homotopy` — Appendix A.3(i).
* `APosteriori.PaperSpec.app_wp_linear_base`, `app_wp_complete` — Appendix A.3(ii).
* `APosteriori.PaperSpec.app_wp_full_tuple_complete` — the completeness of the candidate space in
  `Dπ`.
* `APosteriori.PaperSpec.app_wp_finite_continuation` — Appendix A.3(iii).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori APosteriori.Spec
        APosteriori.CoupledFBSDEJ MVFBSDEJ.Law APosteriori.Law

universe u v w

/-- Solvability and uniqueness for every adapted L² source and every initial datum. -/
def GridWP {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
    (D : HGridDrivers P N (LevyL2Integrand d ν))
    (C : Coeffs ν n m d) (T : ℝ) : Prop :=
  ∀ (s : HVecPert D n m) (ξ₀ : Fin n → Ω → ℝ),
    (∀ a, MemLp (ξ₀ a) 2 P) → (∀ a, StronglyMeasurable[D.ℱ 0] (ξ₀ a)) →
    ∃ Θ : HVecTuple D n m, Θ.Solves C T s ∧ (∀ a, (Θ.fwd a).X 0 =ᵐ[P] ξ₀ a) ∧
      ∀ Θ' : HVecTuple D n m, Θ'.Solves C T s →
      (∀ a, (Θ'.fwd a).X 0 =ᵐ[P] ξ₀ a) → Θ.cand.Dpi Θ'.cand = 0

/-- Lemma A.2: a uniform norm-stability constant `K` along the homotopy and the printed
continuation radius `1 / (2 K L_hom)`, with `L_lin = ‖G‖ max(1, β₁, β₂)` and
`L_hom = (L + L_lin) √(10 max(1, T) + 4)`. -/
def lem_contstep : Prop :=
  ∃ τ₀ K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ,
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
    let Llin := ‖GX G‖ * max 1 (max β₁ β₂)
    let Lhom := (L + Llin) * Real.sqrt (10 * max 1 T + 4)
    0 < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n)
      ∧ 0 < K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) ∧ 0 < Lhom ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
    Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
    T / N < τ₀ L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) →
    let Clam := fun lam => (linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C lam
    (∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ (s s' : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
        (Θ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
      Θ.Solves (Clam lam) T s → Θ'.Solves (Clam lam) T s' →
      (∀ a, (Θ.fwd a).X 0 =ᵐ[P] (Θ'.fwd a).X 0) →
      Θ.cand.Dpi Θ'.cand ≤ (K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n)) ^ 2
        * ((s' - s).pζ + (s' - s).normSq)) ∧
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, GridWP (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) (Clam lam) T →
    ∀ c : ℝ, 0 < c →
      c ≤ min (1 / (2 * K L T ‖GX G‖ (sMin G ^ 2)⁻¹ α β₁ β₂ (compare m n) * Lhom)) (1 - lam) →
      GridWP (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) (Clam (lam+c)) T

/-- Appendix A.3(i): the convex homotopy retains its uniform structural bounds. -/
def app_wp_homotopy : Prop :=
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
    ∀ (N : ℕ) [NeZero N],
    Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
    ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      let Clam := (linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C lam
      let L' := max L (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
      JointBorel T Clam ∧ Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L' Clam ∧
      Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G (min 1 α) β₁ β₂ Clam ∧
      Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L' β₁ β₂ Clam

/-- Appendix A.3(ii): the linear endpoint is well posed for arbitrary sources and has a
source/datum bound uniform in the mesh. -/
def app_wp_linear_base : Prop :=
  ∃ K : ℝ → ℝ → ℝ → ℝ → ℝ,
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P),
    0 < n → 0 < m → ∀ T : ℝ, 0 < T →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ),
    0 ≤ β₁ → 0 ≤ β₂ → 0 < K ‖GX G‖ β₁ β₂ T ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N), T / N ≤ 1 →
    (T / N) * ‖GX G‖ * Real.sqrt (β₁ * β₂) ≤ 1 →
    GridWP (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) (linearGenerator G β₁ β₂ : Coeffs ν n m d) T ∧
    ∀ (s : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
      (Θ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
      Θ.Solves (linearGenerator G β₁ β₂ : Coeffs ν n m d) T s →
      (Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ a, ∫ ω, (Θ.fwd a).X k ω ^ 2 ∂P) +
        Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ c, ∫ ω, (Θ.bwd c).Y k ω ^ 2 ∂P) +
        (∑ i, (T/N) * ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂P) +
        (∑ c, ∫ ω, (Θ.bwd c).M (Fin.last N) ω ^ 2 ∂P)) ≤
        K ‖GX G‖ β₁ β₂ T * ((∑ a, ∫ ω, (Θ.fwd a).X 0 ω ^ 2 ∂P) + s.pζ + s.normSq)

/-- Appendix A.3(ii), the completeness of `𝒮_π` ("The admissibility constraints on `M` —
conditional mean zero and the two conditional orthogonalities — are kernels of continuous linear
maps on the finite product of `L²` spaces, hence closed, so `𝒮_π` is complete"). Over grid
drivers with a complete space `H` of integrands: an `L²` limit, coordinate by coordinate and node
by node, of admissible orthogonal martingales (`M₀ = 0`, `E[ΔMᵢ | ℱᵢ] = 0` and `E[ΔMᵢ · Iᵢ U] = 0`
for every square-integrable `ℱᵢ`-measurable integrand `U`) is admissible; and every sequence of
candidates in `𝒮_π` that is Cauchy for the squared stability distance `Dπ` converges in `Dπ` to
a candidate in `𝒮_π`. -/
def app_wp_complete : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (N n m : ℕ) (D : HGridDrivers P N H),
    (∀ (M : ℕ → Fin m → Fin (N + 1) → Ω → ℝ) (M' : Fin m → Fin (N + 1) → Ω → ℝ)
      (hM : ∀ j c k, MemLp (M j c k) 2 P) (hM' : ∀ c k, MemLp (M' c k) 2 P),
      (∀ j c, M j c 0 =ᵐ[P] 0) →
      (∀ j c (i : Fin N),
        P[fun ω => M j c i.succ ω - M j c i.castSucc ω | D.ℱ i.castSucc] =ᵐ[P] 0) →
      (∀ j c (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 P),
        inner ℝ ((D.step i).I U) ((hM j c i.succ).toLp _ - (hM j c i.castSucc).toLp _) = 0) →
      (∀ c k, Tendsto (fun j => ∫ ω, (M j c k ω - M' c k ω) ^ 2 ∂P) atTop (𝓝 0)) →
      (∀ c, M' c 0 =ᵐ[P] 0)
        ∧ (∀ c (i : Fin N),
          P[fun ω => M' c i.succ ω - M' c i.castSucc ω | D.ℱ i.castSucc] =ᵐ[P] 0)
        ∧ ∀ c (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 P),
          inner ℝ ((D.step i).I U) ((hM' c i.succ).toLp _ - (hM' c i.castSucc).toLp _) = 0)
    ∧ ∀ f : ℕ → HVecCand D n m,
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ j : ℕ, K ≤ j → (f i).Dpi (f j) < ε) →
      ∃ Θ : HVecCand D n m, Tendsto (fun k => (f k).Dpi Θ) atTop (𝓝 0)

/-- Appendix A.3: completeness of the full candidate space in the squared stability distance,
including the admissible orthogonal martingale. Limits are understood modulo equality a.s. -/
def app_wp_full_tuple_complete : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (N n m : ℕ) (D : HGridDrivers P N H) (f : ℕ → HVecCand D n m),
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ j : ℕ, K ≤ j →
      (f i).Dpi (f j) < ε) →
    ∃ Θ : HVecCand D n m, Tendsto (fun k => (f k).Dpi Θ) atTop (𝓝 0)

/-- Appendix A.3(iii), iterating Lemma A.2 ("Iterating Lemma A.2 from `E₀` in steps of `c⋆`
reaches `E₁` in `⌈1/c⋆⌉` steps"): for a step `c > 0` and a property `WP` of the homotopy
parameters (the well-posedness of `E_λ`) with `WP 0` and the continuation step of Lemma A.2,
`WP λ → WP (λ + c')` for every `λ ∈ [0, 1]` and `c' ∈ (0, min(c, 1 − λ)]`: `WP` holds at
`λᵢ = min(1, i c)` for every `i ≤ K = ⌈1/c⌉`, the steps `λ_{i+1} − λᵢ`, `i < K`, lie in
`(0, c]`, `λ_K = 1`, and `WP 1`. -/
def app_wp_finite_continuation : Prop :=
  ∀ c : ℝ, 0 < c → ∀ WP : ℝ → Prop, WP 0 →
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, WP lam →
      ∀ c' : ℝ, 0 < c' → c' ≤ min c (1 - lam) → WP (lam + c')) →
    WP 1 ∧ (∀ i : ℕ, i ≤ ⌈1 / c⌉₊ → WP (min 1 (i * c)))
      ∧ (∀ i : ℕ, i < ⌈1 / c⌉₊ → 0 < min 1 ((i + 1 : ℕ) * c) - min 1 (i * c)
        ∧ min 1 ((i + 1 : ℕ) * c) - min 1 (i * c) ≤ c)
      ∧ min 1 (⌈1 / c⌉₊ * c) = 1

end APosteriori.PaperSpec
