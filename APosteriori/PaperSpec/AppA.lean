/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec3
import APosteriori.HVecContinuationStep
import APosteriori.HVecCandSub
import APosteriori.HVecRiccati
import APosteriori.PaperSpec.Sec8Riccati
import APosteriori.PaperSpec.Sec4
import APosteriori.PaperSpec.AppAThreshold

/-!
# Appendix A.3 of the a-posteriori paper: the continuation

Statement and equation numbers refer to the a-posteriori paper at `aef0a71f`. Well-posedness of the
discrete scheme at an initial datum is solvability for every adapted square-integrable source, with
uniqueness up to almost sure agreement of all components (`Dπ = 0`); `GridWP` asks it at every
square-integrable `ℱ₀`-measurable datum, `GridWPAt` at one. The constant `K⋆_stab` of Lemma A.1 is
the square root of the constant of Proposition 3.4 in the two-source form of `TwoSourceStability`,
and its continuation radius is `c⋆ = 1/(2 K⋆_stab L_hom)`, with `L_hom` any constant, depending
only on `L'` and `T`, for which (A.14) holds (`HomSourceLip`). The Riccati recursions of
Appendix A.3 are in `APosteriori.PaperSpec.AppARiccati`.

## Main definitions

* `APosteriori.PaperSpec.GridWP` — well-posedness of the discrete scheme.
* `APosteriori.PaperSpec.GridWPAt` — well-posedness of the discrete scheme at one initial datum.
* `APosteriori.PaperSpec.HomSourceLip` — (A.14) with a constant `L_hom(L', T)`.
* `APosteriori.PaperSpec.lem_contstep` — Lemma A.1.
* `APosteriori.PaperSpec.app_wp_hom_source_lip` — Appendix A.3(iii), (A.14).
* `APosteriori.PaperSpec.app_wp_homotopy` — Appendix A.3(i).
* `APosteriori.PaperSpec.app_wp_complete` — Appendix A.3(ii).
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

/-- Solvability and uniqueness for every adapted L² source at the initial datum `ξ₀`. -/
def GridWPAt {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
    (D : HGridDrivers P N (LevyL2Integrand d ν))
    (C : Coeffs ν n m d) (T : ℝ) (ξ₀ : Fin n → Ω → ℝ) : Prop :=
  ∀ s : HVecPert D n m,
    ∃ Θ : HVecTuple D n m, Θ.Solves C T s ∧ (∀ a, (Θ.fwd a).X 0 =ᵐ[P] ξ₀ a) ∧
      ∀ Θ' : HVecTuple D n m, Θ'.Solves C T s →
      (∀ a, (Θ'.fwd a).X 0 =ᵐ[P] ξ₀ a) → Θ.cand.Dpi Θ'.cand = 0

/-- (A.14) with the constant `L_hom = Lhom(L', T)`, in squared form: under the hypotheses of
Theorem 3.5, with `L' = max(L, β₁‖G‖, β₂‖G‖, ‖G‖)` of (A.13), `L_hom > 0` and, on every grid of
`N` steps, `τ = T / N`, with Convention 3.1, with `C⁰` the linear monotone generator with
`G, β₁, β₂` and `𝒬(Θ) = (b − b⁰, σ − σ⁰, h − h⁰, f⁰ − f, g − g⁰)(Θ)`, evaluated at
`(tᵢ, Θᵢ, μᵢ)`, `μᵢ = Law(Θᵢ)`, for the interior components and at `(X_N, Law(X_N))` for the
terminal one, `‖𝒬(Θ) − 𝒬(Θ′)‖²_src ≤ L_hom² ‖Θ − Θ′‖²_{𝒮_π}` for any two `Θ, Θ′ ∈ 𝒮_π`, with the
source norm (3.8) `‖s‖²_src = ∑ᵢ τ E[|χᵢ|² + |γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)} + |φᵢ|²] + E|ζ|²` of
`s = (χ, γ, η, φ, ζ)` and `‖Θ − Θ′‖²_{𝒮_π} = Dπ(Θ, Θ′)`. -/
def HomSourceLip (Lhom : ℝ → ℝ → ℝ) : Prop :=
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
    let L' := max L (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
    0 < Lhom L' T ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
    Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C →
    let C₀ : Coeffs ν n m d := linearGenerator G β₁ β₂
    let Q := fun (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) (i : Fin N)
        (ω : Ω) =>
      let t := gridPt T N i
      let θ := Θ.toTuple.nodeState i ω
      let μ := lawP2 P (Θ.toTuple.nodeState i)
      (C.b t θ μ - C₀.b t θ μ, C.σ t θ μ - C₀.σ t θ μ, C.h t θ μ - C₀.h t θ μ,
        C₀.f t θ μ - C.f t θ μ)
    let ζ := fun (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m) (ω : Ω) =>
      C.g (Θ.toTuple.xAt (Fin.last N) ω) (lawP2 P (Θ.toTuple.xAt (Fin.last N)))
        - C₀.g (Θ.toTuple.xAt (Fin.last N) ω) (lawP2 P (Θ.toTuple.xAt (Fin.last N)))
    ∀ Θ Θ' : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      (∑ i, T / N * ∫ ω, (‖(Q Θ i ω).1 - (Q Θ' i ω).1‖ ^ 2
          + ‖(Q Θ i ω).2.1 - (Q Θ' i ω).2.1‖ ^ 2 + ‖(Q Θ i ω).2.2.1 - (Q Θ' i ω).2.2.1‖ ^ 2
          + ‖(Q Θ i ω).2.2.2 - (Q Θ' i ω).2.2.2‖ ^ 2) ∂P)
        + ∫ ω, ‖ζ Θ ω - ζ Θ' ω‖ ^ 2 ∂P
      ≤ Lhom L' T ^ 2 * Θ.Dpi Θ'

/-- Lemma A.1, for every threshold `τ_stab` and constant `C_stab` with which Proposition 3.4
holds in the two-source form of `TwoSourceStability` and every constant `L_hom = Lhom(L', T)` with
which (A.14) holds (`HomSourceLip`; such functions exist): under the hypotheses of Theorem 3.5,
with `L' = max(L, β₁‖G‖, β₂‖G‖, ‖G‖)`, `α_* = min(1, α)`,
`τ*_stab = τ_stab(L', T, ‖G‖, c_G, α_*, β₁, β₂)` and `K⋆_stab = C_stab(L', …)^{1/2}` at the rank
case of `G`: `τ*_stab > 0`, and on every grid of `N` steps with Convention 3.1 and
`τ = T / N < τ*_stab`, every level `E_λ = (1 − λ) C_lin + λ C`, `λ ∈ [0, 1]`, of the homotopy
satisfies the estimate of Proposition 3.4 with `K⋆_stab²`,
`Dπ ≤ K⋆_stab² (E|X₀ − X₀'|² + E|ζ' − ζ|² + 𝒫(s' − s))` for any two of its solutions; and for every
`λ ∈ [0, 1]`, every `c ∈ (0, min(c⋆, 1 − λ)]` with `c⋆ = 1 / (2 K⋆_stab L_hom)` (`c⋆ = ∞` when
`K⋆_stab = 0`) and every square-integrable `ℱ₀`-measurable datum `ξ`, if `E_λ` is well posed with
initial value `ξ` for every square-integrable adapted source, then so is `E_{λ+c}`. -/
def lem_contstep : Prop :=
  (∃ τs Cs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ, TwoSourceStability.{u, v, w} τs Cs)
  ∧ (∃ Lhom : ℝ → ℝ → ℝ, HomSourceLip.{u, v, w} Lhom)
  ∧ ∀ τs Cs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ordering → ℝ, TwoSourceStability.{u, v, w} τs Cs →
  ∀ Lhom : ℝ → ℝ → ℝ, HomSourceLip.{u, v, w} Lhom →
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
    let L' := max L (max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖)) ‖GX G‖)
    let τstab := τs L' T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂ (compare m n)
    let K := Real.sqrt (Cs L' T ‖GX G‖ (sMin G ^ 2)⁻¹ (min 1 α) β₁ β₂ (compare m n))
    0 < τstab ∧
    ∀ (N : ℕ) [NeZero N] (hτ : 0 < T / N),
    Convention31 (enlJoint 𝒢₀ D h𝒢₀) P T N G L β₁ β₂ C → T / N < τstab →
    let Clam := fun lam => (linearGenerator G β₁ β₂ : Coeffs ν n m d).interp C lam
    (∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ (s s' : HVecPert (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
        (Θ Θ' : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m),
      Θ.Solves (Clam lam) T s → Θ'.Solves (Clam lam) T s' →
      Θ.cand.Dpi Θ'.cand ≤ K ^ 2 * (∑ a, ∫ ω, ((Θ.fwd a).X 0 ω - (Θ'.fwd a).X 0 ω) ^ 2 ∂P
        + (s' - s).pζ + (s' - s).normSq)) ∧
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ c : ℝ, 0 < c → c ≤ 1 - lam → 2 * K * Lhom L' T * c ≤ 1 →
    ∀ ξ : Fin n → Ω → ℝ, (∀ a, MemLp (ξ a) 2 P) →
      (∀ a, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] (ξ a)) →
      GridWPAt (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) (Clam lam) T ξ →
      GridWPAt (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) (Clam (lam + c)) T ξ

/-- Appendix A.3(iii), (A.14) ("`‖𝒬(Θ) − 𝒬(Θ′)‖_src ≤ L_hom‖Θ − Θ′‖_{𝒮_π}`, where `L_hom > 0`
depends only on `L′` and `T`"): there is a function `Lhom` of `(L', T)` for which `HomSourceLip`
holds, the squared form of (A.14) with `L_hom = Lhom(L', T)` under the hypotheses of
Theorem 3.5. -/
def app_wp_hom_source_lip : Prop :=
  ∃ Lhom : ℝ → ℝ → ℝ, HomSourceLip.{u, v, w} Lhom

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

/-- Appendix A.3(ii), the completeness of `𝒮_π` ("The admissibility constraints on `M` are
closed linear conditions in `L²`, so `𝒮_π` is complete"). Over grid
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

/-- Appendix A.3(iii), iterating Lemma A.1 ("Starting from `λ₀ = 0` and setting
`λ_{k+1} := λ_k + min{c⋆, 1 − λ_k}`, Lemma A.1 applies at every step and `λ_k = 1` after
`⌈1/c⋆⌉` steps"), the sequence in its closed form `λ_k = min(1, k c)`: for a step `c > 0` and a
property `WP` of the homotopy parameters (the well-posedness of `E_λ`) with `WP 0` and the
continuation step of Lemma A.1, `WP λ → WP (λ + c')` for every `λ ∈ [0, 1]` and
`c' ∈ (0, min(c, 1 − λ)]`: `WP` holds at `λᵢ = min(1, i c)` for every `i ≤ K = ⌈1/c⌉`, the steps
`λ_{i+1} − λᵢ`, `i < K`, lie in `(0, c]`, `λ_K = 1`, and `WP 1`. -/
def app_wp_finite_continuation : Prop :=
  ∀ c : ℝ, 0 < c → ∀ WP : ℝ → Prop, WP 0 →
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, WP lam →
      ∀ c' : ℝ, 0 < c' → c' ≤ min c (1 - lam) → WP (lam + c')) →
    WP 1 ∧ (∀ i : ℕ, i ≤ ⌈1 / c⌉₊ → WP (min 1 (i * c)))
      ∧ (∀ i : ℕ, i < ⌈1 / c⌉₊ → 0 < min 1 ((i + 1 : ℕ) * c) - min 1 (i * c)
        ∧ min 1 ((i + 1 : ℕ) * c) - min 1 (i * c) ≤ c)
      ∧ min 1 (⌈1 / c⌉₊ * c) = 1

end APosteriori.PaperSpec
