/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.StateLaw
import APosteriori.Spec.AssumptionC1
import APosteriori.Spec.Convention31
import APosteriori.TimeModulus

/-!
# The state-law case of the standing assumptions

The a-posteriori paper recovers the state-law case by restricting the interior law argument to
`Law(X_s)`, every result then holding with the Wasserstein terms defined on `P₂(ℝⁿ)`. For
`b̃, σ̃, h̃, f̃` of time, a point of `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)` and a law on `ℝⁿ`, the
coefficients are `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`, `μ^X` the `X`-marginal of `μ ∈ P₂(H)`. The
`X`-marginal is `1`-Lipschitz from the Hilbert-norm `W₂` on `P₂(H)` to the Euclidean `W₂` on
`P₂(ℝⁿ)`, and `(Law Θ)^X = Law X`. Hence the state-law forms of the hypotheses give the full-tuple
ones, with the same constants:

* the joint Borel measurability of §2.3, from that of `b̃, σ̃, h̃, f̃` on `[0, T] × H × P₂(ℝⁿ)`: the
  map `(t, θ, μ) ↦ (t, θ, μ^X)` is continuous;
* Assumption 2.2: the `X`-marginal of `δ₀` is `δ₀`;
* the interior bound of Assumption 2.3 at a fixed time, with `W₂(Law X, Law X')` on `P₂(ℝⁿ)`,
  gives it with `W₂(μ, μ')` on `P₂(H)`, and so Assumption 2.3 and the Lipschitz half of
  Convention 3.1 at the nodes;
* Assumption C.1 with `W₂` on `P₂(ℝⁿ)` gives it with `W₂` on `P₂(H)`;
* Assumption 6.4: the growth weight `1 + |θ|_H + W₂(μ^X, δ₀)` of the state-law modulus is at
  most `1 + |θ|_H + W₂(μ, δ₀)`, so the time modulus of `ψ` is at most that of `ψ̃`.

## Main definitions

* `StateLawBorel` — the joint Borel measurability of `b̃, σ̃, h̃, f̃` on `[0, T] × H × P₂(ℝⁿ)` and
  of `g` on `ℝⁿ × P₂(ℝⁿ)`.
* `StateLawLipschitzAt` — the interior bound of Assumption 2.3 at a fixed time with the
  Wasserstein term read on `P₂(ℝⁿ)` at the laws of the forward components.
* `StateLawOffDiagonal` — the interior bound of Assumption C.1 with `W₂` on `P₂(ℝⁿ)`.
* `coeffModulusSL`, `StateLawTimeRegular` — the time modulus (6.3) with the growth
  weight `1 + |θ|_H + W₂(ρ, δ₀)`, `ρ ∈ P₂(ℝⁿ)`, and Assumption 6.4 in the state-law case.

## Main statements

* `continuous_margX` — the `X`-marginal is continuous from `P₂(H)` to `P₂(ℝⁿ)`.
* `jointBorel_ofStateLaw` — the joint Borel measurability of §2.3 in the state-law case.
* `margX_dirac`, `originValues_ofStateLaw_iff` — Assumption 2.2 in the state-law case.
* `StateLawLipschitzAt.diagonalLipschitzHAt`, `StateLawLipschitzAt.lipInteriorAt` — the interior
  bound of Assumption 2.3 at a fixed time.
* `assumption23_ofStateLaw` — Assumption 2.3 in the state-law case.
* `assumptionC1_ofStateLaw` — Assumption C.1 in the state-law case.
* `coeffModulus_ofStateLaw_le`, `coeffTimeRegular_ofStateLaw` — Assumption 6.4 in the state-law
  case.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}

/-! ### The joint Borel measurability of §2.3 -/

section Borel

/-- **The `X`-marginal is continuous** from `P₂(H)` with the Hilbert-norm `W₂` to `P₂(ℝⁿ)` with
the Euclidean `W₂`; it is `1`-Lipschitz. -/
theorem lipschitzWith_margX :
    LipschitzWith 1 fun μ : TupleP2WH ν n m d => (margX μ.toP2).toP2W :=
  LipschitzWith.of_dist_le_mul fun μ μ' => by
    rw [NNReal.coe_one, one_mul, P2W.dist_toP2W]
    exact w2P_margX_le_w2H μ.toP2 μ'.toP2

/-- **The `X`-marginal is continuous** from `P₂(H)` with the Hilbert-norm `W₂` to `P₂(ℝⁿ)` with
the Euclidean `W₂`. -/
theorem continuous_margX :
    Continuous fun μ : TupleP2WH ν n m d => (margX μ.toP2).toP2W :=
  lipschitzWith_margX.continuous

/-- **The joint Borel measurability in the state-law case**: each of `(t, θ, ρ) ↦ ψ̃(t, θ, ρ)`,
`ψ ∈ {b, σ, h, f}`, is Borel measurable on `[0, T] × H × P₂(ℝⁿ)`, the jump coefficient as a map
into `L²(ν; ℝⁿ)`, and `(x, ρ) ↦ g(x, ρ)` is Borel measurable on `ℝⁿ × P₂(ℝⁿ)`, with `P₂(ℝⁿ)`
carrying the Euclidean 2-Wasserstein distance. -/
structure StateLawBorel (T : ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)) :
    Prop where
  /-- `b̃` is Borel measurable on `[0, T] × H × P₂(ℝⁿ)`. -/
  b_meas : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d
      × P2W (EuclideanSpace ℝ (Fin n))), borel (EuclideanSpace ℝ (Fin n))]
    fun p => b p.1 p.2.1 p.2.2.toP2
  /-- `σ̃` is Borel measurable on `[0, T] × H × P₂(ℝⁿ)`. -/
  σ_meas : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d
      × P2W (EuclideanSpace ℝ (Fin n))), borel (EuclideanSpace ℝ (Fin n × Fin d))]
    fun p => σ p.1 p.2.1 p.2.2.toP2
  /-- `h̃` is Borel measurable on `[0, T] × H × P₂(ℝⁿ)` into `L²(ν; ℝⁿ)`. -/
  h_meas : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d
      × P2W (EuclideanSpace ℝ (Fin n))), borel (Lp (EuclideanSpace ℝ (Fin n)) 2 ν)]
    fun p => h p.1 p.2.1 p.2.2.toP2
  /-- `f̃` is Borel measurable on `[0, T] × H × P₂(ℝⁿ)`. -/
  f_meas : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d
      × P2W (EuclideanSpace ℝ (Fin n))), borel (EuclideanSpace ℝ (Fin m))]
    fun p => f p.1 p.2.1 p.2.2.toP2
  /-- `g` is Borel measurable on `ℝⁿ × P₂(ℝⁿ)`. -/
  g_meas : Measurable[borel (EuclideanSpace ℝ (Fin n) × P2W (EuclideanSpace ℝ (Fin n))),
    borel (EuclideanSpace ℝ (Fin m))] fun p => g p.1 p.2.toP2

variable {b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d)}
  {h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {T : ℝ}

/-- The map `(t, θ, μ) ↦ (t, θ, μ^X)` from `[0, T] × H × P₂(H)` to `[0, T] × H × P₂(ℝⁿ)` is
Borel measurable, being continuous. -/
theorem measurable_margX_prod (T : ℝ) :
    Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
      borel (Set.Icc (0 : ℝ) T × TupleH ν n m d × P2W (EuclideanSpace ℝ (Fin n)))]
      fun p => (p.1, p.2.1, (margX p.2.2.toP2).toP2W) :=
  Continuous.borel_measurable (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_margX.comp (continuous_snd.comp continuous_snd))))

/-- **The joint Borel measurability of §2.3 in the state-law case**: if `b̃, σ̃, h̃, f̃` are Borel
measurable on `[0, T] × H × P₂(ℝⁿ)` and `g` on `ℝⁿ × P₂(ℝⁿ)`, the coefficients
`ψ(t, θ, μ) = ψ̃(t, θ, μ^X)` satisfy the joint Borel measurability of §2.3 on `[0, T] × H × P₂(H)`.
-/
theorem jointBorel_ofStateLaw (hB : StateLawBorel T b σ h f g) :
    Spec.JointBorel T (ofStateLaw b σ h f g) where
  b_meas := hB.b_meas.comp (measurable_margX_prod T)
  σ_meas := hB.σ_meas.comp (measurable_margX_prod T)
  h_meas := hB.h_meas.comp (measurable_margX_prod T)
  f_meas := hB.f_meas.comp (measurable_margX_prod T)
  g_meas := hB.g_meas

end Borel

/-! ### Assumption 2.2 -/

section Origin

variable {b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d)}
  {h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {T : ℝ}

/-- **The `X`-marginal of a Dirac mass** is the Dirac mass at the forward channel. -/
theorem margX_dirac (θ : TupleH ν n m d) : margX (P2.dirac θ) = P2.dirac θ.1 :=
  P2.ext_law (Measure.map_dirac' measurable_projXH θ)

/-- **Assumption 2.2 in the state-law case**: the origin values of the coefficients
`ψ(t, θ, μ) = ψ̃(t, θ, μ^X)` are those of `ψ̃` at the origin and `δ₀ ∈ P₂(ℝⁿ)`, so they lie in
`L²(0, T)` exactly when those of `ψ̃` do. -/
theorem originValues_ofStateLaw_iff :
    Spec.OriginValues T (ofStateLaw b σ h f g)
      ↔ MemLp (fun t => b t 0 (P2.dirac 0)) 2 (volume.restrict (Set.Ioo 0 T))
        ∧ MemLp (fun t => σ t 0 (P2.dirac 0)) 2 (volume.restrict (Set.Ioo 0 T))
        ∧ MemLp (fun t => h t 0 (P2.dirac 0)) 2 (volume.restrict (Set.Ioo 0 T))
        ∧ MemLp (fun t => f t 0 (P2.dirac 0)) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have e : margX (P2.dirac (0 : TupleH ν n m d)) = P2.dirac 0 := margX_dirac 0
  constructor
  · rintro ⟨hb, hσ, hh, hf⟩
    simp only [ofStateLaw, e] at hb hσ hh hf
    exact ⟨hb, hσ, hh, hf⟩
  · rintro ⟨hb, hσ, hh, hf⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa only [ofStateLaw, e]

end Origin

/-! ### Assumption 2.3 and Convention 3.1 -/

section Lipschitz

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Assumption 2.3, interior, at the time `t`, in the state-law case**: for any two strongly
`ℱ_t`-measurable square-integrable tuples `Θ, Θ'` with forward components `X, X'`, almost surely
`|δb̃| + |δσ̃|_F + ‖δh̃‖_{L²(ν)} + |δf̃|
  ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(Law X, Law X'))`,
the coefficients evaluated at `t` and at `(Θ, Law X)`, `(Θ', Law X')`, and `W₂` the Euclidean
distance on `P₂(ℝⁿ)`. -/
def StateLawLipschitzAt (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (t L : ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∀ Θ Θ' : Ω → TupleH ν n m d,
    StronglyMeasurable[ℱ t] Θ → StronglyMeasurable[ℱ t] Θ' → MemLp Θ 2 P → MemLp Θ' 2 P →
    ∀ᵐ ω ∂P,
      ‖b t (Θ ω) (lawP2 P fun ω => (Θ ω).1) - b t (Θ' ω) (lawP2 P fun ω => (Θ' ω).1)‖
        + ‖σ t (Θ ω) (lawP2 P fun ω => (Θ ω).1) - σ t (Θ' ω) (lawP2 P fun ω => (Θ' ω).1)‖
        + ‖h t (Θ ω) (lawP2 P fun ω => (Θ ω).1) - h t (Θ' ω) (lawP2 P fun ω => (Θ' ω).1)‖
        + ‖f t (Θ ω) (lawP2 P fun ω => (Θ ω).1) - f t (Θ' ω) (lawP2 P fun ω => (Θ' ω).1)‖
      ≤ L * (tupleNorm (Θ ω - Θ' ω)
        + w2P (lawP2 P fun ω => (Θ ω).1) (lawP2 P fun ω => (Θ' ω).1))

variable {b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d)}
  {h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
  {T L t α β₁ β₂ : ℝ} {N : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The diagonal state-law condition is the fixed-time one for almost every time. -/
theorem stateLawLipschitz_iff_ae_at :
    StateLawLipschitz ℱ P T L b σ h f
      ↔ ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), StateLawLipschitzAt ℱ P t L b σ h f :=
  Iff.rfl

/-- **The state-law case of Assumption 2.3 at a fixed time**: if `b̃, σ̃, h̃, f̃` satisfy the
interior bound at the time `t` with the Wasserstein term read on `P₂(ℝⁿ)` at the laws of the
forward components, with constant `L ≥ 0`, then the coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`
satisfy it at `t` with the Hilbert-norm `W₂` on `P₂(H)`, with the same constant. -/
theorem StateLawLipschitzAt.diagonalLipschitzHAt (hL : 0 ≤ L)
    (hS : StateLawLipschitzAt ℱ P t L b σ h f) :
    DiagonalLipschitzHAt ℱ P t L (ofStateLaw b σ h f g) := by
  intro Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  filter_upwards [hS Θ Θ' hΘ hΘ' hΘ2 hΘ2'] with ω hω
  have hw := w2P_lawP2_fst_le hΘ2 hΘ2'
  simp only [ofStateLaw, margX_lawP2 hΘ2, margX_lawP2 hΘ2']
  refine hω.trans (mul_le_mul_of_nonneg_left ?_ hL)
  linarith

/-- **The state-law case of the interior bound of Assumption 2.3 at a fixed time**, over the
diagonal `𝒟_t`, with the Hilbert-norm `W₂` on `P₂(H)` and the same constant `L ≥ 0`. -/
theorem StateLawLipschitzAt.lipInteriorAt (hL : 0 ≤ L)
    (hS : StateLawLipschitzAt ℱ P t L b σ h f) :
    Spec.LipInteriorAt ℱ P t L (ofStateLaw b σ h f g) :=
  Spec.lipInteriorAt_iff_diagonalLipschitzHAt.mpr (hS.diagonalLipschitzHAt hL)

/-- **Assumption 2.3 in the state-law case**: the state-law interior bound for almost every
`t ∈ [0, T]` with `L ≥ 0` and the terminal bound of Assumption 2.3 of `g` give Assumption 2.3 for
the coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`, with the same constant. -/
theorem assumption23_ofStateLaw (hL : 0 ≤ L) (hS : StateLawLipschitz ℱ P T L b σ h f)
    (hT : Spec.LipTerminal ℱ P T L g) :
    Spec.Assumption23 ℱ P T L (ofStateLaw b σ h f g) where
  nonneg := hL
  interior := by
    filter_upwards [stateLawLipschitz_iff_ae_at.mp hS] with t ht
    exact ht.lipInteriorAt hL
  terminal := hT

end Lipschitz

/-! ### Assumption C.1 -/

section OffDiagonal

/-- **The interior bound of Assumption C.1 in the state-law case**: for every `t ∈ [0, T]`, every
point `θ ∈ H` and all laws `ρ, ρ' ∈ P₂(ℝⁿ)`, `‖ψ̃(t, θ, ρ) − ψ̃(t, θ, ρ')‖ ≤ L_μ W₂(ρ, ρ')`,
`ψ ∈ {b, σ, h, f}`, with the Euclidean `W₂` on `P₂(ℝⁿ)`. -/
structure StateLawOffDiagonal (T Lμ : ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)) :
    Prop where
  /-- The drift. -/
  b : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))),
    ‖b t θ ρ - b t θ ρ'‖ ≤ Lμ * w2P ρ ρ'
  /-- The diffusion. -/
  σ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))),
    ‖σ t θ ρ - σ t θ ρ'‖ ≤ Lμ * w2P ρ ρ'
  /-- The jump coefficient. -/
  h : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))),
    ‖h t θ ρ - h t θ ρ'‖ ≤ Lμ * w2P ρ ρ'
  /-- The driver. -/
  f : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (θ : TupleH ν n m d) (ρ ρ' : P2 (EuclideanSpace ℝ (Fin n))),
    ‖f t θ ρ - f t θ ρ'‖ ≤ Lμ * w2P ρ ρ'

variable {b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d)}
  {h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {T Lμ : ℝ}

/-- **Assumption C.1 in the state-law case**: the state-law interior bound with `L_μ ≥ 0` and the
terminal bound of `g` give Assumption C.1 for the coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`, with
the Hilbert-norm `W₂` on `P₂(H)` and the same constant. -/
theorem assumptionC1_ofStateLaw (hLμ : 0 ≤ Lμ) (hS : StateLawOffDiagonal T Lμ b σ h f)
    (hg : TerminalOffDiagonalLawLipschitz g Lμ) :
    Spec.AssumptionC1 T Lμ (ofStateLaw b σ h f g) where
  interior :=
    { b := fun t ht θ μ ϱ => (hS.b t ht θ (margX μ) (margX ϱ)).trans
        (mul_le_mul_of_nonneg_left (w2P_margX_le_w2H μ ϱ) hLμ)
      σ := fun t ht θ μ ϱ => (hS.σ t ht θ (margX μ) (margX ϱ)).trans
        (mul_le_mul_of_nonneg_left (w2P_margX_le_w2H μ ϱ) hLμ)
      h := fun t ht θ μ ϱ => (hS.h t ht θ (margX μ) (margX ϱ)).trans
        (mul_le_mul_of_nonneg_left (w2P_margX_le_w2H μ ϱ) hLμ)
      f := fun t ht θ μ ϱ => (hS.f t ht θ (margX μ) (margX ϱ)).trans
        (mul_le_mul_of_nonneg_left (w2P_margX_le_w2H μ ϱ) hLμ) }
  terminal := hg

end OffDiagonal

/-! ### Assumption 6.4 -/

section TimeRegular

/-- **The time modulus of one coefficient in the state-law case**: the supremum over
`s, t ∈ [0, T]` with `|t − s| ≤ τ`, over `θ ∈ H` and over `ρ ∈ P₂(ℝⁿ)` of
`‖ψ̃(t, θ, ρ) − ψ̃(s, θ, ρ)‖ / (1 + |θ|_H + W₂(ρ, δ₀))`, with the Euclidean `W₂` on `P₂(ℝⁿ)`. -/
noncomputable def coeffModulusSL {W : Type*} [NormedAddCommGroup W] (T : ℝ)
    (ψ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → W) (τ : ℝ) : ℝ≥0∞ :=
  ⨆ (t ∈ Set.Icc (0 : ℝ) T) (s ∈ Set.Icc (0 : ℝ) T) (_ : |t - s| ≤ τ) (θ : TupleH ν n m d)
    (ρ : P2 (EuclideanSpace ℝ (Fin n))),
    ENNReal.ofReal (‖ψ t θ ρ - ψ s θ ρ‖ / (1 + ‖toL2 θ‖ + w2P ρ (P2.dirac 0)))

/-- **Assumption 6.4 in the state-law case**: the maximum over `ψ ∈ {b, σ, h, f}` of the
state-law time moduli of `ψ̃` vanishes as `τ → 0⁺`. -/
def StateLawTimeRegular (T : ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  Tendsto (fun τ => max (max (coeffModulusSL T b τ) (coeffModulusSL T σ τ))
    (max (coeffModulusSL T h τ) (coeffModulusSL T f τ))) (𝓝[>] 0) (𝓝 0)

variable {b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
  {σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d)}
  {h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
  {T τ : ℝ}

/-- The state-law growth weight at the `X`-marginal is at most the growth weight:
`1 + |θ|_H + W₂(μ^X, δ₀) ≤ 1 + |θ|_H + W₂(μ, δ₀)`. -/
theorem growthWeight_margX_le (θ : TupleH ν n m d) (μ : P2 (TupleH ν n m d)) :
    1 + ‖toL2 θ‖ + w2P (margX μ) (P2.dirac 0) ≤ growthWeight θ μ := by
  have h := w2P_margX_le_w2H μ (P2.dirac 0)
  rw [margX_dirac] at h
  unfold growthWeight
  simp only [Prod.fst_zero] at h
  linarith

/-- **The time modulus of `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)` is at most the state-law modulus of
`ψ̃`.** -/
theorem coeffModulus_ofStateLaw_le {W : Type*} [NormedAddCommGroup W]
    (ψ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → W) :
    coeffModulus T (fun t θ μ => ψ t θ (margX μ)) τ ≤ coeffModulusSL T ψ τ := by
  refine iSup₂_le fun t ht => iSup₂_le fun s hs => iSup_le fun hts => iSup₂_le fun θ μ => ?_
  have hpos : 0 < 1 + ‖toL2 θ‖ + w2P (margX μ) (P2.dirac 0) := by
    have := norm_nonneg (toL2 θ)
    have := w2P_nonneg (margX μ) (P2.dirac 0)
    linarith
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (norm_nonneg _) hpos
    (growthWeight_margX_le θ μ))).trans ?_
  exact le_iSup₂_of_le t ht <| le_iSup₂_of_le s hs <| le_iSup_of_le hts <|
    le_iSup₂_of_le (f := fun (θ : TupleH ν n m d) (ρ : P2 (EuclideanSpace ℝ (Fin n))) =>
      ENNReal.ofReal (‖ψ t θ ρ - ψ s θ ρ‖ / (1 + ‖toL2 θ‖ + w2P ρ (P2.dirac 0)))) θ (margX μ)
      le_rfl

/-- **Assumption 6.4 in the state-law case**: if the state-law time moduli of `b̃, σ̃, h̃, f̃`
vanish as `τ → 0⁺`, the coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)` satisfy Assumption 6.4. -/
theorem coeffTimeRegular_ofStateLaw (hS : StateLawTimeRegular T b σ h f) :
    CoeffTimeRegular T (ofStateLaw b σ h f g) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ => zero_le)
    fun _ => timeModulus_le
      ((coeffModulus_ofStateLaw_le b).trans (le_max_of_le_left (le_max_left _ _)))
      ((coeffModulus_ofStateLaw_le σ).trans (le_max_of_le_left (le_max_right _ _)))
      ((coeffModulus_ofStateLaw_le h).trans (le_max_of_le_right (le_max_left _ _)))
      ((coeffModulus_ofStateLaw_le f).trans (le_max_of_le_right (le_max_right _ _)))

end TimeRegular

end APosteriori
