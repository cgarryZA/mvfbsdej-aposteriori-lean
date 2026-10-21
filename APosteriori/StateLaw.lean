/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.DiagonalLipschitzH
import MVFBSDEJ.Law.Projection
import APosteriori.WellPosedness.System.Tuple

/-!
# The state-law case

The a-posteriori paper recovers the state-law case by restricting the interior law argument to
`Law(X_s)`, the Wasserstein terms then being read on `P₂(ℝⁿ)`. The `X`-marginal
`μ ↦ μ^X`, the image of a law `μ ∈ P₂(H)` under `θ = (x, y, z, u) ↦ x`, is `1`-Lipschitz from the
Hilbert-norm 2-Wasserstein distance on `P₂(H)` to the Euclidean one on `P₂(ℝⁿ)`:

`W₂(μ^X, μ'^X) ≤ W₂(μ, μ')`,

since the projection does not increase the Hilbert norm `(|x|² + |y|² + |z|²_F + ‖u‖²)^{1/2}` and
pushes couplings of `μ, μ'` forward to couplings of `μ^X, μ'^X` of no larger cost. For a square
integrable random tuple `Θ`, `(Law Θ)^X = Law X`.

## Main definitions

* `projXH` — the projection of the tuple space onto its forward channel.
* `margX` — the `X`-marginal of a law of finite second moment on the tuple space.
* `ofStateLaw` — the coefficients `ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`.
* `StateLawLipschitz` — Assumption 2.3, interior, along the diagonal, with the Wasserstein term
  read on `P₂(ℝⁿ)` at the laws of the forward components.

## Main statements

* `norm_projXH_le`, `norm_projXH_le_norm_toL2` — the projection does not increase either norm.
* `w2P_margX_le_w2H` — `W₂(μ^X, μ'^X) ≤ W₂(μ, μ')`.
* `margX_lawP2` — `(Law Θ)^X = Law X`.
-/

open MeasureTheory Filter MVFBSDEJ.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

namespace APosteriori
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-! ### The `X`-marginal -/

section Marginal

/-- The projection `θ = (x, y, z, u) ↦ x` of the tuple space onto its forward channel, as a
continuous linear map. -/
noncomputable def projXH : TupleH ν n m d →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.fst ℝ _ _

/-- `projXH` reads the forward channel. -/
@[simp]
theorem projXH_apply (θ : TupleH ν n m d) : projXH θ = θ.1 :=
  rfl

/-- The projection onto the forward channel does not increase the maximum of the channel
norms. -/
theorem norm_projXH_le (θ : TupleH ν n m d) : ‖projXH θ‖ ≤ ‖θ‖ :=
  norm_fst_le θ

/-- The projection onto the forward channel does not increase the Hilbert norm
`(|x|² + |y|² + |z|²_F + ‖u‖²)^{1/2}`. -/
theorem norm_projXH_le_norm_toL2 (θ : TupleH ν n m d) : ‖projXH θ‖ ≤ ‖toL2 θ‖ := by
  have h : ‖projXH θ‖ ^ 2 ≤ ‖toL2 θ‖ ^ 2 := by
    rw [norm_toL2_sq, channelSq, projXH_apply]
    nlinarith [sq_nonneg ‖θ.2.1‖, sq_nonneg ‖θ.2.2.1‖, sq_nonneg ‖θ.2.2.2‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The projection onto the forward channel is measurable. -/
theorem measurable_projXH : Measurable (projXH : TupleH ν n m d → _) :=
  measurable_fst

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The `X`-marginal** `μ^X ∈ P₂(ℝⁿ)` of a law `μ` of finite second moment on the tuple space:
the image of `μ` under the projection onto the forward channel. -/
noncomputable def margX (μ : P2 (TupleH ν n m d)) : P2 (EuclideanSpace ℝ (Fin n)) :=
  μ.map measurable_projXH norm_projXH_le

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The law of `μ^X` is the image of the law of `μ` under the projection onto the forward
channel. -/
theorem margX_law (μ : P2 (TupleH ν n m d)) : (margX μ).law = μ.law.map projXH :=
  rfl

/-- **The `X`-marginal is `1`-Lipschitz for `W₂`**: `W₂(μ^X, μ'^X) ≤ W₂(μ, μ')`, with the
Euclidean `W₂` on `P₂(ℝⁿ)` and the Hilbert-norm `W₂` on `P₂(H)`. -/
theorem w2P_margX_le_w2H (μ μ' : P2 (TupleH ν n m d)) : w2P (margX μ) (margX μ') ≤ w2H μ μ' := by
  set p : TupleL2 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m × Fin d)) (Lp (EuclideanSpace ℝ (Fin m)) 2 ν) →
      EuclideanSpace ℝ (Fin n) := fun w => projXH (ofL2 w) with hp
  have hpm : Measurable p := measurable_projXH.comp measurable_ofL2
  have hlip : ∀ w w', ‖p w - p w'‖ ≤ ‖w - w'‖ := fun w w' => by
    have h := norm_projXH_le_norm_toL2 (ν := ν) (ofL2 w - ofL2 w')
    rwa [map_sub, toL2_sub, toL2_ofL2, toL2_ofL2] at h
  have hcomp : ∀ ρ : Measure (TupleH ν n m d), ρ.map projXH = (ρ.map toL2).map p := by
    intro ρ
    rw [Measure.map_map hpm measurable_toL2]
    rfl
  have h := w2_map_le_of_norm_sub_le hpm hlip (μ.law.map toL2) (μ'.law.map toL2)
    (w2sq_map_toL2_ne_top μ μ')
  rw [← hcomp, ← hcomp] at h
  exact h

/-- **The `X`-marginal of the law of a random tuple is the law of its forward component**: for
`Θ` square integrable, `(Law Θ)^X = Law X`. -/
theorem margX_lawP2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P) :
    margX (lawP2 P Θ) = lawP2 P fun ω => (Θ ω).1 := by
  have hX : MemLp (fun ω => (Θ ω).1) 2 P := hΘ.fst
  refine P2.ext_law ?_
  rw [margX_law, lawP2_law hΘ, lawP2_law hX, AEMeasurable.map_map_of_aemeasurable
    measurable_projXH.aemeasurable hΘ.aestronglyMeasurable.aemeasurable]
  rfl

/-- **The Wasserstein distance of the laws of the forward components**: for square-integrable
random tuples `Θ, Θ'`, `W₂(Law X, Law X') ≤ W₂(Law Θ, Law Θ')`. -/
theorem w2P_lawP2_fst_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ Θ' : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P)
    (hΘ' : MemLp Θ' 2 P) :
    w2P (lawP2 P fun ω => (Θ ω).1) (lawP2 P fun ω => (Θ' ω).1) ≤ w2H (lawP2 P Θ) (lawP2 P Θ') := by
  rw [← margX_lawP2 hΘ, ← margX_lawP2 hΘ']
  exact w2P_margX_le_w2H _ _

end Marginal

/-! ### Coefficients of the state law -/

section StateLaw

/-- **The coefficients of the state law**: from `b̃, σ̃, h̃, f̃` of time, a point of the tuple space
and a law of finite second moment on `ℝⁿ`, and a terminal function `g`, the coefficients
`ψ(t, θ, μ) = ψ̃(t, θ, μ^X)`, `ψ ∈ {b, σ, h, f}`, with terminal function `g`. -/
noncomputable def ofStateLaw [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)) :
    Coeffs ν n m d where
  b t θ μ := b t θ (margX μ)
  σ t θ μ := σ t θ (margX μ)
  h t θ μ := h t θ (margX μ)
  f t θ μ := f t θ (margX μ)
  g := g

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Assumption 2.3, interior, along the diagonal, in the state-law case**: for almost every
`t ∈ [0, T]` and any two strongly `ℱ_t`-measurable square-integrable tuples `Θ, Θ'` with forward
components `X, X'`, almost surely
`|δb̃| + |δσ̃|_F + ‖δh̃‖_{L²(ν)} + |δf̃|
  ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(Law X, Law X'))`,
the coefficients evaluated at `(Θ, Law X)` and `(Θ', Law X')` and `W₂` the Euclidean distance on
`P₂(ℝⁿ)`. -/
def StateLawLipschitz (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (P : Measure Ω)
    [IsProbabilityMeasure P] (T L : ℝ)
    (b : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n × Fin d))
    (h : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (f : ℝ → TupleH ν n m d → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ Θ Θ' : Ω → TupleH ν n m d,
    StronglyMeasurable[ℱ t] Θ → StronglyMeasurable[ℱ t] Θ' → MemLp Θ 2 P → MemLp Θ' 2 P →
    ∀ᵐ ω ∂P,
      ‖b t (Θ ω) (lawP2 P fun ω => (Θ ω).1) - b t (Θ' ω) (lawP2 P fun ω => (Θ' ω).1)‖
        + ‖σ t (Θ ω) (lawP2 P fun ω => (Θ ω).1) - σ t (Θ' ω) (lawP2 P fun ω => (Θ' ω).1)‖
        + ‖h t (Θ ω) (lawP2 P fun ω => (Θ ω).1) - h t (Θ' ω) (lawP2 P fun ω => (Θ' ω).1)‖
        + ‖f t (Θ ω) (lawP2 P fun ω => (Θ ω).1) - f t (Θ' ω) (lawP2 P fun ω => (Θ' ω).1)‖
      ≤ L * (tupleNorm (Θ ω - Θ' ω)
        + w2P (lawP2 P fun ω => (Θ ω).1) (lawP2 P fun ω => (Θ' ω).1))

end StateLaw

end APosteriori
