/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.FrozenLaw.Limit
import APosteriori.FrozenLaw.Coupling

/-!
# Pointwise conditions for the coefficients with a frozen law

Assumptions 2.3 and 2.5 constrain the coefficients along pairs of random elements and their laws.
For the coefficients frozen at a time `t`, a law `μ` on the tuple space and a law `ρ` on `ℝⁿ`, they
give the Lipschitz and the `G`-monotonicity inequalities at every pair of points, with the same
constants. The frozen coefficients agree with `(b, σ, h, f)(t, ·, μ)` almost everywhere under `μ`
and with `g(·, ρ)` almost everywhere under `ρ`.

## Main definitions

* `PointwiseHyps` — the pointwise conditions at every time and every pair of laws.
* `frozenAt C t μ ρ` — the coefficients frozen at `t`, `μ` and `ρ`.

## Main statements

* `pointwiseHyps_frozenAt` — the frozen coefficients satisfy the pointwise conditions.
* `CouplingLipAt.ae_freeze_eq`, `ae_freeze_g_eq` — the almost everywhere identities.
* `CouplingLipAt.sum_norm_freeze_zero_le`, `norm_freeze_g_zero_le` — the origin values.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  APosteriori.WellPosedness APosteriori.WellPosedness.System

namespace APosteriori.FrozenLaw
open MVFBSDEJ APosteriori

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The interior pairing is continuous in the differences of the coefficients. -/
theorem tendsto_interiorPairing {HX HY HZX HZY HUX HUY : Type*}
    [NormedAddCommGroup HX] [InnerProductSpace ℝ HX] [CompleteSpace HX]
    [NormedAddCommGroup HY] [InnerProductSpace ℝ HY] [CompleteSpace HY]
    [NormedAddCommGroup HZX] [InnerProductSpace ℝ HZX] [CompleteSpace HZX]
    [NormedAddCommGroup HZY] [InnerProductSpace ℝ HZY] [CompleteSpace HZY]
    [NormedAddCommGroup HUX] [InnerProductSpace ℝ HUX] [CompleteSpace HUX]
    [NormedAddCommGroup HUY] [InnerProductSpace ℝ HUY] [CompleteSpace HUY]
    (A : HX →L[ℝ] HY) (AZ : HZX →L[ℝ] HZY) (AU : HUX →L[ℝ] HUY) {xb : ℕ → HX} {xσ : ℕ → HZX}
    {xh : ℕ → HUX} {xf : ℕ → HY} {b : HX} {σ : HZX} {h : HUX} {f : HY}
    (hb : Tendsto xb atTop (𝓝 b)) (hσ : Tendsto xσ atTop (𝓝 σ)) (hh : Tendsto xh atTop (𝓝 h))
    (hf : Tendsto xf atTop (𝓝 f)) (x : HX) (y : HY) (z : HZY) (u : HUY) :
    Tendsto (fun k => interiorPairing A AZ AU ⟨x, y, z, u, xb k, xσ k, xh k, xf k⟩) atTop
      (𝓝 (interiorPairing A AZ AU ⟨x, y, z, u, b, σ, h, f⟩)) := by
  have h1 : Tendsto (fun k => inner ℝ (xb k) (ContinuousLinearMap.adjoint A y)) atTop
      (𝓝 (inner ℝ b (ContinuousLinearMap.adjoint A y))) := hb.inner tendsto_const_nhds
  have h2 : Tendsto (fun k => inner ℝ (xσ k) (ContinuousLinearMap.adjoint AZ z)) atTop
      (𝓝 (inner ℝ σ (ContinuousLinearMap.adjoint AZ z))) := hσ.inner tendsto_const_nhds
  have h3 : Tendsto (fun k => inner ℝ (-xf k) (A x)) atTop (𝓝 (inner ℝ (-f) (A x))) :=
    hf.neg.inner tendsto_const_nhds
  have h4 : Tendsto (fun k => inner ℝ (xh k) (ContinuousLinearMap.adjoint AU u)) atTop
      (𝓝 (inner ℝ h (ContinuousLinearMap.adjoint AU u))) := hh.inner tendsto_const_nhds
  exact ((h1.add h2).add h3).add h4

/-- **The pointwise conditions**: at every time, every pair of points and every pair of laws, the
coefficients are Lipschitz in the point with the constant `L` and `G`-monotone with the constants
`α, β₁, β₂`. -/
structure PointwiseHyps (G : Matrix (Fin m) (Fin n) ℝ) (L α β₁ β₂ : ℝ) (C : Coeffs ν n m d) :
    Prop where
  lip : ∀ t θ θ' μ μ', ‖C.b t θ μ - C.b t θ' μ'‖ + ‖C.σ t θ μ - C.σ t θ' μ'‖
      + ‖C.h t θ μ - C.h t θ' μ'‖ + ‖C.f t θ μ - C.f t θ' μ'‖ ≤ L * tupleNorm (θ - θ')
  mono : ∀ t θ θ' μ μ', interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' μ μ')
      ≤ dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff C t θ θ' μ μ')
  lip_g : ∀ x x' ρ ρ', ‖C.g x ρ - C.g x' ρ'‖ ≤ L * ‖x - x'‖
  mono_g : ∀ x x' ρ ρ',
    α * ‖GX G (x - x')‖ ^ 2 ≤ inner ℝ (C.g x ρ - C.g x' ρ') (GX G (x - x'))

theorem lawDist_w2P {n : ℕ} :
    LawDist (w2P : P2 (EuclideanSpace ℝ (Fin n)) → P2 (EuclideanSpace ℝ (Fin n)) → ℝ) where
  comm := w2P_comm
  triangle := w2P_triangle
  nonneg := w2P_nonneg
  le_w2P := ⟨1, zero_le_one, fun _ _ => (one_mul _).ge⟩

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The coefficients frozen** at the time `t`, the law `μ` of the tuple and the terminal law
`ρ`. -/
noncomputable def frozenAt (C : Coeffs ν n m d) (t : ℝ) (μ : P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) : Coeffs ν n m d where
  b _ θ _ := freeze (C.b t) μ θ
  σ _ θ _ := freeze (C.σ t) μ θ
  h _ θ _ := freeze (C.h t) μ θ
  f _ θ _ := freeze (C.f t) μ θ
  g x _ := freeze C.g ρ x

theorem lawDist_w2H :
    LawDist (w2H : P2 (TupleH ν n m d) → P2 (TupleH ν n m d) → ℝ) where
  comm μ μ' := by rw [← P2WH.dist_toP2WH, ← P2WH.dist_toP2WH, dist_comm]
  triangle μ μ' μ'' := by
    rw [← P2WH.dist_toP2WH, ← P2WH.dist_toP2WH, ← P2WH.dist_toP2WH]
    exact dist_triangle _ _ _
  nonneg := w2H_nonneg
  le_w2P := ⟨2, zero_le_two, w2H_le_two_mul_w2P⟩

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem tupleNorm_zero' : tupleNorm (0 : TupleH ν n m d) = 0 := by simp [tupleNorm]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem continuous_tupleNorm' : Continuous (tupleNorm : TupleH ν n m d → ℝ) := by
  unfold tupleNorm
  fun_prop

variable {t L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}

namespace CouplingLipAt

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The Lipschitz condition of the drift. -/
theorem b (h : CouplingLipAt t L C) : CouplingLip (C.b t) L tupleNorm w2H := fun μ μ' γ hγ =>
  (h μ μ' γ hγ).mono fun p hp => by
    linarith [norm_nonneg (C.σ t p.1 μ - C.σ t p.2 μ'), norm_nonneg (C.h t p.1 μ - C.h t p.2 μ'),
      norm_nonneg (C.f t p.1 μ - C.f t p.2 μ')]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The Lipschitz condition of the diffusion. -/
theorem σ (h : CouplingLipAt t L C) : CouplingLip (C.σ t) L tupleNorm w2H := fun μ μ' γ hγ =>
  (h μ μ' γ hγ).mono fun p hp => by
    linarith [norm_nonneg (C.b t p.1 μ - C.b t p.2 μ'), norm_nonneg (C.h t p.1 μ - C.h t p.2 μ'),
      norm_nonneg (C.f t p.1 μ - C.f t p.2 μ')]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The Lipschitz condition of the jump coefficient. -/
theorem h (h : CouplingLipAt t L C) : CouplingLip (C.h t) L tupleNorm w2H := fun μ μ' γ hγ =>
  (h μ μ' γ hγ).mono fun p hp => by
    linarith [norm_nonneg (C.b t p.1 μ - C.b t p.2 μ'), norm_nonneg (C.σ t p.1 μ - C.σ t p.2 μ'),
      norm_nonneg (C.f t p.1 μ - C.f t p.2 μ')]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The Lipschitz condition of the driver. -/
theorem f (h : CouplingLipAt t L C) : CouplingLip (C.f t) L tupleNorm w2H := fun μ μ' γ hγ =>
  (h μ μ' γ hγ).mono fun p hp => by
    linarith [norm_nonneg (C.b t p.1 μ - C.b t p.2 μ'), norm_nonneg (C.σ t p.1 μ - C.σ t p.2 μ'),
      norm_nonneg (C.h t p.1 μ - C.h t p.2 μ')]

/-- **The frozen interior coefficients are limits** of the coefficients along the mixtures. -/
theorem tendsto (h : CouplingLipAt t L C) (hL : 0 ≤ L) (μ : P2 (TupleH ν n m d))
    (θ : TupleH ν n m d) :
    Tendsto (fun k => C.b t θ (dirMix μ θ k)) atTop (𝓝 (freeze (C.b t) μ θ))
      ∧ Tendsto (fun k => C.σ t θ (dirMix μ θ k)) atTop (𝓝 (freeze (C.σ t) μ θ))
      ∧ Tendsto (fun k => C.h t θ (dirMix μ θ k)) atTop (𝓝 (freeze (C.h t) μ θ))
      ∧ Tendsto (fun k => C.f t θ (dirMix μ θ k)) atTop (𝓝 (freeze (C.f t) μ θ)) :=
  ⟨h.b.tendsto_freeze lawDist_w2H hL tupleNorm_zero' μ θ,
    h.σ.tendsto_freeze lawDist_w2H hL tupleNorm_zero' μ θ,
    h.h.tendsto_freeze lawDist_w2H hL tupleNorm_zero' μ θ,
    h.f.tendsto_freeze lawDist_w2H hL tupleNorm_zero' μ θ⟩

/-- **The frozen interior coefficients are Lipschitz at every pair of points**, with the constant
`L` for the sum of the four differences. -/
theorem sum_norm_freeze_sub_le (h : CouplingLipAt t L C) (hL : 0 ≤ L) (μ : P2 (TupleH ν n m d))
    (θ θ' : TupleH ν n m d) :
    ‖freeze (C.b t) μ θ - freeze (C.b t) μ θ'‖ + ‖freeze (C.σ t) μ θ - freeze (C.σ t) μ θ'‖
        + ‖freeze (C.h t) μ θ - freeze (C.h t) μ θ'‖
        + ‖freeze (C.f t) μ θ - freeze (C.f t) μ θ'‖ ≤ L * tupleNorm (θ - θ') := by
  obtain ⟨hb, hσ, hh, hf⟩ := h.tendsto hL μ θ
  obtain ⟨hb', hσ', hh', hf'⟩ := h.tendsto hL μ θ'
  have h1 := (((hb.sub hb').norm.add (hσ.sub hσ').norm).add (hh.sub hh').norm).add
    (hf.sub hf').norm
  have h2 : Tendsto (fun k => L * (tupleNorm (θ - θ')
      + (w2H (dirMix μ θ k) μ + w2H (dirMix μ θ' k) μ))) atTop
      (𝓝 (L * (tupleNorm (θ - θ') + (0 + 0)))) :=
    (((lawDist_w2H.tendsto_dirMix μ θ).add (lawDist_w2H.tendsto_dirMix μ θ')).const_add _).const_mul
      L
  rw [add_zero, add_zero] at h2
  refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
  refine (of_forall_coupling_of_atoms (h (dirMix μ θ k) (dirMix μ θ' k))
    (dirMix_law_singleton_ne_zero μ θ k) (dirMix_law_singleton_ne_zero μ θ' k)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hL
  exact (lawDist_w2H.triangle _ μ _).trans_eq (by rw [lawDist_w2H.comm μ])

/-- **The frozen interior coefficients agree with the coefficients at `μ`** almost everywhere under
`μ`. -/
theorem ae_freeze_eq (h : CouplingLipAt t L C) (hL : 0 ≤ L) (μ : P2 (TupleH ν n m d)) :
    ∀ᵐ θ ∂μ.law, freeze (C.b t) μ θ = C.b t θ μ ∧ freeze (C.σ t) μ θ = C.σ t θ μ
      ∧ freeze (C.h t) μ θ = C.h t θ μ ∧ freeze (C.f t) μ θ = C.f t θ μ := by
  filter_upwards [h.b.ae_freeze_eq lawDist_w2H hL tupleNorm_zero' continuous_tupleNorm' μ,
    h.σ.ae_freeze_eq lawDist_w2H hL tupleNorm_zero' continuous_tupleNorm' μ,
    h.h.ae_freeze_eq lawDist_w2H hL tupleNorm_zero' continuous_tupleNorm' μ,
    h.f.ae_freeze_eq lawDist_w2H hL tupleNorm_zero' continuous_tupleNorm' μ] with θ h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **The frozen interior coefficients against the values at a Dirac mass.** -/
theorem sum_norm_freeze_sub_dirac_le (h : CouplingLipAt t L C) (hL : 0 ≤ L)
    (μ : P2 (TupleH ν n m d)) (θ θ' : TupleH ν n m d) :
    ‖freeze (C.b t) μ θ - C.b t θ' (P2.dirac θ')‖ + ‖freeze (C.σ t) μ θ - C.σ t θ' (P2.dirac θ')‖
        + ‖freeze (C.h t) μ θ - C.h t θ' (P2.dirac θ')‖
        + ‖freeze (C.f t) μ θ - C.f t θ' (P2.dirac θ')‖
      ≤ L * (tupleNorm (θ - θ') + w2H μ (P2.dirac θ')) := by
  obtain ⟨hb, hσ, hh, hf⟩ := h.tendsto hL μ θ
  have h1 := (((hb.sub_const (C.b t θ' (P2.dirac θ'))).norm.add
    (hσ.sub_const (C.σ t θ' (P2.dirac θ'))).norm).add
    (hh.sub_const (C.h t θ' (P2.dirac θ'))).norm).add (hf.sub_const (C.f t θ' (P2.dirac θ'))).norm
  have h2 : Tendsto (fun k => L * (tupleNorm (θ - θ')
      + (w2H (dirMix μ θ k) μ + w2H μ (P2.dirac θ')))) atTop
      (𝓝 (L * (tupleNorm (θ - θ') + (0 + w2H μ (P2.dirac θ'))))) :=
    (((lawDist_w2H.tendsto_dirMix μ θ).add_const _).const_add _).const_mul L
  rw [zero_add] at h2
  refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
  have hd : (P2.dirac θ').law {θ'} ≠ 0 := by
    rw [show (P2.dirac θ').law = Measure.dirac θ' from rfl,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact one_ne_zero
  refine (of_forall_coupling_of_atoms (h (dirMix μ θ k) (P2.dirac θ'))
    (dirMix_law_singleton_ne_zero μ θ k) hd).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right (lawDist_w2H.triangle _ _ _) _) hL

/-- **The frozen interior coefficients at the origin**:
`Σ_ψ ‖ψ̂(0)‖ ≤ Σ_ψ ‖ψ(t, 0, δ₀)‖ + L W₂(μ, δ₀)`. -/
theorem sum_norm_freeze_zero_le (h : CouplingLipAt t L C) (hL : 0 ≤ L)
    (μ : P2 (TupleH ν n m d)) :
    ‖freeze (C.b t) μ 0‖ + ‖freeze (C.σ t) μ 0‖ + ‖freeze (C.h t) μ 0‖ + ‖freeze (C.f t) μ 0‖
      ≤ ‖C.b t 0 (P2.dirac 0)‖ + ‖C.σ t 0 (P2.dirac 0)‖ + ‖C.h t 0 (P2.dirac 0)‖
        + ‖C.f t 0 (P2.dirac 0)‖ + L * w2H μ (P2.dirac 0) := by
  have h1 := h.sum_norm_freeze_sub_dirac_le hL μ 0 0
  rw [sub_self, tupleNorm_zero', zero_add] at h1
  linarith [norm_le_insert' (freeze (C.b t) μ 0) (C.b t 0 (P2.dirac 0)),
    norm_le_insert' (freeze (C.σ t) μ 0) (C.σ t 0 (P2.dirac 0)),
    norm_le_insert' (freeze (C.h t) μ 0) (C.h t 0 (P2.dirac 0)),
    norm_le_insert' (freeze (C.f t) μ 0) (C.f t 0 (P2.dirac 0))]

end CouplingLipAt

/-- **The frozen interior coefficients are `G`-monotone at every pair of points**, with the same
constants. Under the coupling `(1 − 1/(k+1)) (id, id)_# μ + δ_{(θ, θ')}/(k+1)` of the two mixtures
the pairing and the dissipation vanish on the diagonal part. -/
theorem interiorPairing_frozenAt_le (hl : CouplingLipAt t L C) (hL : 0 ≤ L)
    (hm : CouplingMonoAt t G β₁ β₂ C) (μ : P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) (s : ℝ) (θ θ' : TupleH ν n m d)
    (η η' : P2 (TupleH ν n m d)) :
    interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff (frozenAt C t μ ρ) s θ θ' η η')
      ≤ dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
        (diagDiff (frozenAt C t μ ρ) s θ θ' η η') := by
  obtain ⟨hb, hσ, hh, hf⟩ := hl.tendsto hL μ θ
  obtain ⟨hb', hσ', hh', hf'⟩ := hl.tendsto hL μ θ'
  have h1 := tendsto_interiorPairing (GX G) (GZ G) (GU G ν) (hb.sub hb') (hσ.sub hσ')
    (hh.sub hh') (hf.sub hf') (θ.1 - θ'.1) (θ.2.1 - θ'.2.1) (θ.2.2.1 - θ'.2.2.1)
    (θ.2.2.2 - θ'.2.2.2)
  refine le_of_tendsto' h1 fun k => ?_
  refine le_of_integral_mix_dirac_le
    (f := fun p => interiorPairing (GX G) (GZ G) (GU G ν)
      (diagDiff C t p.1 p.2 (dirMix μ θ k) (dirMix μ θ' k)))
    (g := fun p => dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
      (diagDiff C t p.1 p.2 (dirMix μ θ k) (dirMix μ θ' k)))
    (fun x => by simp [interiorPairing, diagDiff]) (fun x => by simp [dissipation, diagDiff])
    (t := 1 / ((k : ℝ) + 1)) (by positivity) μ.law θ θ' ?_
  exact hm _ _ _ (isCoupling_mix_dirac _ μ.law θ θ')

/-! ### The terminal function -/

section Terminal

variable {ρ : P2 (EuclideanSpace ℝ (Fin n))}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The frozen terminal function is `G`-monotone at every pair of points.** -/
theorem le_inner_freeze_g (hl : CouplingTerminalLipschitz L C.g) (hL : 0 ≤ L)
    (hm : CouplingTerminalMono25 G α C.g) (x x' : EuclideanSpace ℝ (Fin n)) :
    α * ‖GX G (x - x')‖ ^ 2 ≤ inner ℝ (freeze C.g ρ x - freeze C.g ρ x') (GX G (x - x')) := by
  have hl' : CouplingLip C.g L (‖·‖) w2P := hl
  have h1 := ((hl'.tendsto_freeze lawDist_w2P hL norm_zero ρ x).sub
    (hl'.tendsto_freeze lawDist_w2P hL norm_zero ρ x')).inner
    (tendsto_const_nhds (x := GX G (x - x')) (f := atTop (α := ℕ))) (𝕜 := ℝ)
  refine ge_of_tendsto' h1 fun k => ?_
  refine le_of_integral_mix_dirac_le (f := fun p => α * ‖GX G (p.1 - p.2)‖ ^ 2)
    (g := fun p => inner ℝ (C.g p.1 (dirMix ρ x k) - C.g p.2 (dirMix ρ x' k))
      (GX G (p.1 - p.2))) (fun x => by simp) (fun x => by simp)
    (t := 1 / ((k : ℝ) + 1)) (by positivity) ρ.law x x' ?_
  rw [integral_const_mul]
  exact (hm _ _ _ (isCoupling_mix_dirac _ ρ.law x x')).2

end Terminal

/-- **The frozen coefficients satisfy the pointwise conditions**, with the same constants. -/
theorem pointwiseHyps_frozenAt (hL : 0 ≤ L) (hl : CouplingLipAt t L C)
    (hm : CouplingMonoAt t G β₁ β₂ C) (hlg : CouplingTerminalLipschitz L C.g)
    (hmg : CouplingTerminalMono25 G α C.g) (μ : P2 (TupleH ν n m d))
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    PointwiseHyps G L α β₁ β₂ (frozenAt C t μ ρ) where
  lip _ θ θ' _ _ := hl.sum_norm_freeze_sub_le hL μ θ θ'
  mono s θ θ' η η' := interiorPairing_frozenAt_le hl hL hm μ ρ s θ θ' η η'
  lip_g x x' _ _ := CouplingLip.norm_freeze_sub_le (N := (‖·‖)) hlg lawDist_w2P hL norm_zero ρ x x'
  mono_g x x' _ _ := le_inner_freeze_g hlg hL hmg x x'

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The frozen terminal function agrees with `g(·, ρ)`** almost everywhere under `ρ`. -/
theorem ae_freeze_g_eq (hL : 0 ≤ L) (hlg : CouplingTerminalLipschitz L C.g)
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) : ∀ᵐ x ∂ρ.law, freeze C.g ρ x = C.g x ρ :=
  CouplingLip.ae_freeze_eq (N := (‖·‖)) hlg lawDist_w2P hL norm_zero continuous_norm ρ

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The frozen terminal function at the origin**: `|ĝ(0)| ≤ |g(0, δ₀)| + L W₂(ρ, δ₀)`. -/
theorem norm_freeze_g_zero_le (hL : 0 ≤ L) (hlg : CouplingTerminalLipschitz L C.g)
    (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    ‖freeze C.g ρ 0‖ ≤ ‖C.g 0 (P2.dirac 0)‖ + L * w2P ρ (P2.dirac 0) := by
  have h1 := CouplingLip.norm_freeze_sub_dirac_le (N := (‖·‖)) hlg lawDist_w2P hL norm_zero ρ 0 0
  rw [sub_self, norm_zero, zero_add] at h1
  linarith [norm_le_insert' (freeze C.g ρ 0) (C.g 0 (P2.dirac 0))]

end APosteriori.FrozenLaw
