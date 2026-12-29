/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.WellPosedness.Remarks.Pointwise
import APosteriori.WellPosedness.Spec.Bridge25
import APosteriori.WellPosedness.System.Restart

/-!
# Systems with matching linear noise feedback

For a real `κ`, a matrix `G`, a constant matrix `σ₀` and a mark profile `H₀ ∈ L²(ν; ℝⁿ)`, the system
with noise feedback `σ = σ₀ - κ Gᵀ z`, `h(e) = H₀(e) - κ Gᵀ u(e)` and with drift `b(t, x, y)`,
driver `f(t, x, y)` and terminal map `g(x)` that do not depend on the law.

## Main definitions

* `MatchingData`, `MatchingData.coeffs` — the data and the coefficients.
* `MatchingData.Admissible` — measurability, Lipschitz bounds, square-integrable origin values and
  pointwise monotonicity.

## Main statements

* `MatchingData.Admissible.jointBorel`, `MatchingData.Admissible.originValues`,
  `MatchingData.Admissible.assumption23`, `MatchingData.Admissible.assumption25` — the standing
  assumptions over every filtration.
* `MatchingData.Admissible.shift` — admissible data moved in time are admissible.
-/

open MeasureTheory Filter Matrix MVFBSDEJ.Law

namespace APosteriori
open MVFBSDEJ MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
open APosteriori.WellPosedness.Spec

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The data of a system with matching linear noise feedback and coefficients that do not depend
on the law. -/
structure MatchingData (ν : Measure E) (n m d : ℕ) where
  /-- The coupling matrix. -/
  G : Matrix (Fin m) (Fin n) ℝ
  /-- The feedback coefficient. -/
  κ : ℝ
  /-- The drift `b(t, x, y)`. -/
  b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- The driver `f(t, x, y)`. -/
  f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  /-- The terminal map `g(x)`. -/
  g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- The constant part of the diffusion. -/
  σ₀ : EuclideanSpace ℝ (Fin n × Fin d)
  /-- The constant part of the jump coefficient. -/
  H₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν

namespace MatchingData

variable (M : MatchingData ν n m d)

/-- The coefficients `b(t, x, y)`, `σ₀ - κ Gᵀ z`, `H₀ - κ Gᵀ u`, `f(t, x, y)`, `g(x)`. -/
noncomputable def coeffs : Coeffs ν n m d where
  b t θ _ := M.b t θ.1 θ.2.1
  σ _ θ _ := M.σ₀ - M.κ • GZ M.Gᵀ θ.2.2.1
  h _ θ _ := M.H₀ - M.κ • GU M.Gᵀ ν θ.2.2.2
  f t θ _ := M.f t θ.1 θ.2.1
  g x _ := M.g x

/-- The data with the drift and the driver moved by the time `s`. -/
def shift (s : ℝ) : MatchingData ν n m d :=
  { M with b := fun t => M.b (s + t), f := fun t => M.f (s + t) }

theorem coeffs_shift (s : ℝ) : (M.shift s).coeffs = M.coeffs.shift s := rfl

theorem shift_shift (s r : ℝ) : (M.shift s).shift r = M.shift (s + r) := by
  simp [shift, add_assoc]

/-- The data satisfy the standing assumptions on `[0, T]`, pointwise in the state. -/
structure Admissible (T L α β₁ β₂ : ℝ) : Prop where
  n_pos : 0 < n
  m_pos : 0 < m
  d_pos : 0 < d
  b_meas : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
    M.b p.1 p.2.1 p.2.2
  f_meas : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
    M.f p.1 p.2.1 p.2.2
  L_nonneg : 0 ≤ L
  lip : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ x x' y y',
    ‖M.b t x y - M.b t x' y'‖ + ‖M.f t x y - M.f t x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)
  lip_g : ∀ x x', ‖M.g x - M.g x'‖ ≤ L * ‖x - x'‖
  b_sq : MemLp (fun t => M.b t 0 0) 2 (volume.restrict (Set.Icc 0 T))
  f_sq : MemLp (fun t => M.f t 0 0) 2 (volume.restrict (Set.Icc 0 T))
  le_κ : β₁ ≤ M.κ
  mono : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ x x' y y',
    inner ℝ (M.b t x y - M.b t x' y') (GX M.Gᵀ (y - y'))
        - inner ℝ (M.f t x y - M.f t x' y') (GX M.G (x - x'))
      ≤ -β₁ * ‖GX M.Gᵀ (y - y')‖ ^ 2 - β₂ * ‖GX M.G (x - x')‖ ^ 2
  mono_g : ∀ x x', α * ‖GX M.G (x - x')‖ ^ 2 ≤ inner ℝ (M.g x - M.g x') (GX M.G (x - x'))
  rank : M.G.rank = min m n
  constants : Constants n m α β₁ β₂

variable {M} {T L α β₁ β₂ : ℝ}

namespace Admissible

theorem κ_nonneg (h : M.Admissible T L α β₁ β₂) : 0 ≤ M.κ := h.constants.β₁_nonneg.trans h.le_κ

/-- The Lipschitz constant of the coefficients of matching data. -/
noncomputable def lipConst (M : MatchingData ν n m d) (L : ℝ) : ℝ :=
  L + M.κ * ‖GZ (d := d) M.Gᵀ‖ + M.κ * ‖GU M.Gᵀ ν‖

theorem lipConst_nonneg (h : M.Admissible T L α β₁ β₂) : 0 ≤ lipConst M L := by
  have := h.κ_nonneg
  have := h.L_nonneg
  unfold lipConst
  positivity

theorem g_lipschitz (h : M.Admissible T L α β₁ β₂) : LipschitzWith L.toNNReal M.g :=
  LipschitzWith.of_dist_le_mul fun x x' => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ h.L_nonneg]
    exact h.lip_g x x'

section Printed

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- **The coefficients of admissible data are jointly Borel.** -/
theorem jointBorel (h : M.Admissible T L α β₁ β₂) : JointBorel T M.coeffs := by
  have hc : Continuous fun p : Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d =>
      ((p.1 : ℝ), p.2.1.1, p.2.1.2.1) := by fun_prop
  have hcm := hc.borel_measurable
  rw [← BorelSpace.measurable_eq (α := ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))]
    at hcm
  have hE : ∀ k, borel (EuclideanSpace ℝ (Fin k))
      = (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin k))) := fun k =>
    (BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin k))).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hE]
    exact h.b_meas.comp hcm
  · have : Continuous fun p : Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d =>
        M.σ₀ - M.κ • GZ M.Gᵀ p.2.1.2.2.1 := by fun_prop
    exact this.borel_measurable
  · have : Continuous fun p : Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d =>
        M.H₀ - M.κ • GU M.Gᵀ ν p.2.1.2.2.2 := by fun_prop
    exact this.borel_measurable
  · rw [hE]
    exact h.f_meas.comp hcm
  · exact (h.g_lipschitz.continuous.comp continuous_fst).borel_measurable

/-- **The origin values of admissible data are square integrable in time.** -/
theorem originValues (h : M.Admissible T L α β₁ β₂) : OriginValues T M.coeffs := by
  have hle : volume.restrict (Set.Ioo 0 T) ≤ volume.restrict (Set.Icc (0 : ℝ) T) :=
    Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl
  exact ⟨h.b_sq.mono_measure hle, memLp_const _, memLp_const _, h.f_sq.mono_measure hle⟩

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem lipConst_bound (h : M.Admissible T L α β₁ β₂) (θ θ' : TupleH ν n m d) :
    ‖(M.σ₀ - M.κ • GZ M.Gᵀ θ.2.2.1) - (M.σ₀ - M.κ • GZ M.Gᵀ θ'.2.2.1)‖
        + ‖(M.H₀ - M.κ • GU M.Gᵀ ν θ.2.2.2) - (M.H₀ - M.κ • GU M.Gᵀ ν θ'.2.2.2)‖
      ≤ M.κ * ‖GZ (d := d) M.Gᵀ‖ * ‖θ.2.2.1 - θ'.2.2.1‖
        + M.κ * ‖GU M.Gᵀ ν‖ * ‖θ.2.2.2 - θ'.2.2.2‖ := by
  have hκ := h.κ_nonneg
  have e1 : (M.σ₀ - M.κ • GZ M.Gᵀ θ.2.2.1) - (M.σ₀ - M.κ • GZ M.Gᵀ θ'.2.2.1)
      = -(M.κ • GZ M.Gᵀ (θ.2.2.1 - θ'.2.2.1)) := by
    rw [map_sub, smul_sub]; abel
  have e2 : (M.H₀ - M.κ • GU M.Gᵀ ν θ.2.2.2) - (M.H₀ - M.κ • GU M.Gᵀ ν θ'.2.2.2)
      = -(M.κ • GU M.Gᵀ ν (θ.2.2.2 - θ'.2.2.2)) := by
    rw [map_sub, smul_sub]; abel
  rw [e1, e2, norm_neg, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hκ, mul_assoc,
    mul_assoc]
  gcongr
  · exact ContinuousLinearMap.le_opNorm _ _
  · exact ContinuousLinearMap.le_opNorm _ _

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Admissible data satisfy Assumption 2.3** over every filtration. -/
theorem assumption23 (h : M.Admissible T L α β₁ β₂) :
    Assumption23 ℱ P T (lipConst M L) M.coeffs where
  nonneg := h.lipConst_nonneg
  interior := by
    filter_upwards [h.lip] with t ht p _ p' _
    refine Eventually.of_forall fun ω => ?_
    have h1 := ht (p.1 ω).1 (p'.1 ω).1 (p.1 ω).2.1 (p'.1 ω).2.1
    have h2 := h.lipConst_bound (p.1 ω) (p'.1 ω)
    have hw := w2H_nonneg p.2 p'.2
    have hκ := h.κ_nonneg
    have hL := h.L_nonneg
    have a1 := norm_nonneg ((p.1 ω).1 - (p'.1 ω).1)
    have a2 := norm_nonneg ((p.1 ω).2.1 - (p'.1 ω).2.1)
    have a3 := norm_nonneg ((p.1 ω).2.2.1 - (p'.1 ω).2.2.1)
    have a4 := norm_nonneg ((p.1 ω).2.2.2 - (p'.1 ω).2.2.2)
    have b1 : 0 ≤ M.κ * ‖GZ (d := d) M.Gᵀ‖ := by positivity
    have b2 : 0 ≤ M.κ * ‖GU M.Gᵀ ν‖ := by positivity
    simp only [coeffs, lipConst]
    nlinarith [mul_nonneg hL a3, mul_nonneg hL a4, mul_nonneg hL hw, mul_nonneg b1 a1,
      mul_nonneg b1 a2, mul_nonneg b1 a4, mul_nonneg b1 hw, mul_nonneg b2 a1,
      mul_nonneg b2 a2, mul_nonneg b2 a3, mul_nonneg b2 hw]
  terminal := by
    intro XT XT' _ _ _ _
    refine Eventually.of_forall fun ω => (h.lip_g _ _).trans ?_
    have hw := w2P_nonneg (lawP2 P XT) (lawP2 P XT')
    have hκ := h.κ_nonneg
    have a1 := norm_nonneg (XT ω - XT' ω)
    have b1 : 0 ≤ M.κ * ‖GZ (d := d) M.Gᵀ‖ := by positivity
    have b2 : 0 ≤ M.κ * ‖GU M.Gᵀ ν‖ := by positivity
    have hL := h.L_nonneg
    unfold lipConst
    nlinarith [mul_nonneg hL hw, mul_nonneg b1 a1, mul_nonneg b1 hw, mul_nonneg b2 a1,
      mul_nonneg b2 hw]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Admissible data are pointwise `G`-monotone.** -/
theorem pointwiseGMonotone (h : M.Admissible T L α β₁ β₂) :
    PointwiseGMonotone T M.G β₁ β₂ M.coeffs := by
  filter_upwards [h.mono] with t ht θ θ' μ μ'
  have h1 := ht θ.1 θ'.1 θ.2.1 θ'.2.1
  have e1 : (M.σ₀ - M.κ • GZ M.Gᵀ θ.2.2.1) - (M.σ₀ - M.κ • GZ M.Gᵀ θ'.2.2.1)
      = -(M.κ • GZ M.Gᵀ (θ.2.2.1 - θ'.2.2.1)) := by
    rw [map_sub, smul_sub]; abel
  have e2 : (M.H₀ - M.κ • GU M.Gᵀ ν θ.2.2.2) - (M.H₀ - M.κ • GU M.Gᵀ ν θ'.2.2.2)
      = -(M.κ • GU M.Gᵀ ν (θ.2.2.2 - θ'.2.2.2)) := by
    rw [map_sub, smul_sub]; abel
  have hle := h.le_κ
  simp only [interiorPairing, dissipation, diagDiff, coeffs, adjoint_GX, adjoint_GZ, adjoint_GU,
    e1, e2, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg (sub_nonneg.2 hle) (sq_nonneg ‖GZ M.Gᵀ (θ.2.2.1 - θ'.2.2.1)‖),
    mul_nonneg (sub_nonneg.2 hle) (sq_nonneg ‖GU M.Gᵀ ν (θ.2.2.2 - θ'.2.2.2)‖)]

/-- **Admissible data satisfy Assumption 2.5** over every filtration. -/
theorem assumption25 (h : M.Admissible T L α β₁ β₂) :
    Assumption25 ℱ P T M.G α β₁ β₂ M.coeffs := by
  have hJ := h.jointBorel
  have h23 := h.assumption23 (ℱ := ℱ) (P := P)
  refine Assumption25.of_monotone hJ h23 h.constants
    (h.pointwiseGMonotone.diagonalMonotone_of_coeffBorelW2
      (lipInterior_iff_diagonalLipschitzH.mp h23.interior) (jointBorel_iff.mp hJ).1) ?_
  intro ξ ξ' hξ hξ' hξ2 hξ2'
  have hint := integrable_terminalPairing hJ h23.terminal hξ hξ' hξ2 hξ2' (G := M.G)
  have h2 : Integrable (fun ω => ‖GX M.G (ξ ω - ξ' ω)‖ ^ 2) P :=
    ((GX M.G).comp_memLp' (hξ2.sub hξ2')).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul]
  exact integral_mono (h2.const_mul α) hint fun ω => h.mono_g _ _

end Printed

/-- **Admissible data moved by a time `s ≤ T` are admissible on `[0, T - s]`.** -/
theorem shift (h : M.Admissible T L α β₁ β₂) {s : ℝ} (hs : 0 ≤ s) :
    (M.shift s).Admissible (T - s) L α β₁ β₂ := by
  have hmp : MeasurePreserving (fun r : ℝ => s + r) (volume.restrict (Set.Icc (-s) (T - s)))
      (volume.restrict (Set.Icc 0 T)) := by
    have := (measurePreserving_add_left volume s).restrict_preimage
      (measurableSet_Icc (a := (0 : ℝ)) (b := T))
    simpa [Set.preimage_const_add_Icc] using this
  have hle : volume.restrict (Set.Icc 0 (T - s)) ≤ volume.restrict (Set.Icc (-s) (T - s)) :=
    Measure.restrict_mono (Set.Icc_subset_Icc_left (by linarith)) le_rfl
  have hm : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (s + p.1, p.2) := by fun_prop
  exact
    { h with
      b_meas := h.b_meas.comp hm
      f_meas := h.f_meas.comp hm
      lip := ae_mono hle (hmp.quasiMeasurePreserving.ae h.lip)
      b_sq := (h.b_sq.comp_measurePreserving hmp).mono_measure hle
      f_sq := (h.f_sq.comp_measurePreserving hmp).mono_measure hle
      mono := ae_mono hle (hmp.quasiMeasurePreserving.ae h.mono) }

end Admissible

end MatchingData

end APosteriori
