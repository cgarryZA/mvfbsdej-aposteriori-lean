/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Spec.RemD4Printed
import APosteriori.Spec.Remark32
import APosteriori.NodewiseRegular

/-!
# A driver term in the state mean

For coefficients `C` and a map `φ : ℝⁿ → ℝᵐ`, `C.addMeanDriver φ` has the driver
`f(t, θ, μ) + φ(m_X(μ))`, `m_X(μ)` the state channel of the mean of the law `μ`, and the other
coefficients of `C`. The benchmark with nonlinear mean dependence of §6.2.2 of the a-posteriori
paper is the linear benchmark with such a term (`benchMeanCoeffs`).

The term passes the hypotheses of the paper from `C` to `C.addMeanDriver φ`:

* the joint Borel measurability of §2.2, when `φ` is continuous;
* Assumption 2.2, when `φ 0 = 0`;
* Assumption 2.3 and Assumption C.1, with the constants increased by a Lipschitz constant `K` of
  `φ`, since `|m_X(μ) − m_X(μ')| ≤ W₂(μ, μ')`;
* the interior inequality of Assumption 2.5 with the same constants, when `φ` is monotone along
  `G`, `⟨φ(a) − φ(b), G(a − b)⟩ ≥ 0`: along two diagonal inputs the term adds
  `−⟨φ(m) − φ(m'), G(m − m')⟩ ≤ 0`, `m, m'` the state means, to the expected pairing.

## Main definitions

* `Coeffs.addMeanDriver` — the coefficients with the driver term.
* `benchMeanCoeffs` — the linear benchmark with a driver term in the state mean.

## Main statements

* `pairing27_addMeanDriver`, `integral_pairing27_addMeanDriver` — the pairing of the interior
  inequality of Assumption 2.5, pointwise and in expectation along two diagonal inputs.
* `benchMean_assumptionsB` — the hypotheses of the paper for `benchMeanCoeffs`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-- The coefficients `C` with the driver term `φ(m_X(μ))`: the driver
`f(t, θ, μ) + φ(m_X(μ))`, `m_X(μ)` the state channel of the mean of `μ`, and the drift,
diffusion, jump coefficient and terminal function of `C`. -/
noncomputable def _root_.MVFBSDEJ.WellPosedness.System.Coeffs.addMeanDriver
    (C : Coeffs ν n m d)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Coeffs ν n m d where
  b := C.b
  σ := C.σ
  h := C.h
  f t θ μ := C.f t θ μ + φ (tupleMean μ).1
  g := C.g

/-- **The linear benchmark with a driver term in the state mean**: the coefficients of
`benchCoeffs` with the driver `f = β₂ G x + c̄ G m_X(μ) + φ(m_X(μ))`. -/
noncomputable def benchMeanCoeffs (ν : Measure E) (G : Matrix (Fin m) (Fin n) ℝ)
    (abar cbar Gbar β₁ β₂ : ℝ) (σ₀ : EuclideanSpace ℝ (Fin n × Fin d))
    (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Coeffs ν n m d :=
  (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).addMeanDriver φ

section Pairing

variable {C : Coeffs ν n m d} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- **The pairing of the interior inequality of Assumption 2.5 with the driver term**: pointwise,
`pairing(C + φ) = pairing(C) − ⟨φ(m_X(μ)) − φ(m_X(μ')), G (x − x')⟩`. -/
theorem pairing27_addMeanDriver (G : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) (θ θ' : TupleH ν n m d)
    (μ μ' : P2 (TupleH ν n m d)) :
    pairing27 G (C.addMeanDriver φ) t θ θ' μ μ'
      = pairing27 G C t θ θ' μ μ'
        - inner ℝ (φ (tupleMean μ).1 - φ (tupleMean μ').1) (GX G (θ.1 - θ'.1)) := by
  simp only [pairing27, Coeffs.addMeanDriver]
  have e : -(C.f t θ μ + φ (tupleMean μ).1 - (C.f t θ' μ' + φ (tupleMean μ').1))
      = -(C.f t θ μ - C.f t θ' μ') - (φ (tupleMean μ).1 - φ (tupleMean μ').1) := by abel
  rw [e]
  simp only [inner_sub_left]
  ring

/-- **The interior pairing with the driver term**: pointwise, the pairing of the channel
differences of `C + φ` is that of `C` minus `⟨φ(m_X(μ)) − φ(m_X(μ')), G (x − x')⟩`. -/
theorem interiorPairing_addMeanDriver (G : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff (C.addMeanDriver φ) t θ θ' μ μ')
      = interiorPairing (GX G) (GZ G) (GU G ν) (diagDiff C t θ θ' μ μ')
        - inner ℝ (φ (tupleMean μ).1 - φ (tupleMean μ').1) (GX G (θ.1 - θ'.1)) := by
  simp only [interiorPairing, diagDiff, Coeffs.addMeanDriver]
  have e : -(C.f t θ μ + φ (tupleMean μ).1 - (C.f t θ' μ' + φ (tupleMean μ').1))
      = -(C.f t θ μ - C.f t θ' μ') - (φ (tupleMean μ).1 - φ (tupleMean μ').1) := by abel
  rw [e]
  simp only [inner_sub_left]
  ring

/-- The dissipation of the channel differences does not see the driver. -/
theorem dissipation_addMeanDriver (G : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ t : ℝ)
    (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff (C.addMeanDriver φ) t θ θ' μ μ')
      = dissipation (GX G) (GZ G) (GU G ν) β₁ β₂ (diagDiff C t θ θ' μ μ') :=
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The expectation of `⟨v, G (Θ − Θ')_X⟩` for a fixed vector `v` is `⟨v, G (m − m')⟩`, `m, m'`
the state means of the laws. -/
theorem integral_inner_GX_sub [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (G : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin m))
    {Θ Θ' : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) :
    Integrable (fun ω => inner ℝ v (GX G ((Θ ω).1 - (Θ' ω).1))) P
      ∧ ∫ ω, inner ℝ v (GX G ((Θ ω).1 - (Θ' ω).1)) ∂P
        = inner ℝ v (GX G ((tupleMean (lawP2 P Θ)).1 - (tupleMean (lawP2 P Θ')).1)) := by
  have hd : Integrable (fun ω => (Θ ω).1 - (Θ' ω).1) P :=
    ((hΘ.integrable one_le_two).fst).sub ((hΘ'.integrable one_le_two).fst)
  have hL : Integrable (fun ω => GX G ((Θ ω).1 - (Θ' ω).1)) P := (GX G).integrable_comp hd
  refine ⟨hL.const_inner v, ?_⟩
  rw [integral_inner hL v, (GX G).integral_comp_comm hd,
    integral_sub ((hΘ.integrable one_le_two).fst) ((hΘ'.integrable one_le_two).fst),
    tupleMean_lawP2 hΘ, tupleMean_lawP2 hΘ',
    ← fst_integral (hΘ.integrable one_le_two), ← fst_integral (hΘ'.integrable one_le_two)]

/-- **The expected pairing with the driver term along two diagonal inputs**: if the pairing of
`C` is integrable, that of `C + φ` is, and its expectation is that of `C` minus
`⟨φ(m) − φ(m'), G (m − m')⟩`, `m, m'` the state means. -/
theorem integral_pairing27_addMeanDriver [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (G : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) {Θ Θ' : Ω → TupleH ν n m d}
    (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P)
    (hI : Integrable (fun ω => pairing27 G C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) P) :
    Integrable
        (fun ω => pairing27 G (C.addMeanDriver φ) t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ')) P
      ∧ ∫ ω, pairing27 G (C.addMeanDriver φ) t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ') ∂P
        = ∫ ω, pairing27 G C t (Θ ω) (Θ' ω) (lawP2 P Θ) (lawP2 P Θ') ∂P
          - inner ℝ (φ (tupleMean (lawP2 P Θ)).1 - φ (tupleMean (lawP2 P Θ')).1)
            (GX G ((tupleMean (lawP2 P Θ)).1 - (tupleMean (lawP2 P Θ')).1)) := by
  obtain ⟨hv, hvi⟩ := integral_inner_GX_sub G
    (φ (tupleMean (lawP2 P Θ)).1 - φ (tupleMean (lawP2 P Θ')).1) hΘ hΘ'
  simp only [pairing27_addMeanDriver]
  exact ⟨hI.sub hv, by rw [integral_sub hI hv, hvi]⟩

end Pairing

/-! ### The hypotheses of the paper -/

section Hypotheses

open Spec

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {C : Coeffs ν n m d} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T L K : ℝ} {G : Matrix (Fin m) (Fin n) ℝ} {β₁ β₂ : ℝ}

/-- The joint Borel measurability of §2.2 passes to the driver term for a continuous `φ`. -/
theorem jointBorel_addMeanDriver (hJ : JointBorel T C) (hφ : Continuous φ) :
    JointBorel T (C.addMeanDriver φ) where
  b_meas := hJ.b_meas
  σ_meas := hJ.σ_meas
  h_meas := hJ.h_meas
  f_meas := by
    have hm : Measurable[borel (Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d),
        borel (EuclideanSpace ℝ (Fin m))] fun p : Set.Icc (0 : ℝ) T × TupleH ν n m d
          × TupleP2WH ν n m d => φ (tupleMean p.2.2.toP2).1 :=
      (hφ.comp (continuous_fst.comp (lipschitzWith_tupleMean.continuous.comp
        (continuous_snd.comp continuous_snd)))).borel_measurable
    have hf := hJ.f_meas
    rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin m))] at hf hm ⊢
    exact hf.add hm
  g_meas := hJ.g_meas

/-- The origin values are unchanged when `φ 0 = 0`. -/
theorem coeffOrigin_addMeanDriver (hC : CoeffOrigin T C) (hφ0 : φ 0 = 0) :
    CoeffOrigin T (C.addMeanDriver φ) := by
  have e : (fun t => (C.addMeanDriver φ).f t 0 (P2.dirac 0)) = fun t => C.f t 0 (P2.dirac 0) := by
    funext t
    simp only [Coeffs.addMeanDriver, tupleMean_dirac, Prod.fst_zero, hφ0, add_zero]
  exact { b_memLp := hC.b_memLp, σ_memLp := hC.σ_memLp, h_memLp := hC.h_memLp
          f_memLp := by rw [e]; exact hC.f_memLp }

omit [IsProbabilityMeasure P] in
/-- Assumption 2.2 passes to the driver term when `φ 0 = 0`. -/
theorem assumption22_addMeanDriver {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (h : Assumption22 ℱ P T C ξ₀) (hφ0 : φ 0 = 0) : Assumption22 ℱ P T (C.addMeanDriver φ) ξ₀ :=
  ⟨h.initial_meas, h.initial_memLp, originValues_iff_coeffOrigin.mpr
    (coeffOrigin_addMeanDriver (originValues_iff_coeffOrigin.mp h.origin) hφ0)⟩

/-- The driver term is `K`-Lipschitz in the law for the Hilbert-norm `W₂`. -/
theorem norm_sub_meanDriver_le {K' : NNReal} (hφ : LipschitzWith K' φ)
    (μ μ' : P2 (TupleH ν n m d)) :
    ‖φ (tupleMean μ).1 - φ (tupleMean μ').1‖ ≤ K' * w2H μ μ' := by
  rw [← dist_eq_norm]
  exact (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (by rw [dist_eq_norm]; exact norm_tupleMean_fst_sub_le μ μ') K'.2)

/-- Assumption 2.3 passes to the driver term with the constant `L + K`, `K` a Lipschitz constant
of `φ`. -/
theorem assumption23_addMeanDriver {K' : NNReal} (h : Assumption23 ℱ P T L C)
    (hφ : LipschitzWith K' φ) : Assumption23 ℱ P T (L + K') (C.addMeanDriver φ) := by
  obtain ⟨hL0, hL, hLT⟩ := assumption23_iff.mp h
  refine assumption23_iff.mpr ⟨add_nonneg hL0 K'.2, ?_, ?_⟩
  · filter_upwards [hL] with t ht Θ Θ' hs hs' h2 h2'
    filter_upwards [ht Θ Θ' hs hs' h2 h2'] with ω hω
    have hm := norm_sub_meanDriver_le hφ (lawP2 P Θ) (lawP2 P Θ')
    have hn : 0 ≤ tupleNorm (Θ ω - Θ' ω) := by unfold tupleNorm; positivity
    have hw := w2H_nonneg (lawP2 P Θ) (lawP2 P Θ')
    simp only [Coeffs.addMeanDriver] at hω ⊢
    rw [show C.f t (Θ ω) (lawP2 P Θ) + φ (tupleMean (lawP2 P Θ)).1
        - (C.f t (Θ' ω) (lawP2 P Θ') + φ (tupleMean (lawP2 P Θ')).1)
        = (C.f t (Θ ω) (lawP2 P Θ) - C.f t (Θ' ω) (lawP2 P Θ'))
          + (φ (tupleMean (lawP2 P Θ)).1 - φ (tupleMean (lawP2 P Θ')).1) by abel]
    have htri := norm_add_le (C.f t (Θ ω) (lawP2 P Θ) - C.f t (Θ' ω) (lawP2 P Θ'))
      (φ (tupleMean (lawP2 P Θ)).1 - φ (tupleMean (lawP2 P Θ')).1)
    have hK : (K' : ℝ) * w2H (lawP2 P Θ) (lawP2 P Θ')
        ≤ K' * (tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ')) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) K'.2
    nlinarith
  · intro XT XT' hXT hXT' h2 h2'
    filter_upwards [hLT XT XT' hXT hXT' h2 h2'] with ω hω
    exact hω.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right K'.2)
      (add_nonneg (norm_nonneg _) (w2P_nonneg _ _)))

/-- **The interior inequality of Assumption 2.5 passes to a driver term monotone along `G`**: if
`⟨φ(a) − φ(b), G (a − b)⟩ ≥ 0` for all `a, b`, and the pairing of `C` is integrable along the
diagonal inputs, `C + φ` satisfies the interior inequality with the constants of `C`. -/
theorem diagonalMonotone_addMeanDriver (hM : DiagonalMonotone ℱ P T G β₁ β₂ C)
    (hB : CoeffBorelW2 T C) (hL : DiagonalLipschitzH ℱ P T L C)
    (hφ : ∀ a b, 0 ≤ inner ℝ (φ a - φ b) (GX G (a - b))) :
    DiagonalMonotone ℱ P T G β₁ β₂ (C.addMeanDriver φ) := by
  filter_upwards [hM, hL, ae_restrict_mem measurableSet_Icc] with t ht hLt htI Θ Θ' hs hs' h2 h2'
  have hI := integrable_interiorPairing_of_diagonalLipschitzHAt (G := G) hB htI hLt hs hs' h2 h2'
  obtain ⟨hv, hvi⟩ := integral_inner_GX_sub (P := P) G
    (φ (tupleMean (lawP2 P Θ)).1 - φ (tupleMean (lawP2 P Θ')).1) h2 h2'
  simp only [interiorPairing_addMeanDriver, dissipation_addMeanDriver]
  rw [integral_sub hI hv, hvi]
  have h0 := hφ (tupleMean (lawP2 P Θ)).1 (tupleMean (lawP2 P Θ')).1
  have := ht Θ Θ' hs hs' h2 h2'
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The time independence passes to the driver term. -/
theorem timeIndependent_addMeanDriver (h : TimeIndependent T C) :
    TimeIndependent T (C.addMeanDriver φ) := fun t ht s hs θ μ => by
  obtain ⟨hb, hσ, hh, hf⟩ := h t ht s hs θ μ
  exact ⟨hb, hσ, hh, by simp only [Coeffs.addMeanDriver, hf]⟩

/-- Assumption C.1 passes to the driver term with the constant `L_μ + K`. -/
theorem assumptionC1_addMeanDriver {K' : NNReal} (h : AssumptionC1 T L C)
    (hφ : LipschitzWith K' φ) : AssumptionC1 T (L + K') (C.addMeanDriver φ) := by
  have hK := K'.2
  refine ⟨⟨fun t ht θ μ ϱ => ?_, fun t ht θ μ ϱ => ?_, fun t ht θ μ ϱ => ?_,
    fun t ht θ μ ϱ => ?_⟩, ?_⟩
  · exact (h.interior.b t ht θ μ ϱ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (w2H_nonneg _ _))
  · exact (h.interior.σ t ht θ μ ϱ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (w2H_nonneg _ _))
  · exact (h.interior.h t ht θ μ ϱ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (w2H_nonneg _ _))
  · have e : (C.addMeanDriver φ).f t θ μ - (C.addMeanDriver φ).f t θ ϱ
        = (C.f t θ μ - C.f t θ ϱ) + (φ (tupleMean μ).1 - φ (tupleMean ϱ).1) := by
      simp only [Coeffs.addMeanDriver]; abel
    rw [e, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (h.interior.f t ht θ μ ϱ) (norm_sub_meanDriver_le hφ μ ϱ))
  · exact h.terminal.mono (le_add_of_nonneg_right hK)

end Hypotheses

/-! ### The benchmark -/

section Benchmark

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : NNReal}
  {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

open Spec in
/-- **The hypotheses of the paper for the linear benchmark with a driver term in the state
mean**: under the hypotheses of Remark D.1, for a `K`-Lipschitz `φ` with `φ 0 = 0` and
`⟨φ(a) − φ(b), G (a − b)⟩ ≥ 0`, the constants of Remark D.1 with `L + K` in place of `L`: the joint
Borel measurability of §2.2, Assumption 2.2, Assumption 2.3 with `L + K`, Assumption 2.5 with `G`,
`α = 1` and `β̂₁, β̂₂`, Convention 3.1 on every grid, Assumption 5.4 and Assumption C.1 with
`L + K`. -/
theorem benchMean_assumptionsB (hT : 0 < T) (hG : G.rank = min m n) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 ≤ β₂) (hβ₂m : n < m → 0 < β₂) (hGbar : 0 ≤ Gbar)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁)
    (hφK : LipschitzWith K φ) (hφ0 : φ 0 = 0)
    (hφG : ∀ a b, 0 ≤ inner ℝ (φ a - φ b) (GX G (a - b)))
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin n)} (hξ₀ : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀2 : MemLp ξ₀ 2 P) :
    0 < benchLambdaMin G abar cbar β₁ β₂
      ∧ JointBorel T (benchMeanCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ φ)
      ∧ Assumption22 ℱ P T (benchMeanCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ φ) ξ₀
      ∧ Assumption23 ℱ P T (benchLipPrinted G abar cbar Gbar β₁ β₂ + K)
          (benchMeanCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ φ)
      ∧ Assumption25 ℱ P T G 1 (min β₁ (benchLambdaMin G abar cbar β₁ β₂))
          (min β₂ (benchLambdaMin G abar cbar β₁ β₂))
          (benchMeanCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ φ)
      ∧ (∀ N, Convention31 ℱ P T N G (benchLipPrinted G abar cbar Gbar β₁ β₂ + K)
          (min β₁ (benchLambdaMin G abar cbar β₁ β₂))
          (min β₂ (benchLambdaMin G abar cbar β₁ β₂))
          (benchMeanCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ φ))
      ∧ TimeIndependent T (benchMeanCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ φ)
      ∧ AssumptionC1 T (benchLipPrinted G abar cbar Gbar β₁ β₂ + K)
          (benchMeanCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ φ) := by
  obtain ⟨hlam, hJ, h22, h23, h25, -, -, hC1⟩ := bench_assumptionsB_printed (ℱ := ℱ) (P := P)
    (ν := ν) (σ₀ := σ₀) (h₀ := h₀) hT hG hβ₁ hβ₂ hβ₂m hGbar hdet hξ₀ hξ₀2
  have hJ' := jointBorel_addMeanDriver hJ hφK.continuous
  have h23' := assumption23_addMeanDriver h23 hφK
  have hB := (jointBorel_iff.mp hJ).1
  have hM' := diagonalMonotone_addMeanDriver h25.diagonalMonotone hB
    (assumption23_iff.mp h23).2.1 hφG
  have h25' : Assumption25 ℱ P T G 1 (min β₁ (benchLambdaMin G abar cbar β₁ β₂))
      (min β₂ (benchLambdaMin G abar cbar β₁ β₂))
      (benchMeanCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀ φ) :=
    Assumption25.of_monotone hJ' h23' h25.constants hM' h25.terminalMonotone
  have hti := timeIndependent_addMeanDriver (φ := φ) (timeIndependent_bench (ν := ν) (G := G)
    (abar := abar) (cbar := cbar) (Gbar := Gbar) (β₁ := β₁) (β₂ := β₂) (σ₀ := σ₀) (h₀ := h₀) T)
  have hreg := coeffTimeRegular_of_timeIndependent hti
  exact ⟨hlam, hJ', assumption22_addMeanDriver h22 hφ0, h23', h25',
    fun N => convention31_of_assumptions hT hJ' h23' h25' hreg N, hti,
    assumptionC1_addMeanDriver hC1 hφK⟩

end Benchmark

end APosteriori
