/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.HVecEstimatorPerturbation
import Dissertation.Aposteriori.Spec.AssumptionC1

/-!
# The estimator of a candidate read at a plug-in law flow

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)`, let `C = (b, σ, h, f, g)`
be coefficients on the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`, and let `Θ` be a bare
candidate with node laws `μ̂ᵢ = Law(X̂ᵢ, Ŷᵢ, Ẑᵢ, Ûᵢ) ∈ P₂(H)`, `i < N`, and terminal law
`Law X̂_N ∈ P₂(ℝⁿ)`. For a law flow `ϱ = (ϱᵢ)_{i<N} ⊂ P₂(H)` and a terminal law `ϱ_N ∈ P₂(ℝⁿ)`, the
plug-in estimator `Eπ^plug(ϱ)` is the estimator of Definition 3.9 with `μ̂ᵢ` replaced by `ϱᵢ` in
every interior coefficient evaluation and `Law X̂_N` by `ϱ_N` in the terminal datum:

`Eπ^plug(ϱ) = E|X̂₀ − ξ₀|² + E|Ŷ_N − g(X̂_N, ϱ_N)|² + maxᵢ E|Cˣᵢ(ϱ)|² + maxᵢ E|Cʸᵢ(ϱ)|²`,

`Cˣᵢ(ϱ) = X̂_{i+1} − X̂₀ − ∑_{j ≤ i} (b(t_j, Θ̂_j, ϱ_j) τ + I_j (σ, h)(t_j, Θ̂_j, ϱ_j))`,

`Cʸᵢ(ϱ) = Ŷ_{i+1} − Ŷ₀ + ∑_{j ≤ i} (f(t_j, Θ̂_j, ϱ_j) τ − I_j (Ẑ_j, Û_j)) − M̂_{i+1}`,

and at `ϱ = (μ̂ᵢ)ᵢ`, `ϱ_N = Law X̂_N` it is `Eπ` (`HVecCand.EpiPlug_lawFlow`). The law
discrepancy of the flow is

`𝒲(ϱ) = max(maxᵢ W₂(μ̂ᵢ, ϱᵢ), W₂(Law X̂_N, ϱ_N))`,

with the Hilbert-norm `W₂` on `P₂(H)` and the Euclidean `W₂` on `P₂(ℝⁿ)`.

Under Assumption C.1 with constant `L_μ`, each coefficient read at `ϱᵢ` differs from the one read at
`μ̂ᵢ` by at most `L_μ W₂(μ̂ᵢ, ϱᵢ)` at every point, and `g` by at most `L_μ W₂(Law X̂_N, ϱ_N)`. Under
the node Lipschitz bounds, (2.6) and (2.3), the coefficients read at `μ̂ᵢ` are square integrable
and adapted, so the coefficients read at `ϱ` are as well: they are the coefficient values of a
vector tuple with the state of the candidate. The two estimators are the estimators of the two
vector tuples, and at every node

`E|δbⱼ|² ≤ A²`,   `E|δσⱼ|²_F + E‖δhⱼ‖²_{L²(ν)} ≤ 2A²`,   `E|δfⱼ|² ≤ A²`,   `E|δg|² ≤ A²`,

with `A = L_μ 𝒲(ϱ) ≥ 0`. This file reads the coefficients at a law flow; the plug-in estimator,
the law discrepancy and the node bounds are in `Dissertation.Aposteriori.HVecPlugInBridge`.

## Main definitions

* `HVecTuple.lawFlow`, `HVecTuple.lawTerm` — the node laws and the terminal law of a tuple.
* `HVecTuple.evalAtB`, `HVecTuple.evalAtS`, `HVecTuple.evalAtF`, `HVecTuple.evalAtG` — the
  coefficients along the node states read at a law flow and a terminal law.
* `HVecTuple.plugAlong` — these values as coefficient values of a vector tuple.

## Main statements

* `HVecTuple.sum_evalB_sub_evalAtB_sq_le`, `HVecTuple.sum_norm_evalS_sub_evalAtS_sq_le`,
  `HVecTuple.sum_evalF_sub_evalAtF_sq_le`, `HVecTuple.sum_evalG_sub_evalAtG_sq_le` — under
  Assumption C.1, the two readings differ by at most `L_μ W₂` at every point.
* `HVecTuple.adapted_evalAtB`, `HVecTuple.memLp_evalAtB` — the coefficients read at a law flow are
  adapted and square integrable; likewise for `S`, `F` and `G`.
* `HVecTuple.EpiWith_eq` — the estimator of a vector tuple as second moments of paths.
-/

open MeasureTheory Filter WithLp Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Spec Dissertation.Aposteriori
  Dissertation.Aposteriori.Spec Dissertation.OneStep

namespace Dissertation.CoupledFBSDEJ

/-! ### Second moments of finite families -/

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]

/-- A finite family of square-integrable variables whose squared norms sum to at most `A²` at every
point has second moments summing to at most `A²`. -/
theorem sum_integral_norm_sq_le {F : ι → Ω → V} (hF : ∀ a, MemLp (F a) 2 μ) {A : ℝ}
    (h : ∀ ω, ∑ a, ‖F a ω‖ ^ 2 ≤ A ^ 2) : ∑ a, ∫ ω, ‖F a ω‖ ^ 2 ∂μ ≤ A ^ 2 := by
  have hint : ∀ a, Integrable (fun ω => ‖F a ω‖ ^ 2) μ := fun a =>
    (memLp_two_iff_integrable_sq_norm (hF a).1).mp (hF a)
  rw [← integral_finsetSum _ fun a _ => hint a]
  calc ∫ ω, ∑ a, ‖F a ω‖ ^ 2 ∂μ ≤ ∫ _ω, A ^ 2 ∂μ :=
        integral_mono (integrable_finsetSum _ fun a _ => hint a) (integrable_const _) h
    _ = A ^ 2 := by simp

/-- The real form of `sum_integral_norm_sq_le`. -/
theorem sum_integral_sq_le {F : ι → Ω → ℝ} (hF : ∀ a, MemLp (F a) 2 μ) {A : ℝ}
    (h : ∀ ω, ∑ a, F a ω ^ 2 ≤ A ^ 2) : ∑ a, ∫ ω, F a ω ^ 2 ∂μ ≤ A ^ 2 := by
  have e : ∀ a ω, F a ω ^ 2 = ‖F a ω‖ ^ 2 := fun a ω => by rw [Real.norm_eq_abs, sq_abs]
  simp only [e] at h ⊢
  exact sum_integral_norm_sq_le hF h

end Moments

/-! ### The law discrepancy and the constant `L_μ` -/

section Gap

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For `x : ι → ℝ` and `y` with `0 ≤ L xᵢ` and `0 ≤ L y`, the product of `L` with
`W = max(maxᵢ xᵢ, y)` is nonnegative and dominates every `L xᵢ` and `L y`. -/
theorem mul_max_sup'_bounds {L y : ℝ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y)
    (hLx : ∀ i, 0 ≤ L * x i) (hLy : 0 ≤ L * y) :
    0 ≤ L * max (Finset.univ.sup' Finset.univ_nonempty x) y
      ∧ (∀ i, L * x i ≤ L * max (Finset.univ.sup' Finset.univ_nonempty x) y)
      ∧ L * y ≤ L * max (Finset.univ.sup' Finset.univ_nonempty x) y := by
  set W := max (Finset.univ.sup' Finset.univ_nonempty x) y
  have hxW : ∀ i, x i ≤ W := fun i =>
    (Finset.le_sup' x (Finset.mem_univ i)).trans (le_max_left _ _)
  have hyW : y ≤ W := le_max_right _ _
  rcases le_or_gt 0 L with hL | hL
  · exact ⟨mul_nonneg hL (hy.trans hyW), fun i => mul_le_mul_of_nonneg_left (hxW i) hL,
      mul_le_mul_of_nonneg_left hyW hL⟩
  · have hx0 : ∀ i, x i = 0 := fun i =>
      le_antisymm (nonpos_of_mul_nonneg_right (hLx i) hL) (hx i)
    have hy0 : y = 0 := le_antisymm (nonpos_of_mul_nonneg_right hLy hL) hy
    have hW : W = 0 := by
      have hs : Finset.univ.sup' Finset.univ_nonempty x = 0 :=
        le_antisymm (Finset.sup'_le _ _ fun i _ => (hx0 i).le)
          ((hx0 (Classical.arbitrary ι)).symm.le.trans
            (Finset.le_sup' x (Finset.mem_univ _)))
      simp only [W, hs, hy0, max_self]
    simp only [hW, hx0, hy0, mul_zero, le_refl, implies_true, and_self]

end Gap

namespace HVecTuple

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecTuple D n m) (C : Coeffs ν n m d) (T : ℝ)

/-! ### The coefficients read at a law flow -/

/-- The flow of node laws `Law Θᵢ ∈ P₂(H)`, `i < N`. -/
noncomputable def lawFlow (i : Fin N) : P2 (TupleH ν n m d) := lawP2 μ (Θ.nodeState i)

/-- The terminal law `Law X_N ∈ P₂(ℝⁿ)`. -/
noncomputable def lawTerm : P2 (EuclideanSpace ℝ (Fin n)) := lawP2 μ (Θ.xAt (Fin.last N))

variable (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n)))

/-- The drift `b(tᵢ, Θᵢ, ϱᵢ)_a` along the node state, read at the law `ϱᵢ`. -/
noncomputable def evalAtB (i : Fin N) (a : Fin n) (ω : Ω) : ℝ :=
  C.b (gridPt T N i) (Θ.nodeState i ω) (ϱ i) a

/-- The forward integrand `(σ_{a·}, h_a)(tᵢ, Θᵢ, ϱᵢ) ∈ ℝᵈ ⊕₂ L²(ν)` along the node state, read at
the law `ϱᵢ`. -/
noncomputable def evalAtS (i : Fin N) (a : Fin n) (ω : Ω) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν) :=
  integrandCoordEquiv ν (Fin n) (Fin d)
    (toLp 2 (C.σ (gridPt T N i) (Θ.nodeState i ω) (ϱ i),
      C.h (gridPt T N i) (Θ.nodeState i ω) (ϱ i))) a

/-- The driver `f(tᵢ, Θᵢ, ϱᵢ)_c` along the node state, read at the law `ϱᵢ`. -/
noncomputable def evalAtF (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  C.f (gridPt T N i) (Θ.nodeState i ω) (ϱ i) c

/-- The terminal value `g(X_N, ρ)_c` along the terminal state, read at the law `ρ`. -/
noncomputable def evalAtG (c : Fin m) (ω : Ω) : ℝ :=
  C.g (Θ.xAt (Fin.last N) ω) ρ c

theorem evalB_eq_evalAtB : Θ.evalB C T = Θ.evalAtB C T Θ.lawFlow := rfl

theorem evalS_eq_evalAtS : Θ.evalS C T = Θ.evalAtS C T Θ.lawFlow := rfl

theorem evalF_eq_evalAtF : Θ.evalF C T = Θ.evalAtF C T Θ.lawFlow := rfl

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
theorem evalG_eq_evalAtG : Θ.evalG C = Θ.evalAtG C Θ.lawTerm := rfl

/-! ### Adaptedness -/

section Adapted

variable {Θ C T}
variable (hT : 0 ≤ T) (hJ : JointBorel T C)
include hT hJ

omit [IsProbabilityMeasure μ] in
theorem adapted_evalAtB (i : Fin N) (a : Fin n) :
    StronglyMeasurable[D.ℱ i.castSucc] (Θ.evalAtB C T ϱ i a) :=
  (PiLp.continuous_apply 2 _ a).comp_stronglyMeasurable
    (stronglyMeasurable_comp_nodeState (measurable_section_of_borelW2 hJ.b_meas
      ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩ _) i)

omit [IsProbabilityMeasure μ] in
theorem adapted_evalAtS (i : Fin N) (a : Fin n) :
    StronglyMeasurable[D.ℱ i.castSucc] (Θ.evalAtS C T ϱ i a) := by
  have ht : gridPt T N i ∈ Set.Icc (0 : ℝ) T := ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩
  have hσ := stronglyMeasurable_comp_nodeState (Θ := Θ)
    (measurable_section_of_borelW2 hJ.σ_meas ht (ϱ i)) i
  have hh := stronglyMeasurable_comp_nodeState (Θ := Θ)
    (measurable_section_of_borelW2 hJ.h_meas ht (ϱ i)) i
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin n × Fin d)
      × Lp (EuclideanSpace ℝ (Fin n)) 2 ν => integrandCoordEquiv ν (Fin n) (Fin d) (toLp 2 p) a :=
    (PiLp.continuous_apply 2 _ a).comp ((integrandCoordEquiv ν (Fin n) (Fin d)).continuous.comp
      (WithLp.prod_continuous_toLp 2 _ _))
  exact hc.comp_stronglyMeasurable (hσ.prodMk hh)

omit [IsProbabilityMeasure μ] in
theorem adapted_evalAtF (i : Fin N) (c : Fin m) :
    StronglyMeasurable[D.ℱ i.castSucc] (Θ.evalAtF C T ϱ i c) :=
  (PiLp.continuous_apply 2 _ c).comp_stronglyMeasurable
    (stronglyMeasurable_comp_nodeState (measurable_section_of_borelW2 hJ.f_meas
      ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩ _) i)

omit hT [IsProbabilityMeasure μ] in
theorem adapted_evalAtG (c : Fin m) : StronglyMeasurable[D.ℱ (Fin.last N)] (Θ.evalAtG C ρ c) :=
  (PiLp.continuous_apply 2 _ c).comp_stronglyMeasurable
    (((hJ.measurable_g_section _).comp
      (Θ.stronglyMeasurable_xAt (Fin.last N)).measurable).stronglyMeasurable)

end Adapted

/-! ### The differences of the two readings -/

section Differences

variable {Θ C T} {Lμ : ℝ}

/-- The forward integrands read at two laws differ by the forward integrand of the differences of
the diffusion and the jump coefficient. -/
theorem evalS_sub_evalAtS (i : Fin N) (a : Fin n) (ω : Ω) :
    Θ.evalS C T i a ω - Θ.evalAtS C T ϱ i a ω
      = integrandCoordEquiv ν (Fin n) (Fin d)
        (toLp 2 (C.σ (gridPt T N i) (Θ.nodeState i ω) (Θ.lawFlow i)
            - C.σ (gridPt T N i) (Θ.nodeState i ω) (ϱ i),
          C.h (gridPt T N i) (Θ.nodeState i ω) (Θ.lawFlow i)
            - C.h (gridPt T N i) (Θ.nodeState i ω) (ϱ i))) a :=
  integrandCoordEquiv_sub _ _ _ _ a

/-- **The drift differences at a node**: under Assumption C.1,
`∑ₐ (b(tᵢ, Θᵢ, μᵢ)_a − b(tᵢ, Θᵢ, ϱᵢ)_a)² ≤ (L_μ W₂(μᵢ, ϱᵢ))²` at every point. -/
theorem sum_evalB_sub_evalAtB_sq_le (hT : 0 ≤ T) (hC : AssumptionC1 T Lμ C) (i : Fin N)
    (ω : Ω) :
    ∑ a, (Θ.evalB C T i a ω - Θ.evalAtB C T ϱ i a ω) ^ 2
      ≤ (Lμ * w2H (Θ.lawFlow i) (ϱ i)) ^ 2 := by
  have ht : gridPt T N i ∈ Set.Icc (0 : ℝ) T := ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩
  have h := hC.interior.b _ ht (Θ.nodeState i ω) (Θ.lawFlow i) (ϱ i)
  have e : ∑ a, (Θ.evalB C T i a ω - Θ.evalAtB C T ϱ i a ω) ^ 2
      = ‖C.b (gridPt T N i) (Θ.nodeState i ω) (Θ.lawFlow i)
          - C.b (gridPt T N i) (Θ.nodeState i ω) (ϱ i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      rfl
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **The forward-integrand differences at a node**: under Assumption C.1,
`∑ₐ ‖(σ_{a·}, h_a)(tᵢ, Θᵢ, μᵢ) − (σ_{a·}, h_a)(tᵢ, Θᵢ, ϱᵢ)‖² ≤ 2 (L_μ W₂(μᵢ, ϱᵢ))²` at every
point. -/
theorem sum_norm_evalS_sub_evalAtS_sq_le (hT : 0 ≤ T) (hC : AssumptionC1 T Lμ C) (i : Fin N)
    (ω : Ω) :
    ∑ a, ‖Θ.evalS C T i a ω - Θ.evalAtS C T ϱ i a ω‖ ^ 2
      ≤ 2 * (Lμ * w2H (Θ.lawFlow i) (ϱ i)) ^ 2 := by
  have ht : gridPt T N i ∈ Set.Icc (0 : ℝ) T := ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩
  have hσ := hC.interior.σ _ ht (Θ.nodeState i ω) (Θ.lawFlow i) (ϱ i)
  have hh := hC.interior.h _ ht (Θ.nodeState i ω) (Θ.lawFlow i) (ϱ i)
  simp only [evalS_sub_evalAtS]
  rw [← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have e1 := pow_le_pow_left₀ (norm_nonneg _) hσ 2
  have e2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
  linarith

/-- **The driver differences at a node**: under Assumption C.1,
`∑_c (f(tᵢ, Θᵢ, μᵢ)_c − f(tᵢ, Θᵢ, ϱᵢ)_c)² ≤ (L_μ W₂(μᵢ, ϱᵢ))²` at every point. -/
theorem sum_evalF_sub_evalAtF_sq_le (hT : 0 ≤ T) (hC : AssumptionC1 T Lμ C) (i : Fin N)
    (ω : Ω) :
    ∑ c, (Θ.evalF C T i c ω - Θ.evalAtF C T ϱ i c ω) ^ 2
      ≤ (Lμ * w2H (Θ.lawFlow i) (ϱ i)) ^ 2 := by
  have ht : gridPt T N i ∈ Set.Icc (0 : ℝ) T := ⟨gridPt_nonneg hT N i, gridPt_le hT i.isLt.le⟩
  have h := hC.interior.f _ ht (Θ.nodeState i ω) (Θ.lawFlow i) (ϱ i)
  have e : ∑ c, (Θ.evalF C T i c ω - Θ.evalAtF C T ϱ i c ω) ^ 2
      = ‖C.f (gridPt T N i) (Θ.nodeState i ω) (Θ.lawFlow i)
          - C.f (gridPt T N i) (Θ.nodeState i ω) (ϱ i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      rfl
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The terminal differences**: under Assumption C.1,
`∑_c (g(X_N, Law X_N)_c − g(X_N, ρ)_c)² ≤ (L_μ W₂(Law X_N, ρ))²` at every point. -/
theorem sum_evalG_sub_evalAtG_sq_le (hC : AssumptionC1 T Lμ C) (ω : Ω) :
    ∑ c, (Θ.evalG C c ω - Θ.evalAtG C ρ c ω) ^ 2 ≤ (Lμ * w2P Θ.lawTerm ρ) ^ 2 := by
  have h := hC.terminal (Θ.xAt (Fin.last N) ω) Θ.lawTerm ρ
  have e : ∑ c, (Θ.evalG C c ω - Θ.evalAtG C ρ c ω) ^ 2
      = ‖C.g (Θ.xAt (Fin.last N) ω) Θ.lawTerm - C.g (Θ.xAt (Fin.last N) ω) ρ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      rfl
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end Differences

/-! ### Square integrability -/

section MemLp

variable {Θ C T} {Lμ L : ℝ} {ℱ : Filtration ℝ mΩ}

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- A variable within a constant of a square-integrable one, at every point, is square
integrable. -/
theorem memLp_of_sub_bounded [IsFiniteMeasure μ] {W : Type*} [NormedAddCommGroup W]
    {F G : Ω → W} (hG : MemLp G 2 μ) (hF : AEStronglyMeasurable F μ) (K : ℝ)
    (h : ∀ ω, ‖G ω - F ω‖ ≤ K) : MemLp F 2 μ := by
  have hd : MemLp (fun ω => G ω - F ω) 2 μ :=
    MemLp.of_bound (hG.aestronglyMeasurable.sub hF) K (Eventually.of_forall h)
  have e : F = fun ω => G ω - (G ω - F ω) := funext fun ω => by abel
  rw [e]
  exact hG.sub hd

variable (hT : 0 ≤ T) (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T)
  (hL : ∀ i < N, DiagonalLipschitzHAt ℱ μ (gridPt T N i) L C)
  (hLT : TerminalLipschitz ℱ μ T L C.g) (hC : AssumptionC1 T Lμ C)
include hT hJ hD hC

include hL in
theorem memLp_evalAtB (i : Fin N) (a : Fin n) : MemLp (Θ.evalAtB C T ϱ i a) 2 μ := by
  refine memLp_of_sub_bounded (memLp_evalB (Θ := Θ) hT hJ hD hL i a)
    ((adapted_evalAtB ϱ hT hJ i a).mono (D.le_ambient _)).aestronglyMeasurable
    (|Lμ * w2H (Θ.lawFlow i) (ϱ i)|) fun ω => ?_
  have h := Θ.sum_evalB_sub_evalAtB_sq_le ϱ hT hC i ω
  have h1 : (Θ.evalB C T i a ω - Θ.evalAtB C T ϱ i a ω) ^ 2
      ≤ ∑ a, (Θ.evalB C T i a ω - Θ.evalAtB C T ϱ i a ω) ^ 2 :=
    Finset.single_le_sum (f := fun a => (Θ.evalB C T i a ω - Θ.evalAtB C T ϱ i a ω) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp (h1.trans h)

include hL in
theorem memLp_evalAtS (i : Fin N) (a : Fin n) : MemLp (Θ.evalAtS C T ϱ i a) 2 μ := by
  refine memLp_of_sub_bounded (memLp_evalS (Θ := Θ) hT hJ hD hL i a)
    ((adapted_evalAtS ϱ hT hJ i a).mono (D.le_ambient _)).aestronglyMeasurable
    (Real.sqrt (2 * (Lμ * w2H (Θ.lawFlow i) (ϱ i)) ^ 2)) fun ω => ?_
  have h := Θ.sum_norm_evalS_sub_evalAtS_sq_le ϱ hT hC i ω
  have h1 : ‖Θ.evalS C T i a ω - Θ.evalAtS C T ϱ i a ω‖ ^ 2
      ≤ ∑ a, ‖Θ.evalS C T i a ω - Θ.evalAtS C T ϱ i a ω‖ ^ 2 :=
    Finset.single_le_sum (f := fun a => ‖Θ.evalS C T i a ω - Θ.evalAtS C T ϱ i a ω‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact Real.le_sqrt_of_sq_le (h1.trans h)

include hL in
theorem memLp_evalAtF (i : Fin N) (c : Fin m) : MemLp (Θ.evalAtF C T ϱ i c) 2 μ := by
  refine memLp_of_sub_bounded (memLp_evalF (Θ := Θ) hT hJ hD hL i c)
    ((adapted_evalAtF ϱ hT hJ i c).mono (D.le_ambient _)).aestronglyMeasurable
    (|Lμ * w2H (Θ.lawFlow i) (ϱ i)|) fun ω => ?_
  have h := Θ.sum_evalF_sub_evalAtF_sq_le ϱ hT hC i ω
  have h1 : (Θ.evalF C T i c ω - Θ.evalAtF C T ϱ i c ω) ^ 2
      ≤ ∑ c, (Θ.evalF C T i c ω - Θ.evalAtF C T ϱ i c ω) ^ 2 :=
    Finset.single_le_sum (f := fun c => (Θ.evalF C T i c ω - Θ.evalAtF C T ϱ i c ω) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp (h1.trans h)

include hLT in
theorem memLp_evalAtG (c : Fin m) : MemLp (Θ.evalAtG C ρ c) 2 μ := by
  refine memLp_of_sub_bounded (memLp_evalG (Θ := Θ) hT hJ hD hLT c)
    ((adapted_evalAtG ρ hJ c).mono (D.le_ambient _)).aestronglyMeasurable
    (|Lμ * w2P Θ.lawTerm ρ|) fun ω => ?_
  have h := Θ.sum_evalG_sub_evalAtG_sq_le ρ hC ω
  have h1 : (Θ.evalG C c ω - Θ.evalAtG C ρ c ω) ^ 2
      ≤ ∑ c, (Θ.evalG C c ω - Θ.evalAtG C ρ c ω) ^ 2 :=
    Finset.single_le_sum (f := fun c => (Θ.evalG C c ω - Θ.evalAtG C ρ c ω) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp (h1.trans h)

include hL hLT in
variable (Θ) in
/-- The coefficients of `C` along the node states of `Θ`, read at the law flow `ϱ` and the
terminal law `ρ`, as coefficient values of a vector tuple. -/
noncomputable def plugAlong : HVecCoeffData D n m where
  fwd a := ⟨fun i => Θ.evalAtB C T ϱ i a, fun i => Θ.evalAtS C T ϱ i a,
    fun i => memLp_evalAtB ϱ hT hJ hD hL hC i a, fun i => adapted_evalAtB ϱ hT hJ i a,
    fun i => memLp_evalAtS ϱ hT hJ hD hL hC i a, fun i => adapted_evalAtS ϱ hT hJ i a⟩
  bwd c := ⟨fun i => Θ.evalAtF C T ϱ i c, Θ.evalAtG C ρ c,
    fun i => memLp_evalAtF ϱ hT hJ hD hL hC i c, fun i => adapted_evalAtF ϱ hT hJ i c,
    memLp_evalAtG ρ hT hJ hD hLT hC c, adapted_evalAtG ρ hJ c⟩

end MemLp

/-! ### The estimator as second moments of paths -/

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The estimator of a vector tuple as second moments of paths**: with the coefficient values
`(b, s, f, g)` of the tuple, `E(r)` is `r` plus `∑_c E|Y_{c,N} − g_c|²`, the maximum over the nodes
of `∑ₐ E|X_{a,i+1} − X_{a,0} − ∑_{j ≤ i} (τ b_{a,j} + Iⱼ s_{a,j})|²` and the maximum over the nodes
of `∑_c E|Y_{c,i+1} − Y_{c,0} + ∑_{j ≤ i} (τ f_{c,j} − Iⱼ Z_{c,j}) − M_{c,i+1}|²`. -/
theorem EpiWith_eq [NeZero N] (Ψ : HVecTuple D n m) (r : ℝ) :
    Ψ.EpiWith r = r + ∑ c, ∫ ω, ((Ψ.bwd c).Y (Fin.last N) ω - (Ψ.bwd c).g ω) ^ 2 ∂μ
      + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∑ a, ∫ ω, ((Ψ.fwd a).X i.succ ω
          - (Ψ.fwd a).X 0 ω
          - cum (fun j => D.τ * (Ψ.fwd a).b j ω + D.incr j ((Ψ.fwd a).s j) ω) i.succ) ^ 2 ∂μ)
      + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => ∑ c, ∫ ω, ((Ψ.bwd c).Y i.succ ω
          - (Ψ.bwd c).Y 0 ω
          + cum (fun j => D.τ * (Ψ.bwd c).f j ω - D.incr j ((Ψ.bwd c).Z j) ω) i.succ
          - (Ψ.bwd c).M i.succ ω) ^ 2 ∂μ) := by
  have hT' : ∑ c, ‖(Ψ.bwdTuple c).rYT‖ ^ 2
      = ∑ c, ∫ ω, ((Ψ.bwd c).Y (Fin.last N) ω - (Ψ.bwd c).g ω) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun c _ => HGridTuple.norm_rYT_sq_eq _
  have hX : (fun i => ∑ a, ‖(Ψ.fwdTuple a).CX i‖ ^ 2)
      = fun i : Fin N => ∑ a, ∫ ω, ((Ψ.fwd a).X i.succ ω - (Ψ.fwd a).X 0 ω
          - cum (fun j => D.τ * (Ψ.fwd a).b j ω + D.incr j ((Ψ.fwd a).s j) ω) i.succ) ^ 2 ∂μ := by
    funext i
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HGridTuple.norm_CX_sq_eq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hs : ∀ j, (D.step j).incrFun ((Ψ.fwdTuple a).sv j) = D.incr j ((Ψ.fwd a).s j) :=
      fun j => (D.incr_eq j _ _).symm
    simp only [hs]
    rfl
  have hY : (fun i => ∑ c, ‖(Ψ.bwdTuple c).CY i‖ ^ 2)
      = fun i : Fin N => ∑ c, ∫ ω, ((Ψ.bwd c).Y i.succ ω - (Ψ.bwd c).Y 0 ω
          + cum (fun j => D.τ * (Ψ.bwd c).f j ω - D.incr j ((Ψ.bwd c).Z j) ω) i.succ
          - (Ψ.bwd c).M i.succ ω) ^ 2 ∂μ := by
    funext i
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [HGridTuple.norm_CY_sq_eq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hz : ∀ j, (D.step j).incrFun ((Ψ.bwdTuple c).Zv j) = D.incr j ((Ψ.bwd c).Z j) :=
      fun j => (D.incr_eq j _ _).symm
    simp only [hz]
    rfl
  unfold EpiWith
  rw [hT', hX, hY]

end HVecTuple

end Dissertation.CoupledFBSDEJ
