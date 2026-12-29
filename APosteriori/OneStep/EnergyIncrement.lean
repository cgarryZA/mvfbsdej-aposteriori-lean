/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.OneStep.StepVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The increment of the energy form over one step

Let `v` be a good field, `(y, k)` the solution of the one-step problem for `v` and
`w(x) = y(x) + τ f(x, y(x), k(x))` the next field. For an affine template `T` put

`V[v](x; T) = ⟪R_{∇v(x)} l_T(x), l_T(x)⟫ = sup_ξ (2 ⟪l_T(x), ξ⟫ + Q(ξ, ∇v(x) ξ))`.

If `w` is differentiable at `x` and `v` is differentiable at the state `U` after one step from `x`
almost surely, then, for `ξ = R_{∇w(x)} l_T(x)` and the energies `D_η` of the solutions at
`x + η ξ` and `x`,

`(ε / 8) limsup_{η → 0} η⁻² D_η ≤ E V[v](U; T) − V[w](x; T) + C τ ‖T‖² (1 + |x|²)`.

The difference quotients `ζ = δU / η` satisfy `2 ⟪l, ζ⟫ + Q(ζ, δV / η) ≤ 2 |l| |ζ| − c_Q |ζ|²`, so
the positive part of `2 ⟪l, ζ⟫ + Q(ζ, δV / η) − V[v](U; T)` is at most `|l|² / c_Q`, vanishes for
`|ζ| ≥ 2 |l| / c_Q`, and tends to `0` by the differentiability of `v` at `U`.

## Main definitions

* `StepConst.IsStep` — the data of one step: a good field, coefficients, the solutions of the
  one-step problem and the bounds of the next field.
* `nextField` — the next field.
* `StepConst.templateVal` — the value `V[v](x; T)`.
* `StepConst.CV` — the constant of the increment.

## Main statements

* `StepConst.IsGood.tendsto_posPart` — the positive part tends to `0`.
* `StepConst.IsStep.eventually_energy_le` — the bound of `η⁻² D_η` along a sequence `η → 0`.
* `StepConst.IsStep.templateVal_le` — the increment is at least `−C τ ‖T‖² (1 + |x|²)`.
-/

namespace APosteriori.OneStep

open MeasureTheory Filter Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {P : Measure Ω} {G : X →L[ℝ] Y} {v : X → Y} {τ Λ L T₀ β γ a : ℝ}

/-- The next field `x ↦ y(x) + τ f(x, y(x), k(x))`. -/
def nextField (c : PtCoeffs X Y A B) (τ : ℝ) (y : X → Y) (k : X → B) (x : X) : Y :=
  c.value τ x (y x) (k x)

namespace StepConst

variable (S : StepConst Λ L T₀ β γ a)

/-- The value `V[v](x; T) = ⟪R_{∇v(x)} l_T(x), l_T(x)⟫`. -/
noncomputable def templateVal [CompleteSpace X] [CompleteSpace Y] (G : X →L[ℝ] Y) (v : X → Y)
    (T : X × (X →L[ℝ] X)) (x : X) : ℝ :=
  energyVal G S.ε S.θ (fderiv ℝ v x) (affineEval T x)

/-- The constant of the increment of the energy form. -/
noncomputable def CV (G : X →L[ℝ] Y) (Cg : ℝ) : ℝ := S.CT G Cg * (2 / S.cQ ^ 2 + 1)

/-- One step of the recursion: coefficients with the Lipschitz bound and the monotonicity, a good
field `v`, solutions `(y(x), k(x))` of the one-step problem for `v`, and a good next field. -/
structure IsStep [IsProbabilityMeasure P] (S : StepConst Λ L T₀ β γ a) (N : CellNoise P G A B τ)
    (c : PtCoeffs X Y A B) (v : X → Y) (y : X → Y) (k : X → B) : Prop where
  Λ_nonneg : 0 ≤ Λ
  β_nonneg : 0 ≤ β
  γ_nonneg : 0 ≤ γ
  le_τ₀ : τ ≤ S.τ₀
  lipSq : c.LipSq Λ
  mono : c.Mono G N.GK β γ
  good : S.IsGood G v
  sol : ∀ x, IsOneStep N c v x (y x) (k x)
  good_next : S.IsGood G (nextField c τ y k)

variable {S}

theorem CV_nonneg (hΛ : 0 ≤ Λ) {Cg : ℝ} (hCg : 0 ≤ Cg) : 0 ≤ S.CV G Cg := by
  have := S.CT_nonneg (G := G) hΛ hCg
  unfold CV; positivity

theorem continuous_energyQ_prod (ε θ : ℝ) :
    Continuous fun q : X × Y => energyQ G ε θ q.1 q.2 := by
  unfold energyQ; fun_prop

/-! ### The positive part -/

/-- `2 ⟪l, ζ⟫ + Q(ζ, δv / η) ≤ 2 |l| |ζ| − c_Q |ζ|²` for the difference quotient `ζ = p / η`. -/
theorem IsGood.quotient_le (hv : S.IsGood G v) (u p l : X) (η : ℝ) :
    2 * inner ℝ l (η⁻¹ • p) + energyQ G S.ε S.θ (η⁻¹ • p) (η⁻¹ • (v (u + p) - v u))
      ≤ 2 * ‖l‖ * ‖η⁻¹ • p‖ - S.cQ * ‖η⁻¹ • p‖ ^ 2 := by
  have h1 := hv.energyQ_le (u + p) u
  rw [add_sub_cancel_left] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg η⁻¹)
  rw [energyQ_smul_smul]
  have h3 := real_inner_le_norm l (η⁻¹ • p)
  have h4 : ‖η⁻¹ • p‖ ^ 2 = η⁻¹ ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h4]
  linarith

/-- `2 ⟪l, ζ⟫ + Q(ζ, δv / η) ≤ |l|² / c_Q`. -/
theorem IsGood.quotient_le_div (hv : S.IsGood G v) (u p l : X) (η : ℝ) :
    2 * inner ℝ l (η⁻¹ • p) + energyQ G S.ε S.θ (η⁻¹ • p) (η⁻¹ • (v (u + p) - v u))
      ≤ ‖l‖ ^ 2 / S.cQ := by
  have hc := S.cQ_pos
  refine (hv.quotient_le u p l η).trans ?_
  rw [le_div_iff₀ hc]
  nlinarith [sq_nonneg (‖l‖ - S.cQ * ‖η⁻¹ • p‖)]

variable [FiniteDimensional ℝ X] [CompleteSpace X] [CompleteSpace Y]

/-- **The positive part tends to `0`**: at a point `u` of differentiability, for difference
quotients `ζ_j = p_j / η_j` along any increments `p_j`, the positive part of
`2 ⟪l, ζ_j⟫ + Q(ζ_j, δv / η_j) − ⟪R l, l⟫` tends to `0` as `η_j → 0`. -/
theorem IsGood.tendsto_posPart (hv : S.IsGood G v) {u : X} (hu : DifferentiableAt ℝ v u) (l : X)
    {η : ℕ → ℝ} (hη0 : ∀ j, 0 < η j) (hη : Tendsto η atTop (𝓝 0)) (p : ℕ → X) :
    Tendsto (fun j => max (2 * inner ℝ l ((η j)⁻¹ • p j)
        + energyQ G S.ε S.θ ((η j)⁻¹ • p j) ((η j)⁻¹ • (v (u + p j) - v u))
        - energyVal G S.ε S.θ (fderiv ℝ v u) l) 0) atTop (𝓝 0) := by
  have hc := S.cQ_pos
  have hε := S.ε_pos
  have hCv := S.Cv_nonneg G
  set A := fderiv ℝ v u with hA
  have hco : EnergyCoer G S.ε S.θ S.cQ A := hv.energyCoer_fderiv hu.hasFDerivAt
  have hAn : ‖A‖ ≤ S.Cv G := hv.norm_fderiv_le u
  set M := 2 * ‖l‖ / S.cQ with hM
  have hM0 : 0 ≤ M := by positivity
  set C := (2 * S.ε * S.Cv G + S.ε + ‖G‖) * M ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  rw [Metric.tendsto_atTop]
  intro e he
  set r := min 1 (e / (C + 1)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrC : r * C < e := by
    have h1 : r * (C + 1) ≤ e := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hu.hasFDerivAt).def hr0
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ᶠ j in atTop, η j < ρ / (M + 1) :=
    hη.eventually (gt_mem_nhds (by positivity))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h3
  refine ⟨J, fun j hj => ?_⟩
  have hηj := hη0 j
  set ζ := (η j)⁻¹ • p j with hζ
  have hpζ : p j = η j • ζ := by rw [hζ, smul_smul, mul_inv_cancel₀ hηj.ne', one_smul]
  have hVnn := hco.energyVal_nonneg hc l
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _), max_lt_iff]
  refine ⟨?_, he⟩
  rcases le_or_gt M ‖ζ‖ with hbig | hsmall
  · have h4 := hv.quotient_le u (p j) l (η j)
    rw [← hζ] at h4
    have h5 : 2 * ‖l‖ ≤ S.cQ * ‖ζ‖ := by
      rw [hM, div_le_iff₀ hc] at hbig; linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg ζ)
    nlinarith
  · have h4 : ‖p j‖ < ρ := by
      rw [hpζ, norm_smul, Real.norm_of_nonneg hηj.le]
      have h5 := hJ j hj
      rw [lt_div_iff₀ (by positivity)] at h5
      nlinarith [norm_nonneg ζ]
    have h5 := h2 (by rwa [dist_zero_right] : dist (p j) 0 < ρ)
    set q := (η j)⁻¹ • (v (u + p j) - v u) - A ζ with hq
    have h6 : ‖q‖ ≤ r * ‖ζ‖ := by
      have e1 : q = (η j)⁻¹ • (v (u + p j) - v u - A (p j)) := by
        rw [hq, hζ, map_smul, ← smul_sub]
      rw [e1, hζ, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hηj.le)]
      nlinarith [mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hηj.le)]
    have h7 : (η j)⁻¹ • (v (u + p j) - v u) = A ζ + q := by rw [hq]; abel
    have h8 := hco.le_energyVal hc l ζ
    have h9 : energyQ G S.ε S.θ ζ (A ζ + q) = energyQ G S.ε S.θ ζ (A ζ)
        + (2 * S.ε * inner ℝ (A ζ) q + S.ε * ‖q‖ ^ 2 - inner ℝ (G ζ) q) := by
      rw [energyQ, energyQ, norm_add_sq_real, inner_add_right]; ring
    have hqM : ‖q‖ ≤ r * M := h6.trans (by gcongr)
    have hAζ : ‖A ζ‖ ≤ S.Cv G * M := (A.le_opNorm ζ).trans (by gcongr)
    have hGζ : ‖G ζ‖ ≤ ‖G‖ * M := (G.le_opNorm ζ).trans (by gcongr)
    have k1 : inner ℝ (A ζ) q ≤ S.Cv G * M * (r * M) :=
      (real_inner_le_norm _ _).trans (by gcongr)
    have k2 : -inner ℝ (G ζ) q ≤ ‖G‖ * M * (r * M) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (by gcongr))
    have k3 : ‖q‖ ^ 2 ≤ r * M ^ 2 := by
      calc ‖q‖ ^ 2 ≤ (r * M) ^ 2 := by gcongr
        _ = r * (r * M ^ 2) := by ring
        _ ≤ 1 * (r * M ^ 2) := by gcongr
        _ = r * M ^ 2 := one_mul _
    have k4 : 2 * S.ε * inner ℝ (A ζ) q + S.ε * ‖q‖ ^ 2 - inner ℝ (G ζ) q ≤ r * C := by
      have j1 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 2 * S.ε)
      have j2 := mul_le_mul_of_nonneg_left k3 hε.le
      have e1 : r * C = 2 * S.ε * (S.Cv G * M * (r * M)) + S.ε * (r * M ^ 2)
          + ‖G‖ * M * (r * M) := by rw [hC]; ring
      rw [e1]
      linarith
    rw [h7, h9]
    linarith

/-! ### The values along the state after one step -/

section Integrable

variable [FiniteDimensional ℝ Y] {U : Lp X 2 P}

omit [FiniteDimensional ℝ X] [CompleteSpace X] in
theorem integrable_norm_affineEval_sq [IsProbabilityMeasure P] (T : X × (X →L[ℝ] X))
    (U : Lp X 2 P) : Integrable (fun ω => ‖affineEval T (U ω)‖ ^ 2) P := by
  have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (CellNoise.affineLp P T U))).1 (Lp.memLp _)
  refine h1.congr ?_
  filter_upwards [CellNoise.coeFn_affineLp T U] with ω h
  rw [h]

omit [FiniteDimensional ℝ Y] in
theorem measurable_templateVal [MeasurableSpace X] [BorelSpace X] (T : X × (X →L[ℝ] X)) :
    Measurable (S.templateVal G v T) := by
  borelize (X →L[ℝ] Y)
  exact measurable_energyVal_comp (measurable_fderiv ℝ v) (continuous_affineEval T).measurable

omit [FiniteDimensional ℝ Y] in
/-- The values of a good field along a square-integrable state are integrable. -/
theorem IsGood.integrable_templateVal [IsProbabilityMeasure P] (hv : S.IsGood G v)
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ v (U ω)) (T : X × (X →L[ℝ] X)) :
    Integrable (fun ω => S.templateVal G v T (U ω)) P := by
  borelize X
  have hm := (S.measurable_templateVal (G := G) (v := v) T).comp
    (Lp.stronglyMeasurable U).measurable
  refine ((integrable_norm_affineEval_sq T U).div_const S.cQ).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hd] with ω h
  have hco := hv.energyCoer_fderiv h.hasFDerivAt
  change ‖energyVal _ _ _ _ _‖ ≤ _
  rw [Real.norm_of_nonneg (hco.energyVal_nonneg S.cQ_pos _)]
  exact hco.energyVal_le S.cQ_pos _

end Integrable

/-! ### The increment -/

section Increment

variable [IsProbabilityMeasure P] {N : CellNoise P G A B τ} {c : PtCoeffs X Y A B} {y : X → Y}
  {k : X → B}

/-- The state after one step from `x`. -/
noncomputable def state (N : CellNoise P G A B τ) (c : PtCoeffs X Y A B) (y : X → Y) (k : X → B)
    (x : X) : Lp X 2 P := N.next c x (y x) (k x)

/-- The energy `D = τ ‖δk‖² + E|δΔM|²` of the solutions at `x'` and `x`. -/
noncomputable def IsStep.energy (h : S.IsStep N c v y k) (x' x : X) : ℝ :=
  N.pairEnergy (fieldLp h.good.lipschitzWith (state N c y k x'))
    (fieldLp h.good.lipschitzWith (state N c y k x)) (y x') (y x) (k x') (k x)

omit [FiniteDimensional ℝ X] [CompleteSpace X] [CompleteSpace Y] in
theorem IsStep.energy_nonneg (h : S.IsStep N c v y k) (x' x : X) : 0 ≤ h.energy x' x :=
  N.pairEnergy_nonneg _ _

/-- The positive part of the difference quotient of the energy tends to `0` in mean. -/
theorem IsGood.tendsto_integral_posPart (hv : S.IsGood G v) {U : Lp X 2 P}
    (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ v (U ω)) (T : X × (X →L[ℝ] X)) {η : ℕ → ℝ}
    (hη0 : ∀ j, 0 < η j) (hη : Tendsto η atTop (𝓝 0)) (U' : ℕ → Lp X 2 P) :
    let R := fun j ω => max (2 * inner ℝ (affineEval T (U ω)) ((η j)⁻¹ • (U' j ω - U ω))
        + energyQ G S.ε S.θ ((η j)⁻¹ • (U' j ω - U ω))
          ((η j)⁻¹ • (v (U ω + (U' j ω - U ω)) - v (U ω)))
        - S.templateVal G v T (U ω)) 0
    (∀ j, Integrable (R j) P) ∧ Tendsto (fun j => ∫ ω, R j ω ∂P) atTop (𝓝 0) := by
  intro R
  borelize X
  have hUm := Lp.stronglyMeasurable U
  have hvc := hv.lipschitzWith.continuous
  have hRm : ∀ j, AEStronglyMeasurable (R j) P := fun j => by
    have m1 : StronglyMeasurable fun ω => (η j)⁻¹ • (U' j ω - U ω) :=
      ((Lp.stronglyMeasurable (U' j)).sub hUm).const_smul _
    have m2 : StronglyMeasurable fun ω => affineEval T (U ω) :=
      (continuous_affineEval T).comp_stronglyMeasurable hUm
    have m3 : StronglyMeasurable fun ω =>
        (η j)⁻¹ • (v (U ω + (U' j ω - U ω)) - v (U ω)) :=
      ((hvc.comp_stronglyMeasurable
        (hUm.add ((Lp.stronglyMeasurable (U' j)).sub hUm))).sub
        (hvc.comp_stronglyMeasurable hUm)).const_smul _
    have m4 := (continuous_energyQ_prod (G := G) S.ε S.θ).comp_stronglyMeasurable
      (m1.prodMk m3)
    have m5 := ((S.measurable_templateVal (G := G) (v := v) T).comp
      hUm.measurable).stronglyMeasurable
    exact ((((((m2.inner m1).const_mul 2).add m4).sub m5).sup
      stronglyMeasurable_const)).aestronglyMeasurable
  have hbd : ∀ j, ∀ᵐ ω ∂P, ‖R j ω‖ ≤ ‖affineEval T (U ω)‖ ^ 2 / S.cQ := fun j => by
    filter_upwards [hd] with ω h
    have hco := hv.energyCoer_fderiv h.hasFDerivAt
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have h1 := hv.quotient_le_div (U ω) (U' j ω - U ω) (affineEval T (U ω)) (η j)
    have h2 : 0 ≤ S.templateVal G v T (U ω) := hco.energyVal_nonneg S.cQ_pos _
    have h3 := S.cQ_pos
    exact max_le (by linarith) (by positivity)
  have hbi := (integrable_norm_affineEval_sq T U).div_const S.cQ
  refine ⟨fun j => hbi.mono' (hRm j) (hbd j), ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ))
    (bound := fun ω => ‖affineEval T (U ω)‖ ^ 2 / S.cQ) hRm hbi hbd (by
      filter_upwards [hd] with ω h
      exact hv.tendsto_posPart h (affineEval T (U ω)) hη0 hη fun j => U' j ω - U ω)
  simpa using h

variable (h : S.IsStep N c v y k) {x : X}
  (hd : ∀ᵐ ω ∂P, DifferentiableAt ℝ v (state N c y k x ω))
  (hx : DifferentiableAt ℝ (nextField c τ y k) x) {Cg : ℝ} (hCg : 0 ≤ Cg)
  (hg : ‖c.b x (y x) (k x)‖ ^ 2 + ‖c.s x (y x) (k x)‖ ^ 2 ≤ Cg * (1 + ‖x‖ ^ 2))
include h hd hx hCg hg

/-- **The increment of the energy form**: along `η_j → 0`, for the maximiser
`ξ = R_{∇w(x)} l_T(x)` of the next field `w`, and every `δ > 0`, eventually
`(ε / 8) η_j⁻² D_{η_j} + V[w](x; T) ≤ E V[v](U; T) + C_V τ ‖T‖² (1 + |x|²) + δ`. -/
theorem IsStep.eventually_energy_le (T : X × (X →L[ℝ] X)) {η : ℕ → ℝ} (hη0 : ∀ j, 0 < η j)
    (hη : Tendsto η atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    let ξ := Ring.inverse (energyOp G S.ε S.θ (fderiv ℝ (nextField c τ y k) x)) (affineEval T x)
    ∀ᶠ j in atTop, S.ε / 8 * (h.energy (x + η j • ξ) x / η j ^ 2)
        + S.templateVal G (nextField c τ y k) T x
      ≤ ∫ ω, S.templateVal G v T (state N c y k x ω) ∂P
        + S.CV G Cg * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2) + δ := by
  intro ξ
  have hτ := N.τ_pos
  have hc := S.cQ_pos
  set w := nextField c τ y k with hw
  set U := state N c y k x with hU
  have hco := h.good_next.energyCoer_fderiv hx.hasFDerivAt
  set U' : ℕ → Lp X 2 P := fun j => state N c y k (x + η j • ξ) with hU'
  obtain ⟨hRi, hRt⟩ := h.good.tendsto_integral_posPart hd T hη0 hη U'
  set R := fun j ω => max (2 * inner ℝ (affineEval T (U ω)) ((η j)⁻¹ • (U' j ω - U ω))
        + energyQ G S.ε S.θ ((η j)⁻¹ • (U' j ω - U ω))
          ((η j)⁻¹ • (v (U ω + (U' j ω - U ω)) - v (U ω)))
        - S.templateVal G v T (U ω)) 0 with hR
  -- the start of the step
  set s : ℕ → ℝ := fun j => 2 * inner ℝ (affineEval T x) ξ
    + energyQ G S.ε S.θ ξ ((η j)⁻¹ • (w (x + η j • ξ) - w x)) with hs
  have hst : Tendsto s atTop (𝓝 (S.templateVal G w T x)) := by
    have h1 := (hx.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero
    have h2 : Tendsto η atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hη, Eventually.of_forall fun j => (hη0 j).ne'⟩
    have h3 := ((continuous_energyQ (G := G) (ε := S.ε) (θ := S.θ) ξ).tendsto _).comp (h1.comp h2)
    have h4 := h3.const_add (2 * inner ℝ (affineEval T x) ξ)
    rw [hco.energyVal_eq hc] at h4
    exact h4
  -- the inequality at a fixed scale
  have key : ∀ j, S.ε / 8 * (h.energy (x + η j • ξ) x / η j ^ 2) + s j
      ≤ ∫ ω, S.templateVal G v T (U ω) ∂P + ∫ ω, R j ω ∂P
        + S.CV G Cg * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2) := fun j => by
    have hηj := hη0 j
    have hηj2 : 0 < η j ^ 2 := by positivity
    have h1 := energy_template_le h.good h.lipSq h.Λ_nonneg h.mono h.β_nonneg h.γ_nonneg h.le_τ₀
      (h.sol (x + η j • ξ)) (h.sol x) (h.good_next.norm_sub_le _ _) hCg hg (η j • T)
    rw [add_sub_cancel_left] at h1
    have hVi := h.good.integrable_templateVal hd T
    have h2 : ∫ ω, (2 * inner ℝ (affineEval (η j • T) (U ω)) ((U' j - U) ω)
          + energyQ G S.ε S.θ ((U' j - U) ω) ((fieldLp h.good.lipschitzWith (U' j)
            - fieldLp h.good.lipschitzWith U) ω)) ∂P
        ≤ η j ^ 2 * (∫ ω, S.templateVal G v T (U ω) ∂P + ∫ ω, R j ω ∂P) := by
      rw [← integral_add hVi (hRi j), ← integral_const_mul]
      refine integral_mono_ae ?_ ((hVi.add (hRi j)).const_mul _) ?_
      · refine Integrable.add (Integrable.const_mul ?_ 2) (integral_energyQ S.ε S.θ _ _).1
        refine (L2.integrable_inner (𝕜 := ℝ) (CellNoise.affineLp P (η j • T) U) (U' j - U)).congr ?_
        filter_upwards [CellNoise.coeFn_affineLp (η j • T) U] with ω e
        rw [e]
      · filter_upwards [Lp.coeFn_sub (U' j) U, Lp.coeFn_sub (fieldLp h.good.lipschitzWith (U' j))
          (fieldLp h.good.lipschitzWith U), coeFn_fieldLp h.good.lipschitzWith (U' j),
          coeFn_fieldLp h.good.lipschitzWith U] with ω e1 e2 e3 e4
        rw [e1, e2, Pi.sub_apply, Pi.sub_apply, e3, e4]
        have e5 := le_max_left (2 * inner ℝ (affineEval T (U ω)) ((η j)⁻¹ • (U' j ω - U ω))
          + energyQ G S.ε S.θ ((η j)⁻¹ • (U' j ω - U ω))
            ((η j)⁻¹ • (v (U ω + (U' j ω - U ω)) - v (U ω)))
          - S.templateVal G v T (U ω)) 0
        rw [add_sub_cancel, energyQ_smul_smul, inner_smul_right] at e5
        have e6 := mul_le_mul_of_nonneg_left e5 hηj2.le
        have e7 : η j ^ 2 * (2 * ((η j)⁻¹ * inner ℝ (affineEval T (U ω)) (U' j ω - U ω))
              + (η j)⁻¹ ^ 2 * energyQ G S.ε S.θ (U' j ω - U ω) (v (U' j ω) - v (U ω))
              - S.templateVal G v T (U ω))
            = 2 * (η j * inner ℝ (affineEval T (U ω)) (U' j ω - U ω))
              + energyQ G S.ε S.θ (U' j ω - U ω) (v (U' j ω) - v (U ω))
              - η j ^ 2 * S.templateVal G v T (U ω) := by field_simp
        rw [e7] at e6
        rw [affineEval_smul, inner_smul_left, RCLike.conj_to_real]
        have e8 : R j ω = max (2 * ((η j)⁻¹ * inner ℝ (affineEval T (U ω)) (U' j ω - U ω))
              + (η j)⁻¹ ^ 2 * energyQ G S.ε S.θ (U' j ω - U ω) (v (U' j ω) - v (U ω))
              - S.templateVal G v T (U ω)) 0 := by
          simp only [hR]
          rw [add_sub_cancel, energyQ_smul_smul, inner_smul_right]
        rw [e8, mul_add]
        linarith
    have h3 : 2 * inner ℝ (affineEval (η j • T) x) (η j • ξ)
          + energyQ G S.ε S.θ (η j • ξ) (w (x + η j • ξ) - w x) = η j ^ 2 * s j := by
      have e1 : w (x + η j • ξ) - w x = η j • ((η j)⁻¹ • (w (x + η j • ξ) - w x)) := by
        rw [smul_smul, mul_inv_cancel₀ hηj.ne', one_smul]
      rw [e1, energyQ_smul_smul, affineEval_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hs]
      ring
    have h4 : ‖ξ‖ ^ 2 ≤ 2 / S.cQ ^ 2 * (‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by
      have e1 := pow_le_pow_left₀ (norm_nonneg _) (hco.norm_inverse_le hc (affineEval T x)) 2
      rw [div_pow] at e1
      refine e1.trans ((div_le_div_of_nonneg_right (norm_affineEval_sq_le T x)
        (sq_nonneg _)).trans (le_of_eq (by ring)))
    have h5 : S.CT G Cg * τ * (‖η j • ξ‖ ^ 2 + ‖η j • T‖ ^ 2 * (1 + ‖x‖ ^ 2))
        ≤ η j ^ 2 * (S.CV G Cg * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by
      have hCT := S.CT_nonneg (G := G) h.Λ_nonneg hCg
      rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
      calc S.CT G Cg * τ * (η j ^ 2 * ‖ξ‖ ^ 2 + η j ^ 2 * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2))
          = S.CT G Cg * τ * η j ^ 2 * (‖ξ‖ ^ 2 + ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by ring
        _ ≤ S.CT G Cg * τ * η j ^ 2 * (2 / S.cQ ^ 2 * (‖T‖ ^ 2 * (1 + ‖x‖ ^ 2))
            + ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by gcongr
        _ = _ := by unfold CV; ring
    have h6 : S.ε / 8 * h.energy (x + η j • ξ) x + η j ^ 2 * s j
        ≤ η j ^ 2 * (∫ ω, S.templateVal G v T (U ω) ∂P + ∫ ω, R j ω ∂P)
          + η j ^ 2 * (S.CV G Cg * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by
      rw [← h3]
      exact h1.trans (add_le_add h2 h5)
    refine le_of_mul_le_mul_left ?_ hηj2
    have e9 : η j ^ 2 * (S.ε / 8 * (h.energy (x + η j • ξ) x / η j ^ 2) + s j)
        = S.ε / 8 * h.energy (x + η j • ξ) x + η j ^ 2 * s j := by field_simp
    rw [e9]
    linarith
  have h7 : ∀ᶠ j in atTop, S.templateVal G w T x - δ / 2 < s j :=
    hst.eventually (lt_mem_nhds (by linarith))
  have h8 : ∀ᶠ j in atTop, ∫ ω, R j ω ∂P < δ / 2 :=
    hRt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h7, h8] with j a1 a2
  have := key j
  linarith

/-- **The increment is bounded below**: `V[w](x; T) ≤ E V[v](U; T) + C_V τ ‖T‖² (1 + |x|²)`. -/
theorem IsStep.templateVal_le (T : X × (X →L[ℝ] X)) :
    S.templateVal G (nextField c τ y k) T x
      ≤ ∫ ω, S.templateVal G v T (state N c y k x ω) ∂P
        + S.CV G Cg * τ * ‖T‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := h.eventually_energy_le hd hx hCg hg T (η := fun j : ℕ => 1 / ((j : ℝ) + 1))
    (fun j => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat hδ
  obtain ⟨j, hj⟩ := h1.exists
  have h2 := S.ε_pos
  have h3 : 0 ≤ S.ε / 8 * (h.energy (x + (1 / ((j : ℝ) + 1))
      • Ring.inverse (energyOp G S.ε S.θ (fderiv ℝ (nextField c τ y k) x)) (affineEval T x)) x
        / (1 / ((j : ℝ) + 1)) ^ 2) := by
    have := h.energy_nonneg (x + (1 / ((j : ℝ) + 1))
      • Ring.inverse (energyOp G S.ε S.θ (fderiv ℝ (nextField c τ y k) x)) (affineEval T x)) x
    positivity
  linarith

end Increment

end StepConst

end APosteriori.OneStep
