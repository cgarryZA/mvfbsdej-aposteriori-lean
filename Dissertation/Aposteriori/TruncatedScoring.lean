/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.InfMarkFeatures
import Dissertation.Aposteriori.HVecBare

/-!
# Truncated increments and the energy of a mark shape

The increments of the marks in a measurable set `s` act on the integrands in `L²(ν|_s)`: an
integrand `u` is extended by zero to `1_s u ∈ L²(ν)`, a linear isometry, and its increment is the
increment of `1_s u`. Over the infinite-activity measure `ν(de) = Λ e⁻² de` on `(0, 1]` the energy
of a mark shape `∑ₖ wₖ qₖ` of the weighted features is `Λ |w|²` in `L²(ν)` and
`wᵀ (ΛI − Σ(η)) w` in `L²(ν|_{(η,∞)})`, with `Σ(η)` the Gram of the features on `(0, η]`.

## Main definitions

* `Dissertation.Aposteriori.extendByZeroL2` — extension by zero `L²(μ|_s) → L²(μ)`.
* `Dissertation.CoupledFBSDEJ.HGridDrivers.restrictIntegrand` — grid drivers with the integrands
  restricted along a linear isometry.

## Main statements

* `Dissertation.Aposteriori.norm_sq_eq_sum_of_ae_eq` — the squared `L²` norm of `∑ₖ wₖ fₖ`.
* `Dissertation.Aposteriori.norm_sq_shape_nuInf` — the energy `Λ |w|²` in `L²(ν)`.
* `Dissertation.Aposteriori.norm_sq_shape_nuInf_restrict` — the energy `wᵀ (ΛI − Σ(η)) w` in
  `L²(ν|_{(η,∞)})`.
* `Dissertation.CoupledFBSDEJ.sum_integral_norm_sq_of_shift` — the integrand energy of a candidate
  whose jump integrands are shifted by `aᵢ v`.
-/

open MeasureTheory Filter
open scoped Matrix

namespace Dissertation.Aposteriori

/-! ### Extension by zero -/

section ExtendByZero

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {s : Set α} (hs : MeasurableSet s)

/-- Extension by zero `L²(μ|_s) → L²(μ)`, `f ↦ 1_s f`, a linear isometry for a measurable
`s`. -/
noncomputable def extendByZeroL2 : Lp ℝ 2 (μ.restrict s) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun f := ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp f)).toLp (s.indicator f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have h := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add f g)
    rwa [Set.indicator_add'] at h
  map_smul' r f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have h := (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul r f)
    refine h.trans (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  norm_map' f := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs,
      Lp.norm_def]

end ExtendByZero

/-! ### The energy of a mark shape -/

section Energy

/-- The squared `L²` norm of an element almost everywhere equal to `∑ₖ wₖ fₖ` is
`∑ₖ ∑ₗ wₖ wₗ ∫ fₖ fₗ dμ`, when every product `fₖ fₗ` is integrable. -/
theorem norm_sq_eq_sum_of_ae_eq {E : Type*} [MeasurableSpace E] {μ : Measure E} {J : ℕ}
    (f : Fin J → E → ℝ) (hf : ∀ k l, Integrable (fun e => f k e * f l e) μ) (w : Fin J → ℝ)
    (u : Lp ℝ 2 μ) (hu : u =ᵐ[μ] fun e => ∑ k, w k * f k e) :
    ‖u‖ ^ 2 = ∑ k, ∑ l, w k * w l * ∫ e, f k e * f l e ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h : ∀ᵐ e ∂μ, inner ℝ (u e) (u e) = ∑ k, ∑ l, w k * w l * (f k e * f l e) := by
    filter_upwards [hu] with e he
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, he, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [integral_congr_ae h,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hf k l).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hf k l).const_mul _]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

variable {Λ η : ℝ}

/-- The Gram matrix of the features `q₀, …, q₃` in `L²(ν)` is `Λ I`. -/
theorem markGram_univ_eq_smul_one (hΛ : 0 ≤ Λ) :
    markGram (nuInf Λ) Set.univ 4 = Λ • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext k l
  simp only [markGram, Matrix.of_apply, Measure.restrict_univ, integral_weightedFeature_mul hΛ,
    Fin.val_inj, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The energy in `L²(ν)` of the mark shape `∑ₖ wₖ qₖ` is `Λ |w|²`. -/
theorem norm_sq_shape_nuInf (hΛ : 0 ≤ Λ) (w : Fin 4 → ℝ) (v : Lp ℝ 2 (nuInf Λ))
    (hv : v =ᵐ[nuInf Λ] fun e => ∑ k, w k * weightedFeature k e) :
    ‖v‖ ^ 2 = Λ * (w ⬝ᵥ w) := by
  rw [norm_sq_eq_sum_of_ae_eq (fun k : Fin 4 => weightedFeature k)
    (fun k l => integrable_weightedFeature_mul Λ k l) w v hv]
  simp only [integral_weightedFeature_mul hΛ, Fin.val_inj, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The energy in `L²(ν|_{(η,∞)})` of the mark shape `∑ₖ wₖ qₖ` is `wᵀ (ΛI − Σ(η)) w`. -/
theorem norm_sq_shape_nuInf_restrict (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (w : Fin 4 → ℝ)
    (v : Lp ℝ 2 ((nuInf Λ).restrict (Set.Ioi η)))
    (hv : v =ᵐ[(nuInf Λ).restrict (Set.Ioi η)] fun e => ∑ k, w k * weightedFeature k e) :
    ‖v‖ ^ 2 = w ⬝ᵥ ((Λ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - markGram (nuInf Λ) (Set.Ioc 0 η) 4)
      *ᵥ w) := by
  rw [norm_sq_eq_sum_of_ae_eq (fun k : Fin 4 => weightedFeature k)
    (fun k l => (integrable_weightedFeature_mul Λ k l).restrict) w v hv]
  have hG : Λ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - markGram (nuInf Λ) (Set.Ioc 0 η) 4
      = markGram (nuInf Λ) (Set.Ioi η) 4 := by
    rw [sub_eq_iff_eq_add', ← markGram_univ_eq_add hη, markGram_univ_eq_smul_one hΛ]
  rw [hG]
  simp only [dotProduct, Matrix.mulVec, markGram, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end Energy

end Dissertation.Aposteriori

namespace Dissertation.CoupledFBSDEJ

open Dissertation.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {N : ℕ}
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- Grid drivers with the integrands restricted along a linear isometry `e : H' →ₗᵢ[ℝ] H`: the
same nodes and step, the increment of `U` being that of `e ∘ U`. -/
noncomputable def HGridDrivers.restrictIntegrand (D : HGridDrivers μ N H) (e : H' →ₗᵢ[ℝ] H) :
    HGridDrivers μ N H' where
  ℱ := D.ℱ
  le_ambient := D.le_ambient
  mono := D.mono
  τ := D.τ
  τ_pos := D.τ_pos
  step i := (D.step i).restrict e

@[simp]
theorem HGridDrivers.restrictIntegrand_τ (D : HGridDrivers μ N H) (e : H' →ₗᵢ[ℝ] H) :
    (D.restrictIntegrand e).τ = D.τ := rfl

@[simp]
theorem HGridDrivers.restrictIntegrand_ℱ (D : HGridDrivers μ N H) (e : H' →ₗᵢ[ℝ] H) :
    (D.restrictIntegrand e).ℱ = D.ℱ := rfl

/-- The restricted drivers have the node σ-algebras of the drivers. -/
theorem HGridDrivers.LeFiltration.restrictIntegrand {D : HGridDrivers μ N H}
    {ℱ : MeasureTheory.Filtration ℝ mΩ} {T : ℝ} (h : D.LeFiltration ℱ T) (e : H' →ₗᵢ[ℝ] H) :
    (D.restrictIntegrand e).LeFiltration ℱ T :=
  h

/-- The integrand energy of a candidate whose jump integrands are those of a second one shifted by
`aᵢ v`: `∑ᵢ τ ∑_c E‖Zᵢ − Z'ᵢ‖² = ‖v‖² ∑ᵢ τ E aᵢ²`. -/
theorem sum_integral_norm_sq_of_shift {HB HJ : Type*} [NormedAddCommGroup HB]
    [InnerProductSpace ℝ HB] [NormedAddCommGroup HJ] [InnerProductSpace ℝ HJ] (τ : ℝ)
    (Z Z' : Fin 1 → Fin N → Ω → WithLp 2 (HB × HJ)) (a : Fin N → Ω → ℝ) (v : HJ)
    (hZ : ∀ c i ω, Z c i ω = Z' c i ω + WithLp.toLp 2 (0, a i ω • v)) :
    ∑ i, τ * ∑ c, ∫ ω, ‖Z c i ω - Z' c i ω‖ ^ 2 ∂μ = ‖v‖ ^ 2 * ∑ i, τ * ∫ ω, a i ω ^ 2 ∂μ := by
  have h : ∀ c i ω, ‖Z c i ω - Z' c i ω‖ ^ 2 = a i ω ^ 2 * ‖v‖ ^ 2 := fun c i ω => by
    rw [hZ, add_sub_cancel_left, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  simp only [h, integral_mul_const, Fin.sum_univ_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Dissertation.CoupledFBSDEJ
