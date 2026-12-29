/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.Law.RadialProfile
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Freezing the law of a map on `F × P₂(F)`

Let `ψ : F × P₂(F) → V` satisfy `‖ψ(θ, μ) − ψ(θ', μ')‖ ≤ L (N(θ − θ') + W(μ, μ'))` for almost every
`(θ, θ')` under every coupling of `μ` and `μ'`. At a fixed law `μ` the value `ψ(θ, μ)` is then
determined only for `μ`-almost every `θ`. The mixtures `μ_k^θ = (1 − 1/(k+1)) μ + δ_θ/(k+1)` charge
the point `θ`, so along them the bound holds at `θ`, and `ψ(θ, μ_k^θ)` converges. The limit
`θ ↦ lim_k ψ(θ, μ_k^θ)` is Lipschitz at every pair of points, equals `ψ(·, μ)` almost everywhere
under `μ`, and satisfies pointwise every inequality that `ψ` satisfies in the mean over couplings
and that is trivial on the diagonal.

## Main definitions

* `dirMix μ θ k` — the mixture `μ_k^θ`.
* `freeze ψ μ` — the limit map.
* `LawDist W` — a distance on `P₂(F)` dominated by `W₂`.
* `CouplingLip` — the Lipschitz bound over couplings.

## Main statements

* `CouplingLip.tendsto_freeze` — the limit exists.
* `CouplingLip.norm_freeze_sub_le` — it is Lipschitz.
* `CouplingLip.ae_freeze_eq` — it equals `ψ(·, μ)` almost everywhere under `μ`.
* `CouplingLip.norm_freeze_sub_dirac_le` — its distance to a value at a Dirac mass.
* `le_of_integral_mix_dirac_le` — an integral inequality against
  `(1 − t) (id, id)_# μ + t δ_{(a, b)}` is the inequality at `(a, b)` for integrands vanishing on
  the diagonal.
-/

open MeasureTheory Filter Topology MVFBSDEJ.Law
open scoped ENNReal

namespace APosteriori.FrozenLaw

variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] {V : Type*} [NormedAddCommGroup V]

/-- The weight `1 / (k + 1)` lies in `[0, 1]`. -/
theorem one_div_mem_Icc (k : ℕ) : 1 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩

/-- The mixture `(1 − 1/(k+1)) μ + δ_θ/(k+1)`. -/
noncomputable def dirMix (μ : P2 F) (θ : F) (k : ℕ) : P2 F :=
  P2.mix (1 / ((k : ℝ) + 1)) (one_div_mem_Icc k) μ (P2.dirac θ)

/-- **The map with the law frozen at `μ`**: `θ ↦ lim_k ψ(θ, (1 − 1/(k+1)) μ + δ_θ/(k+1))`. -/
noncomputable def freeze (ψ : F → P2 F → V) (μ : P2 F) (θ : F) : V :=
  limUnder atTop fun k => ψ θ (dirMix μ θ k)

/-- A real function of two laws which is symmetric, satisfies the triangle inequality and is
dominated by `W₂`. -/
structure LawDist (W : P2 F → P2 F → ℝ) : Prop where
  comm : ∀ μ μ', W μ μ' = W μ' μ
  triangle : ∀ μ μ' μ'', W μ μ'' ≤ W μ μ' + W μ' μ''
  nonneg : ∀ μ μ', 0 ≤ W μ μ'
  le_w2P : ∃ c : ℝ, 0 ≤ c ∧ ∀ μ μ', W μ μ' ≤ c * w2P μ μ'

/-- **The Lipschitz bound over couplings**: for every two laws `μ, μ'` and every coupling `γ` of
them, `‖ψ(θ, μ) − ψ(θ', μ')‖ ≤ L (N(θ − θ') + W(μ, μ'))` for `γ`-almost every `(θ, θ')`. -/
def CouplingLip (ψ : F → P2 F → V) (L : ℝ) (N : F → ℝ) (W : P2 F → P2 F → ℝ) : Prop :=
  ∀ (μ μ' : P2 F) (γ : Measure (F × F)), IsCoupling μ.law μ'.law γ →
    ∀ᵐ p ∂γ, ‖ψ p.1 μ - ψ p.2 μ'‖ ≤ L * (N (p.1 - p.2) + W μ μ')

/-! ### Atoms -/

omit [NormedAddCommGroup F] [BorelSpace F] [SecondCountableTopology F] in
/-- An almost sure property holds at every atom. -/
theorem of_ae_of_measure_singleton_ne_zero {γ : Measure F} {p : F → Prop}
    (h : ∀ᵐ x ∂γ, p x) {x : F} (hx : γ {x} ≠ 0) : p x := by
  by_contra hp
  exact hx (measure_mono_null (Set.singleton_subset_iff.2 hp) (ae_iff.1 h))

theorem dirMix_law_singleton_ne_zero (μ : P2 F) (θ : F) (k : ℕ) :
    (dirMix μ θ k).law {θ} ≠ 0 := by
  rw [dirMix, P2.mix_law, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    show (P2.dirac θ).law = Measure.dirac θ from rfl,
    Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  have : 0 < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := ENNReal.ofReal_pos.2 (by positivity)
  simp only [smul_eq_mul, mul_one]
  exact (this.trans_le le_add_self).ne'

omit [NormedAddCommGroup F] [BorelSpace F] [SecondCountableTopology F] in
/-- The product measure couples its factors. -/
theorem isCoupling_prod (μ μ' : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    IsCoupling μ μ' (μ.prod μ') :=
  ⟨by simp, by simp⟩

omit [BorelSpace F] in
/-- A property holding almost everywhere under every coupling holds at a pair of atoms of the two
laws. -/
theorem of_forall_coupling_of_atoms {μ μ' : P2 F} {p : F × F → Prop}
    (h : ∀ γ : Measure (F × F), IsCoupling μ.law μ'.law γ → ∀ᵐ q ∂γ, p q) {θ θ' : F}
    (hθ : μ.law {θ} ≠ 0) (hθ' : μ'.law {θ'} ≠ 0) : p (θ, θ') := by
  refine of_ae_of_measure_singleton_ne_zero (h _ (isCoupling_prod μ.law μ'.law)) ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  exact mul_ne_zero hθ hθ'

/-! ### The distance of the mixtures -/

theorem tendsto_one_div_sqrt :
    Tendsto (fun k : ℕ => Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [Real.sqrt_zero] at h

variable [CompleteSpace F]

namespace LawDist

variable {W : P2 F → P2 F → ℝ}

/-- `W(μ_k^θ, μ) → 0`. -/
theorem tendsto_dirMix (hW : LawDist W) (μ : P2 F) (θ : F) :
    Tendsto (fun k => W (dirMix μ θ k) μ) atTop (𝓝 0) := by
  obtain ⟨c, hc, hle⟩ := hW.le_w2P
  set M := Real.sqrt (secondMoment μ.law).toReal
  refine squeeze_zero (g := fun k : ℕ => c * (Real.sqrt (1 / ((k : ℝ) + 1)) * (‖θ - 0‖ + M)))
    (fun k => hW.nonneg _ _) (fun k => ?_) ?_
  · refine (hle _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    calc w2P (dirMix μ θ k) μ ≤ w2P (dirMix μ θ k) (dirMix μ 0 k) + w2P (dirMix μ 0 k) μ :=
          w2P_triangle _ _ _
      _ ≤ Real.sqrt (1 / ((k : ℝ) + 1)) * ‖θ - 0‖ + Real.sqrt (1 / ((k : ℝ) + 1)) * M :=
          add_le_add (w2P_mix_dirac_mix_dirac_le _ (one_div_mem_Icc k) μ θ 0)
            (w2P_mix_dirac_self_le _ (one_div_mem_Icc k) μ)
      _ = _ := by ring
  · simpa using (tendsto_one_div_sqrt.mul_const (‖θ - 0‖ + M)).const_mul c

end LawDist

/-! ### The frozen map -/

namespace CouplingLip

variable {ψ : F → P2 F → V} {L : ℝ} {N : F → ℝ} {W : P2 F → P2 F → ℝ}

/-- **The limit defining the frozen map exists.** -/
theorem tendsto_freeze [CompleteSpace V] (h : CouplingLip ψ L N W) (hW : LawDist W) (hL : 0 ≤ L)
    (hN0 : N 0 = 0) (μ : P2 F) (θ : F) :
    Tendsto (fun k => ψ θ (dirMix μ θ k)) atTop (𝓝 (freeze ψ μ θ)) := by
  refine CauchySeq.tendsto_limUnder ?_
  have hb : ∀ j k, ‖ψ θ (dirMix μ θ j) - ψ θ (dirMix μ θ k)‖
      ≤ L * (W (dirMix μ θ j) μ + W (dirMix μ θ k) μ) := fun j k => by
    have h1 := of_forall_coupling_of_atoms (h (dirMix μ θ j) (dirMix μ θ k))
      (dirMix_law_singleton_ne_zero μ θ j) (dirMix_law_singleton_ne_zero μ θ k)
    simp only [sub_self, hN0, zero_add] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL)
    exact (hW.triangle _ μ _).trans_eq (by rw [hW.comm μ])
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h2 : Tendsto (fun k => L * W (dirMix μ θ k) μ) atTop (𝓝 0) := by
    simpa using (hW.tendsto_dirMix μ θ).const_mul L
  obtain ⟨K, hK⟩ := (h2.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨K, fun j hj k hk => ?_⟩
  rw [dist_eq_norm]
  refine (hb j k).trans_lt ?_
  rw [mul_add]
  linarith [hK j hj, hK k hk]

/-- **The frozen map is Lipschitz at every pair of points.** -/
theorem norm_freeze_sub_le [CompleteSpace V] (h : CouplingLip ψ L N W) (hW : LawDist W)
    (hL : 0 ≤ L) (hN0 : N 0 = 0) (μ : P2 F) (θ θ' : F) :
    ‖freeze ψ μ θ - freeze ψ μ θ'‖ ≤ L * N (θ - θ') := by
  have h1 := ((h.tendsto_freeze hW hL hN0 μ θ).sub (h.tendsto_freeze hW hL hN0 μ θ')).norm
  have h2 : Tendsto (fun k => L * (N (θ - θ') + (W (dirMix μ θ k) μ + W (dirMix μ θ' k) μ))) atTop
      (𝓝 (L * (N (θ - θ') + (0 + 0)))) :=
    (((hW.tendsto_dirMix μ θ).add (hW.tendsto_dirMix μ θ')).const_add _).const_mul L
  rw [add_zero, add_zero] at h2
  refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
  refine (of_forall_coupling_of_atoms (h (dirMix μ θ k) (dirMix μ θ' k))
    (dirMix_law_singleton_ne_zero μ θ k) (dirMix_law_singleton_ne_zero μ θ' k)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hL
  exact (hW.triangle _ μ _).trans_eq (by rw [hW.comm μ])

/-- The frozen map is continuous. -/
theorem continuous_freeze [CompleteSpace V] (h : CouplingLip ψ L N W) (hW : LawDist W)
    (hL : 0 ≤ L) (hN0 : N 0 = 0) (hN : Continuous N) (μ : P2 F) : Continuous (freeze ψ μ) := by
  refine continuous_iff_continuousAt.2 fun θ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun θ' => h.norm_freeze_sub_le hW hL hN0 μ θ' θ) ?_
  have : Continuous fun θ' => L * N (θ' - θ) :=
    continuous_const.mul (hN.comp (continuous_id.sub continuous_const))
  simpa [hN0] using this.tendsto θ

/-- **The frozen map is `ψ(·, μ)` almost everywhere under `μ`.** The mixture `μ_k^p` is coupled with
`μ` by `(1 − 1/(k+1)) (id, id)_# μ + (δ_p ⊗ μ)/(k+1)`, which compares `ψ(p, μ_k^p)` with `ψ(θ, μ)`
for `μ`-almost every `θ`; `p` runs through a countable dense set. -/
theorem ae_freeze_eq [CompleteSpace V] (h : CouplingLip ψ L N W) (hW : LawDist W) (hL : 0 ≤ L)
    (hN0 : N 0 = 0) (hN : Continuous N) (μ : P2 F) : ∀ᵐ θ ∂μ.law, freeze ψ μ θ = ψ θ μ := by
  have key : ∀ (p : F) (k : ℕ), ∀ᵐ θ ∂μ.law,
      ‖ψ p (dirMix μ p k) - ψ θ μ‖ ≤ L * (N (p - θ) + W (dirMix μ p k) μ) := by
    intro p k
    have h1 := h (dirMix μ p k) μ _ (isCoupling_mix_dirac_self _ (one_div_mem_Icc k) μ.law p)
    have h2 := (ae_add_measure_iff.1 h1).2
    have hc : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    exact ae_of_ae_map (f := fun θ => (p, θ)) (by fun_prop)
      ((Measure.absolutelyContinuous_smul hc).ae_le h2)
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (key (TopologicalSpace.denseSeq F n))]
    with θ hθ
  have hcl : IsClosed {p : F | ‖freeze ψ μ p - ψ θ μ‖ ≤ L * N (p - θ)} :=
    isClosed_le ((h.continuous_freeze hW hL hN0 hN μ).sub continuous_const).norm
      (continuous_const.mul (hN.comp (continuous_id.sub continuous_const)))
  have hall : ∀ p : F, ‖freeze ψ μ p - ψ θ μ‖ ≤ L * N (p - θ) := by
    intro p
    refine (TopologicalSpace.denseRange_denseSeq F).induction_on
      (p := fun p => ‖freeze ψ μ p - ψ θ μ‖ ≤ L * N (p - θ)) p hcl fun n => ?_
    set q := TopologicalSpace.denseSeq F n
    have h1 := ((h.tendsto_freeze hW hL hN0 μ q).sub_const (ψ θ μ)).norm
    have h2 := ((hW.tendsto_dirMix μ q).const_add (N (q - θ))).const_mul L
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 (hθ n)
  have h0 := hall θ
  rw [sub_self, hN0, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0

/-- **The frozen map against a value at a Dirac mass**:
`‖lim_k ψ(θ, μ_k^θ) − ψ(θ', δ_{θ'})‖ ≤ L (N(θ − θ') + W(μ, δ_{θ'}))`. -/
theorem norm_freeze_sub_dirac_le [CompleteSpace V] (h : CouplingLip ψ L N W) (hW : LawDist W)
    (hL : 0 ≤ L) (hN0 : N 0 = 0) (μ : P2 F) (θ θ' : F) :
    ‖freeze ψ μ θ - ψ θ' (P2.dirac θ')‖ ≤ L * (N (θ - θ') + W μ (P2.dirac θ')) := by
  have h1 := ((h.tendsto_freeze hW hL hN0 μ θ).sub_const (ψ θ' (P2.dirac θ'))).norm
  have h2 : Tendsto (fun k => L * (N (θ - θ') + (W (dirMix μ θ k) μ + W μ (P2.dirac θ')))) atTop
      (𝓝 (L * (N (θ - θ') + (0 + W μ (P2.dirac θ'))))) :=
    (((hW.tendsto_dirMix μ θ).add_const _).const_add _).const_mul L
  rw [zero_add] at h2
  refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
  have hd : (P2.dirac θ').law {θ'} ≠ 0 := by
    rw [show (P2.dirac θ').law = Measure.dirac θ' from rfl,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    exact one_ne_zero
  refine (of_forall_coupling_of_atoms (h (dirMix μ θ k) (P2.dirac θ'))
    (dirMix_law_singleton_ne_zero μ θ k) hd).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hW.triangle _ _ _) _) hL

end CouplingLip

omit [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F] [MeasurableSpace F] in
/-- For a map independent of the law, freezing the law changes nothing. -/
theorem freeze_of_forall_eq [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ψ : F → P2 F → V} {φ : F → V} (h : ∀ θ μ, ψ θ μ = φ θ) (μ : P2 F) : freeze ψ μ = φ := by
  funext θ
  simp only [freeze, h]
  exact tendsto_const_nhds.limUnder_eq

/-! ### Integral inequalities -/

omit [CompleteSpace F] in
/-- **An integral inequality at an atom**: if `f` and `g` vanish on the diagonal and
`∫ f dγ ≤ ∫ g dγ` for `γ = (1 − t) (id, id)_# μ + t δ_{(a, b)}`, `t > 0`, then
`f(a, b) ≤ g(a, b)`. -/
theorem le_of_integral_mix_dirac_le {f g : F × F → ℝ} (hf : ∀ x, f (x, x) = 0)
    (hg : ∀ x, g (x, x) = 0) {t : ℝ} (ht : 0 < t) (μ : Measure F) (a b : F)
    (h : ∫ p, f p ∂(ENNReal.ofReal (1 - t) • μ.map (fun x => (x, x))
        + ENNReal.ofReal t • Measure.dirac (a, b))
      ≤ ∫ p, g p ∂(ENNReal.ofReal (1 - t) • μ.map (fun x => (x, x))
        + ENNReal.ofReal t • Measure.dirac (a, b))) : f (a, b) ≤ g (a, b) := by
  have key : ∀ f : F × F → ℝ, (∀ x, f (x, x) = 0) →
      ∫ p, f p ∂(ENNReal.ofReal (1 - t) • μ.map (fun x => (x, x))
        + ENNReal.ofReal t • Measure.dirac (a, b)) = t * f (a, b) := by
    intro f hf
    have hd : ∀ᵐ p ∂(μ.map fun x : F => (x, x)), p ∈ Set.diagonal F :=
      (ae_map_iff (by fun_prop) measurableSet_diagonal).2 (ae_of_all _ fun x => rfl)
    have h0 : f =ᵐ[ENNReal.ofReal (1 - t) • μ.map fun x : F => (x, x)] 0 := by
      refine (Measure.smul_absolutelyContinuous.ae_le) ?_
      filter_upwards [hd] with p hp
      obtain ⟨x, y⟩ := p
      obtain rfl : x = y := hp
      exact hf x
    rw [integral_add_measure ((integrable_zero _ _ _).congr h0.symm)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_congr_ae h0,
      integral_smul_measure _ (ENNReal.ofReal t), integral_dirac, ENNReal.toReal_ofReal ht.le]
    simp
  rw [key f hf, key g hg] at h
  exact le_of_mul_le_mul_left h ht

end APosteriori.FrozenLaw
