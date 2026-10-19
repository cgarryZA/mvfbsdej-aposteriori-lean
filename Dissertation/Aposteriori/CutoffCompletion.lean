/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.BenchmarkInfActivity
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Covariance

/-!
# The Gaussian completion of the small jumps

For the infinite-activity Lévy measure `ν_∞(de) = Λ e⁻² de` on `(0, 1]` of §8.1.5 of the
a-posteriori paper, take the orthonormal cosine basis `φ₀ = 1`, `φⱼ(e) = √2 cos(jπe)` of
`L²([0, 1], de)` and the weighted features `qⱼ(e) = e φⱼ(e)`. On a mark set `s` the features have
the Gram matrix `(∫_s qⱼ qₖ dν)_{j,k<J}`; the small-jump channel `(0, η]` has the Gram `Σ(η)`, the
large jumps `(η, 1]` the Gram `Γ(η)`, and `Σ(η) + Γ(η)` is the Gram of the full measure.

A cell of length `τ` is completed by adding to the compensated large-jump feature increments `L`
an independent centred Gaussian vector `G` of covariance `C`. If `L` has the conditional moments
of the exact large-jump increments given the node σ-algebra `m`, `E[L | m] = 0` and
`E[Lⱼ Lₖ | m] = τ Γ(η)ⱼₖ`, then the completed increments `S = L + G` satisfy

`E[Sⱼ | m] = 0`,   `E[Sⱼ Sₖ | m] = τ Γ(η)ⱼₖ + Cⱼₖ`,

and the conditional orthogonality to a Brownian increment `W` with `E[W Lⱼ | m] = 0` persists.
With `C = τ Σ(η)` the second moment is the full-measure `τ (Σ(η) + Γ(η))`; with `C = Σ(η)` it is
not, unless `τ = 1` or `Σ(η) = 0`.

## Main definitions

* `cosBasis` — the cosine basis `φⱼ`.
* `weightedFeature` — the weighted features `qⱼ(e) = e φⱼ(e)`.
* `markGram` — the Gram matrix `(∫_s qⱼ qₖ dν)_{j,k<J}` of the first `J` features on a mark set.

## Main statements

* `posSemidef_markGram` — the Gram matrices are positive semidefinite.
* `markGram_univ_eq_add` — `Gram(ν) = Σ(η) + Γ(η)`.
* `markGram_zero_zero_Ioc`, `markGram_zero_zero_Ioi`, `markGram_zero_zero_univ` — the `(0, 0)`
  entries `Λ η`, `Λ (1 − η)` and `Λ`.
* `condExp_mul_of_indep` — `E[X Y | m] = E[Y] E[X | m]` for `Y` independent of a σ-algebra
  containing `m` with respect to which `X` is measurable.
* `completion_condExp` — the conditional moments of the completed increments.
* `completion_condExp_sum` — the same for random node-measurable bounded coefficient vectors.
* `memLp_mul_of_condExp_mul_self` — a square-integrable node-measurable multiple of an increment
  with constant conditional second moment is square integrable.
* `completion_condExp_sum_of_memLp` — the conditional moments for square-integrable
  node-measurable coefficient vectors.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

/-! ### The cosine basis and the weighted features -/

/-- The orthonormal cosine basis of `L²([0, 1], de)`: `φ₀ = 1` and `φⱼ(e) = √2 cos(jπe)`. -/
noncomputable def cosBasis (j : ℕ) (e : ℝ) : ℝ :=
  if j = 0 then 1 else Real.sqrt 2 * Real.cos (j * Real.pi * e)

/-- The weighted feature `qⱼ(e) = e φⱼ(e)`. -/
noncomputable def weightedFeature (j : ℕ) (e : ℝ) : ℝ :=
  e * cosBasis j e

/-- The Gram matrix `(∫_s qⱼ qₖ dν)_{j,k<J}` of the first `J` weighted features on a mark set
`s`. -/
noncomputable def markGram (ν : Measure ℝ) (s : Set ℝ) (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j k => ∫ e in s, weightedFeature j e * weightedFeature k e ∂ν

theorem continuous_cosBasis (j : ℕ) : Continuous (cosBasis j) := by
  unfold cosBasis
  split_ifs <;> fun_prop

theorem continuous_weightedFeature (j : ℕ) : Continuous (weightedFeature j) :=
  continuous_id.mul (continuous_cosBasis j)

theorem abs_cosBasis_le (j : ℕ) (e : ℝ) : |cosBasis j e| ≤ 2 := by
  unfold cosBasis
  split_ifs
  · norm_num
  · have hs : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    nlinarith [Real.abs_cos_le_one (j * Real.pi * e), abs_nonneg (Real.cos (j * Real.pi * e)),
      Real.sqrt_nonneg 2]

theorem abs_weightedFeature_le (j : ℕ) {e : ℝ} (he : 0 ≤ e) :
    |weightedFeature j e| ≤ 2 * e := by
  rw [weightedFeature, abs_mul, abs_of_nonneg he, mul_comm 2 e]
  exact mul_le_mul_of_nonneg_left (abs_cosBasis_le j e) he

/-- A continuous function with `|f(e)| ≤ 2 e` for `e ≥ 0` is square integrable for `ν_∞`. -/
theorem memLp_nuInf_of_abs_le {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ e, 0 ≤ e → |f e| ≤ 2 * e) (Λ : ℝ) : MemLp f 2 (nuInf Λ) := by
  refine memLp_two_of_lintegral_enorm_sq_lt_top hf.aestronglyMeasurable
    (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 4 * |Λ|)))
  rw [nuInf, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (hf.measurable.enorm.pow_const 2).aemeasurable]
  calc ∫⁻ e in Set.Ioc 0 1, ((fun e => ENNReal.ofReal (Λ / e ^ 2)) * fun e => ‖f e‖ₑ ^ 2) e
      ≤ ∫⁻ _e in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (4 * |Λ|) := by
        refine setLIntegral_mono' measurableSet_Ioc fun e he => ?_
        have he0 : e ≠ 0 := he.1.ne'
        have he2 : 0 < e ^ 2 := pow_pos he.1 2
        have hχ : |f e| ^ 2 ≤ (2 * e) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb e he.1.le) 2
        simp only [Pi.mul_apply]
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (le_abs_self Λ) he2.le)) le_rfl).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (abs_nonneg Λ) he2.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |Λ| / e ^ 2 * |f e| ^ 2 ≤ |Λ| / e ^ 2 * (2 * e) ^ 2 :=
              mul_le_mul_of_nonneg_left hχ (div_nonneg (abs_nonneg Λ) he2.le)
          _ = 4 * |Λ| := by field_simp; ring
    _ = ENNReal.ofReal (4 * |Λ|) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- `qⱼ ∈ L²(ν_∞)`. -/
theorem memLp_weightedFeature (Λ : ℝ) (j : ℕ) : MemLp (weightedFeature j) 2 (nuInf Λ) :=
  memLp_nuInf_of_abs_le (continuous_weightedFeature j)
    (fun _ he => abs_weightedFeature_le j he) Λ

theorem integrable_weightedFeature_mul (Λ : ℝ) (j k : ℕ) :
    Integrable (fun e => weightedFeature j e * weightedFeature k e) (nuInf Λ) :=
  (memLp_weightedFeature Λ j).integrable_mul (memLp_weightedFeature Λ k)

/-! ### The Gram matrices -/

/-- The Gram matrix on `s` is the Gram matrix of the features in `L²(ν|_s)`. -/
theorem markGram_eq_gram (Λ : ℝ) (s : Set ℝ) (J : ℕ) :
    markGram (nuInf Λ) s J = Matrix.gram ℝ (fun j : Fin J =>
      ((memLp_weightedFeature Λ j).restrict s).toLp (weightedFeature j)) := by
  ext j k
  rw [markGram, Matrix.of_apply, Matrix.gram, Matrix.of_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [((memLp_weightedFeature Λ j).restrict s).coeFn_toLp,
    ((memLp_weightedFeature Λ k).restrict s).coeFn_toLp] with e h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **The Gram matrices are positive semidefinite.** -/
theorem posSemidef_markGram (Λ : ℝ) (s : Set ℝ) (J : ℕ) :
    (markGram (nuInf Λ) s J).PosSemidef := by
  rw [markGram_eq_gram]
  exact Matrix.posSemidef_gram ℝ _

/-- `ν_∞` does not charge `(−∞, 0]`. -/
theorem nuInf_Iic_zero (Λ : ℝ) : nuInf Λ (Set.Iic 0) = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  have h : Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he => absurd he.2.1 (not_lt.2 he.1)
  rw [Measure.restrict_apply measurableSet_Iic, h, measure_empty]

/-- **`Gram(ν_∞) = Σ(η) + Γ(η)`**: the Gram matrix of the full measure is the sum of those of the
small marks `(0, η]` and the large marks `(η, ∞)`, for `η ≥ 0`. -/
theorem markGram_univ_eq_add {η : ℝ} (hη : 0 ≤ η) (Λ : ℝ) (J : ℕ) :
    markGram (nuInf Λ) Set.univ J
      = markGram (nuInf Λ) (Set.Ioc 0 η) J + markGram (nuInf Λ) (Set.Ioi η) J := by
  ext j k
  simp only [markGram, Matrix.add_apply, Matrix.of_apply, Measure.restrict_univ]
  have hint := integrable_weightedFeature_mul Λ j k
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint, Set.compl_Ioi,
    setIntegral_measure_zero _ (nuInf_Iic_zero Λ), add_zero, ← Set.Ioc_union_Ioi_eq_Ioi hη,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn]

/-- `∫_s q₀² dν_∞ = Λ |s ∩ (0, 1]|` for `Λ ≥ 0`. -/
theorem setIntegral_weightedFeature_zero_sq {Λ : ℝ} (hΛ : 0 ≤ Λ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫ e in s, weightedFeature 0 e * weightedFeature 0 e ∂nuInf Λ
      = Λ * volume.real (s ∩ Set.Ioc 0 1) := by
  have hd : (fun e : ℝ => ENNReal.ofReal (Λ / e ^ 2))
      = fun e => ((Real.toNNReal (Λ / e ^ 2) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [nuInf, hd, setIntegral_withDensity_eq_setIntegral_smul₀ (by fun_prop) _ hs,
    Measure.restrict_restrict hs]
  rw [setIntegral_congr_fun (hs.inter measurableSet_Ioc) (g := fun _ => Λ) fun e he => ?_]
  · rw [setIntegral_const, smul_eq_mul, mul_comm]
  · have he0 : 0 < e := he.2.1
    simp only [weightedFeature, cosBasis, if_true, mul_one, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (div_nonneg hΛ (sq_nonneg e))]
    field_simp

/-- `Σ(η)₀₀ = Λ η` for `0 ≤ η ≤ 1`. -/
theorem markGram_zero_zero_Ioc {Λ η : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (J : ℕ) :
    markGram (nuInf Λ) (Set.Ioc 0 η) (J + 1) 0 0 = Λ * η := by
  rw [markGram, Matrix.of_apply, Fin.val_zero,
    setIntegral_weightedFeature_zero_sq hΛ measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
    min_eq_left hη1, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hη]

/-- `Γ(η)₀₀ = Λ (1 − η)` for `0 ≤ η ≤ 1`. -/
theorem markGram_zero_zero_Ioi {Λ η : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (J : ℕ) :
    markGram (nuInf Λ) (Set.Ioi η) (J + 1) 0 0 = Λ * (1 - η) := by
  have hset : Set.Ioi η ∩ Set.Ioc 0 1 = Set.Ioc η 1 := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, lt_of_le_of_lt hη h1, h3⟩
  rw [markGram, Matrix.of_apply, Fin.val_zero,
    setIntegral_weightedFeature_zero_sq hΛ measurableSet_Ioi, hset, Measure.real_def,
    Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

/-- `Gram(ν_∞)₀₀ = Λ`. -/
theorem markGram_zero_zero_univ {Λ : ℝ} (hΛ : 0 ≤ Λ) (J : ℕ) :
    markGram (nuInf Λ) Set.univ (J + 1) 0 0 = Λ := by
  rw [markGram_univ_eq_add zero_le_one, Matrix.add_apply,
    markGram_zero_zero_Ioc hΛ zero_le_one le_rfl J,
    markGram_zero_zero_Ioi hΛ zero_le_one le_rfl J]
  ring

/-- The pairing of two elements `∑ⱼ aⱼ qⱼ`, `∑ₖ bₖ qₖ` of the feature span in `L²(ν_∞)` is
`∑ⱼₖ aⱼ bₖ Gram(ν_∞)ⱼₖ`. -/
theorem integral_sum_mul_sum (Λ : ℝ) {J : ℕ} (a b : Fin J → ℝ) :
    ∫ e, (∑ j, a j * weightedFeature j e) * (∑ k, b k * weightedFeature k e) ∂nuInf Λ
      = ∑ j, ∑ k, a j * b k * markGram (nuInf Λ) Set.univ J j k := by
  have e1 : (fun e => (∑ j, a j * weightedFeature j e) * (∑ k, b k * weightedFeature k e))
      = fun e => ∑ j, ∑ k, a j * b k * (weightedFeature j e * weightedFeature k e) := by
    funext e
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hi : ∀ j k : Fin J, Integrable
      (fun e => a j * b k * (weightedFeature j e * weightedFeature k e)) (nuInf Λ) :=
    fun j k => (integrable_weightedFeature_mul Λ j k).const_mul _
  rw [e1, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  simp only [markGram, Matrix.of_apply, Measure.restrict_univ]

/-! ### Conditional moments under independence -/

section Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **`E[X Y | m] = E[Y] E[X | m]`** for square-integrable `X`, `Y`, with `X` measurable for a
σ-algebra `𝒜 ⊇ m` of which `Y` is independent. -/
theorem condExp_mul_of_indep {m 𝒜 : MeasurableSpace Ω} (hm : m ≤ 𝒜) (h𝒜 : 𝒜 ≤ mΩ)
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hXm : StronglyMeasurable[𝒜] X) (hY : MemLp Y 2 P)
    (hYm : Measurable[mΩ] Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) 𝒜 P) :
    P[fun ω => X ω * Y ω | m] =ᵐ[P] fun ω => (∫ ω, Y ω ∂P) * P[X | m] ω := by
  have hY' : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] Y :=
    (measurable_iff_comap_le.2 le_rfl).stronglyMeasurable
  have h1 : P[fun ω => X ω * Y ω | 𝒜] =ᵐ[P] fun ω => (∫ ω, Y ω ∂P) • X ω := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hXm (hX.integrable_mul hY)
      (hY.integrable one_le_two), condExp_indep_eq hYm.comap_le h𝒜 hY' hind] with ω h h'
    change P[X * Y | 𝒜] ω = _
    rw [h, Pi.mul_apply, h', smul_eq_mul, mul_comm]
  have h2 := condExp_condExp_of_le (μ := P) (f := fun ω => X ω * Y ω) hm h𝒜
  have h3 := condExp_smul (μ := P) (∫ ω, Y ω ∂P) X m
  filter_upwards [h2, condExp_congr_ae (m := m) h1, h3] with ω e2 e1 e3
  rw [← e2, e1]
  exact e3

/-- A coordinate of a multivariate Gaussian vector is square integrable, centred, and the
coordinates have the covariance matrix as their mixed moments. -/
theorem multivariateGaussian_moments {J : ℕ} {C : Matrix (Fin J) (Fin J) ℝ} (hC : C.PosSemidef)
    (j k : Fin J) :
    MemLp (fun x : EuclideanSpace ℝ (Fin J) => x j) 2 (multivariateGaussian 0 C)
      ∧ ∫ x, x j ∂multivariateGaussian 0 C = 0
      ∧ ∫ x, x j * x k ∂multivariateGaussian 0 C = C j k := by
  have hmp : ∀ i : Fin J, MeasurePreserving (fun x : EuclideanSpace ℝ (Fin J) => x i)
      (multivariateGaussian 0 C) (gaussianReal 0 (C i i).toNNReal) := fun i => by
    simpa using measurePreserving_eval_multivariateGaussian (μ := 0) hC (i := i)
  have hL : ∀ i : Fin J, MemLp (fun x : EuclideanSpace ℝ (Fin J) => x i) 2
      (multivariateGaussian 0 C) := fun i =>
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (hmp i)
  have hE : ∀ i : Fin J, ∫ x, x i ∂multivariateGaussian 0 C = 0 := fun i => by
    have h := integral_map (μ := multivariateGaussian 0 C) (hmp i).measurable.aemeasurable
      (f := fun y : ℝ => y) aestronglyMeasurable_id
    rw [(hmp i).map_eq, integral_id_gaussianReal] at h
    exact h.symm
  refine ⟨hL j, hE j, ?_⟩
  have hc := covariance_eval_multivariateGaussian (μ := 0) hC j k
  rw [covariance_eq_sub (hL j) (hL k), hE j, hE k, mul_zero, sub_zero] at hc
  exact hc

omit [IsProbabilityMeasure P] in
/-- A coordinate of a random vector with a multivariate Gaussian law is square integrable, centred,
and the coordinates have the covariance matrix as their mixed moments. -/
theorem moments_of_map_eq_multivariateGaussian {J : ℕ} {G : Ω → EuclideanSpace ℝ (Fin J)}
    {C : Matrix (Fin J) (Fin J) ℝ} (hGm : Measurable[mΩ] G)
    (hlaw : P.map G = multivariateGaussian 0 C) (hC : C.PosSemidef) (j k : Fin J) :
    MemLp (fun ω => G ω j) 2 P ∧ ∫ ω, G ω j ∂P = 0 ∧ ∫ ω, G ω j * G ω k ∂P = C j k := by
  have hmp : MeasurePreserving G P (multivariateGaussian 0 C) := ⟨hGm, hlaw⟩
  obtain ⟨hL, hE, hEE⟩ := multivariateGaussian_moments hC j k
  refine ⟨hL.comp_measurePreserving hmp, ?_, ?_⟩
  · rw [← hE, ← hlaw, integral_map hGm.aemeasurable (by fun_prop)]
  · rw [← hEE, ← hlaw, integral_map hGm.aemeasurable (by fun_prop)]

/-- **The conditional moments of the completed increments.** Let `m ≤ mΩ` be the node
σ-algebra, `L` the large-jump feature increments, with `E[L | m] = 0` and conditional second
moments `A`, and `W` a square-integrable increment with `E[W Lⱼ | m] = 0`. Let `G` be a random
vector with law `N(0, C)`, independent of `m ∨ σ(L) ∨ σ(W)`. Then the completed increments
`Sⱼ = Lⱼ + Gⱼ` satisfy `E[Sⱼ | m] = 0`, `E[W Sⱼ | m] = 0` and `E[Sⱼ Sₖ | m] = Aⱼₖ + Cⱼₖ`. -/
theorem completion_condExp {J : ℕ} {L : Fin J → Ω → ℝ} {W : Ω → ℝ}
    {G : Ω → EuclideanSpace ℝ (Fin J)} {A C : Matrix (Fin J) (Fin J) ℝ}
    (hL : ∀ j, MemLp (L j) 2 P) (hLm : ∀ j, Measurable (L j)) (hW : MemLp W 2 P)
    (hWm : Measurable W) (hGm : Measurable G) (hlaw : P.map G = multivariateGaussian 0 C)
    (hC : C.PosSemidef) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hL0 : ∀ j, P[L j | m] =ᵐ[P] 0)
    (hLL : ∀ j k, P[fun ω => L j ω * L k ω | m] =ᵐ[P] fun _ => A j k)
    (hWL : ∀ j, P[fun ω => W ω * L j ω | m] =ᵐ[P] 0)
    (hind : Indep (MeasurableSpace.comap G inferInstance)
      (m ⊔ (⨆ j, MeasurableSpace.comap (L j) inferInstance)
        ⊔ MeasurableSpace.comap W inferInstance) P) (j k : Fin J) :
    P[fun ω => L j ω + G ω j | m] =ᵐ[P] 0
      ∧ P[fun ω => W ω * (L j ω + G ω j) | m] =ᵐ[P] 0
      ∧ P[fun ω => (L j ω + G ω j) * (L k ω + G ω k) | m] =ᵐ[P] fun _ => A j k + C j k := by
  set 𝒜 := m ⊔ (⨆ j, MeasurableSpace.comap (L j) inferInstance)
    ⊔ MeasurableSpace.comap W inferInstance with h𝒜def
  have h𝒜 : 𝒜 ≤ mΩ := by
    rw [h𝒜def]
    exact sup_le (sup_le hm (iSup_le fun j => (hLm j).comap_le)) hWm.comap_le
  have hm𝒜 : m ≤ 𝒜 := by
    rw [h𝒜def]
    exact le_sup_left.trans le_sup_left
  have hL𝒜 : ∀ j, StronglyMeasurable[𝒜] (L j) := fun j => by
    refine (measurable_iff_comap_le.2 ?_).stronglyMeasurable
    rw [h𝒜def]
    exact (le_iSup (fun j => MeasurableSpace.comap (L j) inferInstance) j).trans
      (le_sup_right.trans le_sup_left)
  have hW𝒜 : StronglyMeasurable[𝒜] W := by
    refine (measurable_iff_comap_le.2 ?_).stronglyMeasurable
    rw [h𝒜def]
    exact le_sup_right
  have hGc : ∀ i : Fin J, Measurable[MeasurableSpace.comap G inferInstance] fun ω => G ω i :=
    fun i => (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin J) => x i).comp
      (measurable_iff_comap_le.2 le_rfl)
  have hGi : ∀ i : Fin J, Indep (MeasurableSpace.comap (fun ω => G ω i) inferInstance) 𝒜 P :=
    fun i => indep_of_indep_of_le_left hind (measurable_iff_comap_le.1 (hGc i))
  have hGim : ∀ i : Fin J, Measurable[mΩ] fun ω => G ω i := fun i =>
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin J) => x i).comp hGm
  have hmo := fun i i' => moments_of_map_eq_multivariateGaussian hGm hlaw hC i i'
  have hG2 : ∀ i : Fin J, MemLp (fun ω => G ω i) 2 P := fun i => (hmo i i).1
  have hG0 : ∀ i : Fin J, ∫ ω, G ω i ∂P = 0 := fun i => (hmo i i).2.1
  -- `E[Lⱼ Gₖ | m] = 0` and `E[W Gⱼ | m] = 0`
  have hXG : ∀ {X : Ω → ℝ} (i : Fin J), MemLp X 2 P → StronglyMeasurable[𝒜] X →
      P[fun ω => X ω * G ω i | m] =ᵐ[P] 0 := fun i hX hXm => by
    filter_upwards [condExp_mul_of_indep hm𝒜 h𝒜 hX hXm (hG2 i) (hGim i) (hGi i)] with ω h
    rw [h, hG0, zero_mul, Pi.zero_apply]
  -- `E[Gⱼ | m] = 0` and `E[Gⱼ Gₖ | m] = Cⱼₖ`
  have hGm' : Indep (MeasurableSpace.comap G inferInstance) m P :=
    indep_of_indep_of_le_right hind hm𝒜
  have hEG : ∀ i : Fin J, P[fun ω => G ω i | m] =ᵐ[P] 0 := fun i => by
    filter_upwards [condExp_indep_eq (measurable_iff_comap_le.1 hGm) hm (hGc i).stronglyMeasurable
      hGm'] with ω h
    rw [h, hG0, Pi.zero_apply]
  have hEGG : P[fun ω => G ω j * G ω k | m] =ᵐ[P] fun _ => C j k := by
    filter_upwards [condExp_indep_eq (measurable_iff_comap_le.1 hGm) hm
      ((hGc j).mul (hGc k)).stronglyMeasurable hGm'] with ω h
    change P[(fun ω => G ω j) * (fun ω => G ω k) | m] ω = _
    rw [h]
    exact (hmo j k).2.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [condExp_add (m := m) ((hL j).integrable one_le_two)
      ((hG2 j).integrable one_le_two), hL0 j, hEG j] with ω h1 h2 h3
    change P[L j + fun ω => G ω j | m] ω = _
    rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]
  · have e : (fun ω => W ω * (L j ω + G ω j))
        = (fun ω => W ω * L j ω) + fun ω => W ω * G ω j := by
      funext ω
      rw [Pi.add_apply, mul_add]
    rw [e]
    filter_upwards [condExp_add (m := m) (f := fun ω => W ω * L j ω)
      (g := fun ω => W ω * G ω j) (hW.integrable_mul (hL j)) (hW.integrable_mul (hG2 j)),
      hWL j, hXG j hW hW𝒜] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]
  · have e : (fun ω => (L j ω + G ω j) * (L k ω + G ω k))
        = (fun ω => L j ω * L k ω) + (fun ω => L j ω * G ω k)
          + (fun ω => L k ω * G ω j) + fun ω => G ω j * G ω k := by
      funext ω
      simp only [Pi.add_apply]
      ring
    rw [e]
    have i1 : Integrable (fun ω => L j ω * L k ω) P := (hL j).integrable_mul (hL k)
    have i2 : Integrable (fun ω => L j ω * G ω k) P := (hL j).integrable_mul (hG2 k)
    have i3 : Integrable (fun ω => L k ω * G ω j) P := (hL k).integrable_mul (hG2 j)
    have i4 : Integrable (fun ω => G ω j * G ω k) P := (hG2 j).integrable_mul (hG2 k)
    filter_upwards [condExp_add (m := m) ((i1.add i2).add i3) i4,
      condExp_add (m := m) (i1.add i2) i3, condExp_add (m := m) i1 i2, hLL j k,
      hXG k (hL j) (hL𝒜 j), hXG j (hL k) (hL𝒜 k), hEGG] with ω h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, h6, h7]
    simp

/-- **The conditional moments for random coefficients.** Under the hypotheses of
`completion_condExp`, for bounded `m`-measurable coefficient vectors `a`, `b`:
`E[∑ⱼ aⱼ Sⱼ | m] = 0`, `E[W ∑ⱼ aⱼ Sⱼ | m] = 0` and
`E[(∑ⱼ aⱼ Sⱼ)(∑ₖ bₖ Sₖ) | m] = ∑ⱼₖ aⱼ bₖ (Aⱼₖ + Cⱼₖ)`. -/
theorem completion_condExp_sum {J : ℕ} {L : Fin J → Ω → ℝ} {W : Ω → ℝ}
    {G : Ω → EuclideanSpace ℝ (Fin J)} {A C : Matrix (Fin J) (Fin J) ℝ}
    (hL : ∀ j, MemLp (L j) 2 P) (hLm : ∀ j, Measurable (L j)) (hW : MemLp W 2 P)
    (hWm : Measurable W) (hGm : Measurable G) (hlaw : P.map G = multivariateGaussian 0 C)
    (hC : C.PosSemidef) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hL0 : ∀ j, P[L j | m] =ᵐ[P] 0)
    (hLL : ∀ j k, P[fun ω => L j ω * L k ω | m] =ᵐ[P] fun _ => A j k)
    (hWL : ∀ j, P[fun ω => W ω * L j ω | m] =ᵐ[P] 0)
    (hind : Indep (MeasurableSpace.comap G inferInstance)
      (m ⊔ (⨆ j, MeasurableSpace.comap (L j) inferInstance)
        ⊔ MeasurableSpace.comap W inferInstance) P)
    {a b : Fin J → Ω → ℝ} (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hb : ∀ k, StronglyMeasurable[m] (b k)) {K : ℝ} (haK : ∀ j ω, |a j ω| ≤ K)
    (hbK : ∀ k ω, |b k ω| ≤ K) :
    P[fun ω => ∑ j, a j ω * (L j ω + G ω j) | m] =ᵐ[P] 0
      ∧ P[fun ω => W ω * ∑ j, a j ω * (L j ω + G ω j) | m] =ᵐ[P] 0
      ∧ P[fun ω => (∑ j, a j ω * (L j ω + G ω j)) * (∑ k, b k ω * (L k ω + G ω k)) | m]
        =ᵐ[P] fun ω => ∑ j, ∑ k, a j ω * b k ω * (A j k + C j k) := by
  have hmom := fun j k => completion_condExp hL hLm hW hWm hGm hlaw hC hm hL0 hLL hWL hind j k
  have hG2 : ∀ i : Fin J, MemLp (fun ω => G ω i) 2 P := fun i =>
    (moments_of_map_eq_multivariateGaussian hGm hlaw hC i i).1
  have hS : ∀ j, MemLp (fun ω => L j ω + G ω j) 2 P := fun j => (hL j).add (hG2 j)
  have hbdd : ∀ {c : Ω → ℝ} {K' : ℝ}, StronglyMeasurable[m] c → (∀ ω, |c ω| ≤ K') →
      ∀ {g : Ω → ℝ}, Integrable g P → Integrable (fun ω => c ω * g ω) P :=
    fun {c} {K'} hc hcK {g} hg => hg.bdd_mul (hc.mono hm).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hcK ω)
  have hpull : ∀ {c g : Ω → ℝ} {K' v : ℝ}, StronglyMeasurable[m] c → (∀ ω, |c ω| ≤ K') →
      Integrable g P → P[g | m] =ᵐ[P] (fun _ => v) →
      P[fun ω => c ω * g ω | m] =ᵐ[P] fun ω => c ω * v := fun {c g K' v} hc hcK hg hv => by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hc (hbdd hc hcK hg) hg, hv]
      with ω h h'
    change P[c * g | m] ω = _
    rw [h, Pi.mul_apply, h']
  have hsum : ∀ {f : Fin J → Ω → ℝ}, (∀ j, Integrable (f j) P) →
      P[fun ω => ∑ j, f j ω | m] =ᵐ[P] fun ω => ∑ j, P[f j | m] ω := fun {f} hf => by
    have e : (fun ω => ∑ j, f j ω) = ∑ j, f j := by
      funext ω
      rw [Finset.sum_apply]
    filter_upwards [condExp_finsetSum (fun j _ => hf j) m] with ω h
    rw [e, h, Finset.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsum fun j => hbdd (ha j) (haK j) ((hS j).integrable one_le_two),
      ae_all_iff.2 fun j => hpull (v := 0) (ha j) (haK j) ((hS j).integrable one_le_two)
        (hmom j j).1]
      with ω h h'
    rw [h]
    simp [h']
  · have e : (fun ω => W ω * ∑ j, a j ω * (L j ω + G ω j))
        = fun ω => ∑ j, a j ω * (W ω * (L j ω + G ω j)) := by
      funext ω
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have hWS : ∀ j, Integrable (fun ω => W ω * (L j ω + G ω j)) P := fun j =>
      hW.integrable_mul (hS j)
    filter_upwards [hsum fun j => hbdd (ha j) (haK j) (hWS j),
      ae_all_iff.2 fun j => hpull (v := 0) (ha j) (haK j) (hWS j) (hmom j j).2.1]
      with ω h h'
    rw [h]
    simp [h']
  · have e : (fun ω => (∑ j, a j ω * (L j ω + G ω j)) * (∑ k, b k ω * (L k ω + G ω k)))
        = fun ω => ∑ j, ∑ k, a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k))) := by
      funext ω
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have hi : ∀ j k, Integrable (fun ω => (L j ω + G ω j) * (L k ω + G ω k)) P :=
      fun j k => (hS j).integrable_mul (hS k)
    have hik : ∀ j k, Integrable (fun ω => b k ω * ((L j ω + G ω j) * (L k ω + G ω k))) P :=
      fun j k => hbdd (hb k) (hbK k) (hi j k)
    have hin : ∀ j, Integrable
        (fun ω => ∑ k, a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k)))) P := fun j =>
      integrable_finsetSum _ fun k _ => hbdd (ha j) (haK j) (hik j k)
    have hab : ∀ j k ω, |a j ω * b k ω| ≤ K * K := fun j k ω => by
      rw [abs_mul]
      exact mul_le_mul (haK j ω) (hbK k ω) (abs_nonneg _) ((abs_nonneg _).trans (haK j ω))
    have hjk : ∀ j k, P[fun ω => a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k))) | m]
        =ᵐ[P] fun ω => a j ω * (b k ω * (A j k + C j k)) := fun j k => by
      have h := hpull ((ha j).mul (hb k)) (hab j k) (hi j k) (hmom j k).2.2
      filter_upwards [h] with ω h
      have e : (fun ω => a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k))))
          = fun ω => (a j * b k) ω * ((L j ω + G ω j) * (L k ω + G ω k)) := by
        funext ω
        rw [Pi.mul_apply]
        ring
      rw [e, h, Pi.mul_apply]
      ring
    filter_upwards [hsum hin, ae_all_iff.2 fun j => hsum fun k => hbdd (ha j) (haK j) (hik j k),
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => hjk j k] with ω h h' h''
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h' j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h'' j k]
    ring

/-- **A node-measurable square-integrable multiple of an increment with constant conditional second
moment is square integrable**: if `E[S² | m] = v`, then `c S ∈ L²` for every square-integrable
`m`-measurable `c`. -/
theorem memLp_mul_of_condExp_mul_self {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {c S : Ω → ℝ}
    {v : ℝ} (hc : StronglyMeasurable[m] c) (hc2 : MemLp c 2 P) (hS : MemLp S 2 P)
    (hSS : P[fun ω => S ω * S ω | m] =ᵐ[P] fun _ => v) :
    MemLp (fun ω => c ω * S ω) 2 P := by
  set w : ℕ → Ω → ℝ := fun n ω => min (c ω ^ 2) n with hw
  have hwm : ∀ n, StronglyMeasurable[m] (w n) := fun n =>
    (hc.pow 2).inf stronglyMeasurable_const
  have hw0 : ∀ n ω, 0 ≤ w n ω := fun n ω => le_min (sq_nonneg _) (Nat.cast_nonneg n)
  have hwn : ∀ n ω, ‖w n ω‖ ≤ n := fun n ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 n ω)]
    exact min_le_right _ _
  have hSi : Integrable (fun ω => S ω * S ω) P := hS.integrable_mul hS
  have hint : ∀ n, Integrable (fun ω => w n ω * (S ω * S ω)) P := fun n =>
    hSi.bdd_mul ((hwm n).mono hm).aestronglyMeasurable (Eventually.of_forall (hwn n))
  have hv : v = ∫ ω, S ω * S ω ∂P := by
    have h := integral_condExp hm (μ := P) (f := fun ω => S ω * S ω)
    rw [integral_congr_ae hSS] at h
    simpa using h
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact integral_nonneg fun ω => mul_self_nonneg _
  have heq : ∀ n, ∫ ω, w n ω * (S ω * S ω) ∂P = v * ∫ ω, w n ω ∂P := fun n => by
    rw [← integral_condExp hm]
    have h := condExp_mul_of_stronglyMeasurable_left (μ := P) (hwm n) (hint n) hSi
    have h' : P[fun ω => w n ω * (S ω * S ω) | m] =ᵐ[P] fun ω => v * w n ω := by
      filter_upwards [h, hSS] with ω e1 e2
      change P[w n * fun ω => S ω * S ω | m] ω = _
      rw [e1, Pi.mul_apply, e2, mul_comm]
    rw [integral_congr_ae h', integral_const_mul]
  have hle : ∀ n, ∫ ω, w n ω * (S ω * S ω) ∂P ≤ v * ∫ ω, c ω ^ 2 ∂P := fun n => by
    rw [heq n]
    refine mul_le_mul_of_nonneg_left (integral_mono (Integrable.of_bound
      ((hwm n).mono hm).aestronglyMeasurable n (Eventually.of_forall (hwn n)))
      hc2.integrable_sq fun ω => min_le_left _ _) hv0
  have hcm : StronglyMeasurable[mΩ] c := hc.mono hm
  have hSm : AEStronglyMeasurable[mΩ] S P := hS.aestronglyMeasurable
  have hmeas : ∀ n, AEMeasurable[mΩ] (fun ω => ENNReal.ofReal (w n ω * (S ω * S ω))) P :=
    fun n => (hint n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmono : ∀ ω, Monotone fun n => ENNReal.ofReal (w n ω * (S ω * S ω)) := fun ω i j hij =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.mpr hij)) (mul_self_nonneg _))
  have htend : ∀ ω, Tendsto (fun n => ENNReal.ofReal (w n ω * (S ω * S ω))) atTop
      (nhds (ENNReal.ofReal (c ω ^ 2 * (S ω * S ω)))) := fun ω => by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (c ω ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    change _ = ENNReal.ofReal (min (c ω ^ 2) n * (S ω * S ω))
    rw [min_eq_left (hN.trans (Nat.cast_le.mpr hn))]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hmeas (Eventually.of_forall hmono)
    (Eventually.of_forall htend)
  have hbound : ∫⁻ ω, ENNReal.ofReal (c ω ^ 2 * (S ω * S ω)) ∂P
      ≤ ENNReal.ofReal (v * ∫ ω, c ω ^ 2 ∂P) := by
    refine le_of_tendsto' hlim fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun ω => mul_nonneg (hw0 n ω) (mul_self_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hcS : AEStronglyMeasurable[mΩ] (fun ω => c ω * S ω) P := hcm.aestronglyMeasurable.mul hSm
  rw [memLp_two_iff_integrable_sq hcS]
  refine ⟨hcS.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) (hbound.trans_lt
    ENNReal.ofReal_lt_top)
  congr 1
  ring

/-- **The conditional moments for square-integrable random coefficients.** Under the hypotheses of
`completion_condExp`, for square-integrable `m`-measurable coefficient vectors `a`, `b`:
`E[∑ⱼ aⱼ Sⱼ | m] = 0`, `E[W ∑ⱼ aⱼ Sⱼ | m] = 0` and
`E[(∑ⱼ aⱼ Sⱼ)(∑ₖ bₖ Sₖ) | m] = ∑ⱼₖ aⱼ bₖ (Aⱼₖ + Cⱼₖ)`. -/
theorem completion_condExp_sum_of_memLp {J : ℕ} {L : Fin J → Ω → ℝ} {W : Ω → ℝ}
    {G : Ω → EuclideanSpace ℝ (Fin J)} {A C : Matrix (Fin J) (Fin J) ℝ}
    (hL : ∀ j, MemLp (L j) 2 P) (hLm : ∀ j, Measurable (L j)) (hW : MemLp W 2 P)
    (hWm : Measurable W) (hGm : Measurable G) (hlaw : P.map G = multivariateGaussian 0 C)
    (hC : C.PosSemidef) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hL0 : ∀ j, P[L j | m] =ᵐ[P] 0)
    (hLL : ∀ j k, P[fun ω => L j ω * L k ω | m] =ᵐ[P] fun _ => A j k)
    (hWL : ∀ j, P[fun ω => W ω * L j ω | m] =ᵐ[P] 0)
    (hind : Indep (MeasurableSpace.comap G inferInstance)
      (m ⊔ (⨆ j, MeasurableSpace.comap (L j) inferInstance)
        ⊔ MeasurableSpace.comap W inferInstance) P)
    {a b : Fin J → Ω → ℝ} (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hb : ∀ k, StronglyMeasurable[m] (b k)) (ha2 : ∀ j, MemLp (a j) 2 P)
    (hb2 : ∀ k, MemLp (b k) 2 P) :
    P[fun ω => ∑ j, a j ω * (L j ω + G ω j) | m] =ᵐ[P] 0
      ∧ P[fun ω => W ω * ∑ j, a j ω * (L j ω + G ω j) | m] =ᵐ[P] 0
      ∧ P[fun ω => (∑ j, a j ω * (L j ω + G ω j)) * (∑ k, b k ω * (L k ω + G ω k)) | m]
        =ᵐ[P] fun ω => ∑ j, ∑ k, a j ω * b k ω * (A j k + C j k) := by
  have hmom := fun j k => completion_condExp hL hLm hW hWm hGm hlaw hC hm hL0 hLL hWL hind j k
  have hG2 : ∀ i : Fin J, MemLp (fun ω => G ω i) 2 P := fun i =>
    (moments_of_map_eq_multivariateGaussian hGm hlaw hC i i).1
  have hS : ∀ j, MemLp (fun ω => L j ω + G ω j) 2 P := fun j => (hL j).add (hG2 j)
  have haS : ∀ j, MemLp (fun ω => a j ω * (L j ω + G ω j)) 2 P := fun j =>
    memLp_mul_of_condExp_mul_self hm (ha j) (ha2 j) (hS j) (hmom j j).2.2
  have hbS : ∀ k, MemLp (fun ω => b k ω * (L k ω + G ω k)) 2 P := fun k =>
    memLp_mul_of_condExp_mul_self hm (hb k) (hb2 k) (hS k) (hmom k k).2.2
  have hpull : ∀ {c g : Ω → ℝ} {v : ℝ}, StronglyMeasurable[m] c →
      Integrable (fun ω => c ω * g ω) P → Integrable g P → P[g | m] =ᵐ[P] (fun _ => v) →
      P[fun ω => c ω * g ω | m] =ᵐ[P] fun ω => c ω * v := fun {c g v} hc hcg hg hv => by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hc hcg hg, hv] with ω h h'
    change P[c * g | m] ω = _
    rw [h, Pi.mul_apply, h']
  have hsum : ∀ {f : Fin J → Ω → ℝ}, (∀ j, Integrable (f j) P) →
      P[fun ω => ∑ j, f j ω | m] =ᵐ[P] fun ω => ∑ j, P[f j | m] ω := fun {f} hf => by
    have e : (fun ω => ∑ j, f j ω) = ∑ j, f j := by
      funext ω
      rw [Finset.sum_apply]
    filter_upwards [condExp_finsetSum (fun j _ => hf j) m] with ω h
    rw [e, h, Finset.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsum fun j => (haS j).integrable one_le_two,
      ae_all_iff.2 fun j => hpull (v := 0) (ha j) ((haS j).integrable one_le_two)
        ((hS j).integrable one_le_two) (hmom j j).1]
      with ω h h'
    rw [h]
    simp [h']
  · have e : (fun ω => W ω * ∑ j, a j ω * (L j ω + G ω j))
        = fun ω => ∑ j, a j ω * (W ω * (L j ω + G ω j)) := by
      funext ω
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have hWS : ∀ j, Integrable (fun ω => a j ω * (W ω * (L j ω + G ω j))) P := fun j =>
      (hW.integrable_mul (haS j)).congr (Eventually.of_forall fun ω => by
        simp only [Pi.mul_apply]
        ring)
    filter_upwards [hsum hWS, ae_all_iff.2 fun j => hpull (v := 0) (ha j) (hWS j)
      (hW.integrable_mul (hS j)) (hmom j j).2.1]
      with ω h h'
    rw [h]
    simp [h']
  · have e : (fun ω => (∑ j, a j ω * (L j ω + G ω j)) * (∑ k, b k ω * (L k ω + G ω k)))
        = fun ω => ∑ j, ∑ k, a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k))) := by
      funext ω
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have hi : ∀ j k, Integrable (fun ω => (L j ω + G ω j) * (L k ω + G ω k)) P :=
      fun j k => (hS j).integrable_mul (hS k)
    have hik : ∀ j k, Integrable
        (fun ω => a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k)))) P := fun j k =>
      ((haS j).integrable_mul (hbS k)).congr (Eventually.of_forall fun ω => by
        simp only [Pi.mul_apply]
        ring)
    have hin : ∀ j, Integrable
        (fun ω => ∑ k, a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k)))) P := fun j =>
      integrable_finsetSum _ fun k _ => hik j k
    have hjk : ∀ j k, P[fun ω => a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k))) | m]
        =ᵐ[P] fun ω => a j ω * (b k ω * (A j k + C j k)) := fun j k => by
      have hcg : Integrable (fun ω => (a j * b k) ω * ((L j ω + G ω j) * (L k ω + G ω k))) P :=
        (hik j k).congr (Eventually.of_forall fun ω => by
          simp only [Pi.mul_apply]
          ring)
      have h := hpull ((ha j).mul (hb k)) hcg (hi j k) (hmom j k).2.2
      filter_upwards [h] with ω h
      have e : (fun ω => a j ω * (b k ω * ((L j ω + G ω j) * (L k ω + G ω k))))
          = fun ω => (a j * b k) ω * ((L j ω + G ω j) * (L k ω + G ω k)) := by
        funext ω
        rw [Pi.mul_apply]
        ring
      rw [e, h, Pi.mul_apply]
      ring
    filter_upwards [hsum hin, ae_all_iff.2 fun j => hsum fun k => hik j k,
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => hjk j k] with ω h h' h''
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h' j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h'' j k]
    ring

end Probability

end Dissertation.Aposteriori
