/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.TimeModulusExamples
import MVFBSDEJ.WellPosedness.Examples.MeanField
import MVFBSDEJ.WellPosedness.System.FullRank

/-!
# The linear benchmark of the a-posteriori paper

The linear benchmark of §8.1.1 of the a-posteriori paper is the mean-field system with
coefficients

`b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h(e) = h₀(e) − β₁ Gᵀ U(e)`,
`f = β₂ G X + c̄ G 𝔼X`, `g = G X + Ḡ G 𝔼X`,

for a coupling matrix `G ∈ ℝ^{m×n}`, scalars `ā, c̄, Ḡ, β₁, β₂`, a diffusion floor
`σ₀ ∈ ℝ^{n×d}` and a jump floor `h₀ ∈ L²(ν; ℝⁿ)`. The law enters only through the state mean: in
the interior coefficients `𝔼X` is the `X`-channel `m_X(μ)` of the mean of the law `μ` on the
tuple space, and in the terminal datum it is the barycentre `𝔟(ρ)` of the terminal law `ρ`.
`G⁺G`, with `G⁺` the Moore–Penrose pseudoinverse, is the orthogonal projection of `ℝⁿ` onto
`(ker G)^⊥`, which is how `kerPerpProj` defines it.

The coefficients are time-independent and affine in the tuple and in the mean. Since the
projection and the adjoints have operator norm at most `1` and `‖G‖`, and the mean is
`1`-Lipschitz for the Hilbert-norm `W₂`, Assumption 2.3 holds at every pair of points and laws
with the constant

`L = |β₁| (‖G‖ + ‖G_Z‖ + ‖G_U‖) + |β₂| ‖G‖ + |ā| + |c̄| ‖G‖`,

with `G_Z`, `G_U` the action of `G` on `ℝ^{n×d}` and on `L²(ν; ℝⁿ)`, and its terminal half with
`L_T = ‖G‖ (1 + |Ḡ|)`. The origin values are `0, σ₀, h₀, 0`, which gives Assumption 2.2, and the
coefficients are continuous, which gives the joint Borel measurability of §2.3. Being
time-independent they satisfy Assumption 6.4 with `ω ≡ 0`.

The only property of `G⁺G` the benchmark's monotonicity uses is
`|G⁺G x|² ≤ c_G |G x|²`, `c_G = s_min(G)⁻²`, for `G` of full rank. It holds because `G⁺G x`
lies in `(ker G)^⊥` and `G (G⁺G x) = G x`: for `m ≥ n` the matrix `G` is injective and
Assumption 2.4 applies directly; for `m ≤ n` the space `(ker G)^⊥` is the range of `Gᵀ`, so
`G⁺G x = Gᵀ y` with `|Gᵀ y|² = ⟨y, G Gᵀ y⟩ ≤ |y| |G Gᵀ y|` and `|y|² ≤ c_G |Gᵀ y|²`.

## Main definitions

* `kerPerpProj` — the orthogonal projection `G⁺G` of `ℝⁿ` onto `(ker G)^⊥`.
* `benchCoeffs` — the coefficients of the linear benchmark.
* `benchLip`, `benchLipT` — the interior and terminal Lipschitz constants.

## Main statements

* `GX_kerPerpProj` — `G (G⁺G x) = G x`.
* `norm_kerPerpProj_sq_le` — `|G⁺G x|² ≤ s_min(G)⁻² |G x|²` for `G` of full rank.
* `lipschitzCoefficients_bench`, `diagonalLipschitzH_bench` — Assumption 2.3, interior.
* `lipschitzTerminalP2_bench`, `terminalLipschitz_bench` — Assumption 2.3, terminal.
* `coeffOrigin_bench` — Assumption 2.2.
* `coeffBorelW2_bench` — the joint Borel measurability of §2.3.
* `timeIndependent_bench`, `coeffTimeRegular_bench` — Assumption 6.4, with `ω ≡ 0`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

/-! ### The projection `G⁺G` -/

section Projection

variable {n m : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)

/-- The orthogonal projection `G⁺G` of `ℝⁿ` onto `(ker G)^⊥`, with `G⁺` the Moore–Penrose
pseudoinverse of `G ∈ ℝ^{m×n}`. -/
noncomputable def kerPerpProj : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearMap.ker (GX G).toLinearMap)ᗮ.starProjection

/-- **`G (G⁺G x) = G x`**: `x − G⁺G x` lies in `ker G`. -/
theorem GX_kerPerpProj (x : EuclideanSpace ℝ (Fin n)) : GX G (kerPerpProj G x) = GX G x := by
  have h := (LinearMap.ker (GX G).toLinearMap)ᗮ.sub_starProjection_mem_orthogonal x
  rw [Submodule.orthogonal_orthogonal] at h
  have h2 : GX G (x - kerPerpProj G x) = 0 := h
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

/-- `G⁺G x` lies in the range of `Gᵀ`, which is `(ker G)^⊥`. -/
theorem exists_adjoint_eq_kerPerpProj (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y, ContinuousLinearMap.adjoint (GX G) y = kerPerpProj G x := by
  have h : kerPerpProj G x ∈ (LinearMap.ker (GX G).toLinearMap)ᗮ :=
    (LinearMap.ker (GX G).toLinearMap)ᗮ.starProjection_apply_mem x
  rw [ContinuousLinearMap.orthogonal_ker,
    IsClosed.submodule_topologicalClosure_eq (Submodule.closed_of_finiteDimensional _)] at h
  exact h

/-- The projection `G⁺G` does not increase norms. -/
theorem norm_kerPerpProj_le (x : EuclideanSpace ℝ (Fin n)) : ‖kerPerpProj G x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le _ x

/-- For the identity matrix `G⁺G` is the identity. -/
theorem kerPerpProj_one :
    kerPerpProj (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ _ := by
  have hker : LinearMap.ker (GX (1 : Matrix (Fin n) (Fin n) ℝ)).toLinearMap = ⊥ := by
    rw [GX_one]
    exact LinearMap.ker_id
  unfold kerPerpProj
  simp only [hker, Submodule.bot_orthogonal_eq_top, Submodule.starProjection_top]

variable {G}

/-- **`|G⁺G x|² ≤ c_G |G x|²` with `c_G = s_min(G)⁻²`**, for `G` of full rank
`rank G = min(m, n)`, in every rank regime. -/
theorem norm_kerPerpProj_sq_le (hG : G.rank = min m n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖kerPerpProj G x‖ ^ 2 ≤ (sMin G ^ 2)⁻¹ * ‖GX G x‖ ^ 2 := by
  rw [← GX_kerPerpProj G x]
  rcases le_total n m with h | h
  · exact gCoerciveForward_of_rank hG h _
  · obtain ⟨y, hy⟩ := exists_adjoint_eq_kerPerpProj G x
    set v := kerPerpProj G x
    set c := (sMin G ^ 2)⁻¹
    have hc0 : 0 ≤ c := inv_nonneg.mpr (sq_nonneg _)
    have hyc : ‖y‖ ^ 2 ≤ c * ‖v‖ ^ 2 := by
      have := gCoerciveBackward_of_rank hG h y
      rwa [hy] at this
    have hv : ‖v‖ ^ 2 ≤ ‖y‖ * ‖GX G v‖ := by
      rw [← real_inner_self_eq_norm_sq]
      calc inner ℝ v v = inner ℝ (ContinuousLinearMap.adjoint (GX G) y) v := by rw [hy]
        _ = inner ℝ y (GX G v) := ContinuousLinearMap.adjoint_inner_left _ _ _
        _ ≤ ‖y‖ * ‖GX G v‖ := real_inner_le_norm _ _
    rcases (norm_nonneg v).lt_or_eq with hpos | hzero
    · have h1 : (‖v‖ ^ 2) ^ 2 ≤ (‖y‖ * ‖GX G v‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hv 2
      have h2 : (‖y‖ * ‖GX G v‖) ^ 2 ≤ c * ‖v‖ ^ 2 * ‖GX G v‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hyc (sq_nonneg _)
      have hv2 : 0 < ‖v‖ ^ 2 := by positivity
      have h3 : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * (c * ‖GX G v‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h3 hv2
    · rw [← hzero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity

/-- **`|G⁺G x| ≤ s_min(G)⁻¹ |G x|`** for `G` of full rank. -/
theorem norm_kerPerpProj_le_inv_sMin_mul (hG : G.rank = min m n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖kerPerpProj G x‖ ≤ (sMin G)⁻¹ * ‖GX G x‖ := by
  have h := norm_kerPerpProj_sq_le hG x
  rw [← inv_pow, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (sMin_nonneg G)) (norm_nonneg _)) two_ne_zero).mp h

end Projection

/-! ### The coefficients -/

section Coefficients

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) {n m d : ℕ}
  (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar Gbar β₁ β₂ : ℝ)
  (σ₀ : EuclideanSpace ℝ (Fin n × Fin d)) (h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν)

/-- **The linear benchmark of §8.1.1** on `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)`: for
`θ = (x, y, z, u)`, a law `μ` on `H` with state mean `m_X(μ)` and a law `ρ` on `ℝⁿ` with
barycentre `𝔟(ρ)`,
`b = ā G⁺G m_X(μ) − β₁ Gᵀ y`, `σ = σ₀ − β₁ Gᵀ z`, `h = h₀ − β₁ Gᵀ u`,
`f = β₂ G x + c̄ G m_X(μ)`, `g(x, ρ) = G x + Ḡ G 𝔟(ρ)`. -/
noncomputable def benchCoeffs : Coeffs ν n m d where
  b _ θ μ := abar • kerPerpProj G (tupleMean μ).1 - β₁ • ContinuousLinearMap.adjoint (GX G) θ.2.1
  σ _ θ _ := σ₀ - β₁ • ContinuousLinearMap.adjoint (GZ G) θ.2.2.1
  h _ θ _ := h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) θ.2.2.2
  f _ θ μ := β₂ • GX G θ.1 + cbar • GX G (tupleMean μ).1
  g x ρ := GX G x + Gbar • GX G (barycentre ρ)

/-- The interior Lipschitz constant of the benchmark,
`|β₁| (‖G‖ + ‖G_Z‖ + ‖G_U‖) + |β₂| ‖G‖ + |ā| + |c̄| ‖G‖`. -/
noncomputable def benchLip : ℝ :=
  |β₁| * (‖GX G‖ + ‖GZ (d := d) G‖ + ‖GU G ν‖) + |β₂| * ‖GX G‖ + |abar| + |cbar| * ‖GX G‖

/-- The terminal Lipschitz constant of the benchmark, `‖G‖ (1 + |Ḡ|)`. -/
noncomputable def benchLipT : ℝ :=
  ‖GX G‖ * (1 + |Gbar|)

variable {ν G abar cbar Gbar β₁ β₂ σ₀ h₀}

/-- `‖a • u − b • v‖ ≤ |a| ‖u‖ + |b| ‖v‖`. -/
theorem norm_smul_sub_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (u v : V) : ‖a • u - b • v‖ ≤ |a| * ‖u‖ + |b| * ‖v‖ := by
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The arithmetic of the interior Lipschitz bound: channel bounds with nonnegative
coefficients `a₁, …, a₄`, `g, g_Z, g_U` combine into one bound with the constant
`a₁ (g + g_Z + g_U) + a₂ g + a₃ + a₄ g`. -/
theorem bench_lip_arith {a₁ a₂ a₃ a₄ g gz gu x y z u w q b σ h f : ℝ} (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (hg : 0 ≤ g) (hgz : 0 ≤ gz) (hgu : 0 ≤ gu)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (hq : 0 ≤ q) (hqw : q ≤ w)
    (hb : b ≤ a₃ * q + a₁ * g * y) (hσ : σ ≤ a₁ * gz * z) (hh : h ≤ a₁ * gu * u)
    (hf : f ≤ a₂ * g * x + a₄ * g * q) :
    b + σ + h + f ≤ (a₁ * (g + gz + gu) + a₂ * g + a₃ + a₄ * g) * (x + y + z + u + w) := by
  have p₁ : 0 ≤ a₁ * g := mul_nonneg ha₁ hg
  have p₂ : 0 ≤ a₁ * gz := mul_nonneg ha₁ hgz
  have p₃ : 0 ≤ a₁ * gu := mul_nonneg ha₁ hgu
  have p₄ : 0 ≤ a₂ * g := mul_nonneg ha₂ hg
  have p₅ : 0 ≤ a₄ * g := mul_nonneg ha₄ hg
  set K := a₁ * (g + gz + gu) + a₂ * g + a₃ + a₄ * g with hK
  have hK' : K = a₁ * g + a₁ * gz + a₁ * gu + a₂ * g + a₃ + a₄ * g := by rw [hK]; ring
  have hK0 : 0 ≤ K := by rw [hK']; linarith
  have cX : a₂ * g * x ≤ K * x := mul_le_mul_of_nonneg_right (by rw [hK']; linarith) hx
  have cY : a₁ * g * y ≤ K * y := mul_le_mul_of_nonneg_right (by rw [hK']; linarith) hy
  have cZ : a₁ * gz * z ≤ K * z := mul_le_mul_of_nonneg_right (by rw [hK']; linarith) hz
  have cU : a₁ * gu * u ≤ K * u := mul_le_mul_of_nonneg_right (by rw [hK']; linarith) hu
  have cW : (a₃ + a₄ * g) * q ≤ K * w :=
    mul_le_mul (by rw [hK']; linarith) hqw hq hK0
  have e₁ : (a₃ + a₄ * g) * q = a₃ * q + a₄ * g * q := by ring
  have e₂ : K * (x + y + z + u + w) = K * x + K * y + K * z + K * u + K * w := by ring
  rw [e₂]
  linarith

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- The state mean is `1`-Lipschitz for the Hilbert-norm `W₂`: `|m_X(μ) − m_X(μ')| ≤ W₂(μ, μ')`. -/
theorem norm_tupleMean_fst_sub_le (μ μ' : P2 (TupleH ν n m d)) :
    ‖(tupleMean μ).1 - (tupleMean μ').1‖ ≤ w2H μ μ' := by
  rw [← Prod.fst_sub]
  exact (norm_fst_le _).trans ((norm_le_norm_toL2 _).trans (norm_toL2_tupleMean_sub_le μ μ'))

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The interior Lipschitz constant is nonnegative. -/
theorem benchLip_nonneg : 0 ≤ benchLip (d := d) ν G abar cbar β₁ β₂ := by
  unfold benchLip
  positivity

/-- **Assumption 2.3, interior, pointwise, for the benchmark**, with the Hilbert-norm `W₂`: at
every time, pair of points and pair of laws,
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(μ, μ'))`
with `L = benchLip`. -/
theorem lipschitzCoefficients_bench :
    LipschitzCoefficients (benchLip (d := d) ν G abar cbar β₁ β₂)
      (w2H (HX := EuclideanSpace ℝ (Fin n)) (HY := EuclideanSpace ℝ (Fin m))
        (HZY := EuclideanSpace ℝ (Fin m × Fin d)) (HUY := Lp (EuclideanSpace ℝ (Fin m)) 2 ν))
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f := by
  intro t θ θ' μ μ'
  simp only [benchCoeffs]
  have hm := norm_tupleMean_fst_sub_le μ μ'
  have hA : ‖ContinuousLinearMap.adjoint (GX G)‖ = ‖GX G‖ := LinearIsometryEquiv.norm_map _ _
  have hAz : ‖ContinuousLinearMap.adjoint (GZ (d := d) G)‖ = ‖GZ (d := d) G‖ :=
    LinearIsometryEquiv.norm_map _ _
  have hAu : ‖ContinuousLinearMap.adjoint (GU G ν)‖ = ‖GU G ν‖ :=
    LinearIsometryEquiv.norm_map _ _
  generalize ContinuousLinearMap.adjoint (GX G) = A at hA
  generalize ContinuousLinearMap.adjoint (GZ (d := d) G) = Az at hAz
  generalize ContinuousLinearMap.adjoint (GU G ν) = Au at hAu
  have eb : abar • kerPerpProj G (tupleMean μ).1 - β₁ • A θ.2.1
      - (abar • kerPerpProj G (tupleMean μ').1 - β₁ • A θ'.2.1)
      = abar • kerPerpProj G ((tupleMean μ).1 - (tupleMean μ').1)
        - β₁ • A (θ.2.1 - θ'.2.1) := by
    rw [map_sub, map_sub]; module
  have eσ : σ₀ - β₁ • Az θ.2.2.1 - (σ₀ - β₁ • Az θ'.2.2.1)
      = (0 : ℝ) • σ₀ - β₁ • Az (θ.2.2.1 - θ'.2.2.1) := by
    rw [map_sub]; module
  have eh : h₀ - β₁ • Au θ.2.2.2 - (h₀ - β₁ • Au θ'.2.2.2)
      = (0 : ℝ) • h₀ - β₁ • Au (θ.2.2.2 - θ'.2.2.2) := by
    rw [map_sub]; module
  have ef : β₂ • GX G θ.1 + cbar • GX G (tupleMean μ).1
        - (β₂ • GX G θ'.1 + cbar • GX G (tupleMean μ').1)
      = β₂ • GX G (θ.1 - θ'.1) - (-cbar) • GX G ((tupleMean μ).1 - (tupleMean μ').1) := by
    rw [map_sub, map_sub]; module
  generalize (tupleMean μ).1 - (tupleMean μ').1 = δm at hm eb ef
  have hb : ‖abar • kerPerpProj G δm - β₁ • A (θ.2.1 - θ'.2.1)‖
      ≤ |abar| * ‖δm‖ + |β₁| * ‖GX G‖ * ‖θ.2.1 - θ'.2.1‖ := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have h2 : ‖A (θ.2.1 - θ'.2.1)‖ ≤ ‖GX G‖ * ‖θ.2.1 - θ'.2.1‖ := hA ▸ A.le_opNorm _
    rw [mul_assoc |β₁|]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_kerPerpProj_le G δm) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hσ : ‖(0 : ℝ) • σ₀ - β₁ • Az (θ.2.2.1 - θ'.2.2.1)‖
      ≤ |β₁| * ‖GZ (d := d) G‖ * ‖θ.2.2.1 - θ'.2.2.1‖ := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have h2 : ‖Az (θ.2.2.1 - θ'.2.2.1)‖ ≤ ‖GZ (d := d) G‖ * ‖θ.2.2.1 - θ'.2.2.1‖ :=
      hAz ▸ Az.le_opNorm _
    rw [abs_zero, zero_mul, zero_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hh : ‖(0 : ℝ) • h₀ - β₁ • Au (θ.2.2.2 - θ'.2.2.2)‖
      ≤ |β₁| * ‖GU G ν‖ * ‖θ.2.2.2 - θ'.2.2.2‖ := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have h2 : ‖Au (θ.2.2.2 - θ'.2.2.2)‖ ≤ ‖GU G ν‖ * ‖θ.2.2.2 - θ'.2.2.2‖ :=
      hAu ▸ Au.le_opNorm _
    rw [abs_zero, zero_mul, zero_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hf : ‖β₂ • GX G (θ.1 - θ'.1) - (-cbar) • GX G δm‖
      ≤ |β₂| * ‖GX G‖ * ‖θ.1 - θ'.1‖ + |cbar| * ‖GX G‖ * ‖δm‖ := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    rw [abs_neg, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ((GX G).le_opNorm _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((GX G).le_opNorm _) (abs_nonneg _))
  rw [eb, eσ, eh, ef]
  exact bench_lip_arith (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hm hb hσ hh hf

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Assumption 2.3, terminal, pointwise, for the benchmark**:
`|g(x, ρ) − g(x', ρ')| ≤ ‖G‖ (1 + |Ḡ|) (|x − x'| + W₂(ρ, ρ'))`. -/
theorem lipschitzTerminalP2_bench :
    LipschitzTerminalP2 (benchLipT G Gbar) (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g := by
  intro x x' ρ ρ'
  have e : GX G x + Gbar • GX G (barycentre ρ) - (GX G x' + Gbar • GX G (barycentre ρ'))
      = (1 : ℝ) • GX G (x - x') - (-Gbar) • GX G (barycentre ρ - barycentre ρ') := by
    rw [map_sub, map_sub]; module
  simp only [benchCoeffs]
  rw [e]
  refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
  have h1 := (GX G).le_opNorm (x - x')
  have h2 := (GX G).le_opNorm (barycentre ρ - barycentre ρ')
  have h3 := norm_barycentre_sub_le ρ ρ'
  have nG := norm_nonneg (GX G)
  have nb := norm_nonneg (barycentre ρ - barycentre ρ')
  have nx := norm_nonneg (x - x')
  have aG := abs_nonneg Gbar
  rw [abs_one, one_mul, abs_neg, benchLipT]
  have h4 : |Gbar| * ‖GX G (barycentre ρ - barycentre ρ')‖ ≤ |Gbar| * (‖GX G‖ * w2P ρ ρ') :=
    mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 nG)) aG
  have h5 := mul_nonneg nG (w2P_nonneg ρ ρ')
  have h6 := mul_nonneg (mul_nonneg aG nG) nx
  have e : ‖GX G‖ * (1 + |Gbar|) * (‖x - x'‖ + w2P ρ ρ')
      = ‖GX G‖ * ‖x - x'‖ + ‖GX G‖ * w2P ρ ρ' + |Gbar| * ‖GX G‖ * ‖x - x'‖
        + |Gbar| * (‖GX G‖ * w2P ρ ρ') := by ring
  rw [e]
  linarith

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- Assumption 2.3, terminal, along the diagonal, for the benchmark, with any constant
`L ≥ ‖G‖ (1 + |Ḡ|)`. -/
theorem terminalLipschitz_bench {L : ℝ} (hL : benchLipT G Gbar ≤ L) :
    TerminalLipschitz ℱ P T L (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g :=
  terminalLipschitz_of_lipschitzTerminalP2 fun x x' ρ ρ' =>
    (lipschitzTerminalP2_bench x x' ρ ρ').trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (norm_nonneg _) (w2P_nonneg _ _)))

/-- **The origin values of the benchmark** are `b = 0`, `σ = σ₀`, `h = h₀`, `f = 0` at every
time. -/
theorem bench_origin (t : ℝ) :
    (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).b t 0 (P2.dirac 0) = 0
      ∧ (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).σ t 0 (P2.dirac 0) = σ₀
      ∧ (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).h t 0 (P2.dirac 0) = h₀
      ∧ (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).f t 0 (P2.dirac 0) = 0 := by
  simp [benchCoeffs, tupleMean_dirac]

/-- **Assumption 2.2 for the benchmark**: the origin values are independent of the time, hence
square integrable over `[0, T]`. -/
theorem coeffOrigin_bench (T : ℝ) : CoeffOrigin T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  originIntegrable_const T _ _ _ _

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The benchmark is time-independent.** -/
theorem timeIndependent_bench (T : ℝ) :
    TimeIndependent T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- **Assumption 6.4 for the benchmark**, with `ω ≡ 0`. -/
theorem coeffTimeRegular_bench (T : ℝ) :
    CoeffTimeRegular T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  coeffTimeRegular_of_timeIndependent (timeIndependent_bench T)

/-- **Assumption 2.3, interior, along the diagonal, for the benchmark**, with the Hilbert-norm
`W₂` and any constant `L ≥ benchLip`. -/
theorem diagonalLipschitzH_bench {L : ℝ} (hL : benchLip (d := d) ν G abar cbar β₁ β₂ ≤ L) :
    DiagonalLipschitzH ℱ P T L (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
    (lipschitzCoefficients_bench t (Θ ω) (Θ' ω) _ _).trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (by unfold tupleNorm; positivity)
        (w2H_nonneg _ _)))

/-- **The joint Borel measurability of §2.3 for the benchmark**: the coefficients are continuous on
`[0, T] × H × P₂(H)`, with the Hilbert-norm `W₂` on `P₂(H)`, hence Borel measurable there. -/
theorem coeffBorelW2_bench (T : ℝ) :
    CoeffBorelW2 T (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have hm : Continuous fun p : S => (tupleMean p.2.2.toP2).1 :=
    continuous_fst.comp
      (lipschitzWith_tupleMean.continuous.comp (continuous_snd.comp continuous_snd))
  have hb : Continuous fun p : S => abar • kerPerpProj G (tupleMean p.2.2.toP2).1
      - β₁ • ContinuousLinearMap.adjoint (GX G) p.2.1.2.1 :=
    (((kerPerpProj G).continuous.comp hm).const_smul abar).sub
      (((ContinuousLinearMap.adjoint (GX G)).continuous.comp
        (continuous_fst.comp (continuous_snd.comp hθ))).const_smul β₁)
  have hσ : Continuous fun p : S =>
      σ₀ - β₁ • ContinuousLinearMap.adjoint (GZ (d := d) G) p.2.1.2.2.1 :=
    continuous_const.sub (((ContinuousLinearMap.adjoint (GZ (d := d) G)).continuous.comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hθ)))).const_smul β₁)
  have hh : Continuous fun p : S => h₀ - β₁ • ContinuousLinearMap.adjoint (GU G ν) p.2.1.2.2.2 :=
    continuous_const.sub (((ContinuousLinearMap.adjoint (GU G ν)).continuous.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hθ)))).const_smul β₁)
  have hf : Continuous fun p : S => β₂ • GX G p.2.1.1 + cbar • GX G (tupleMean p.2.2.toP2).1 :=
    (((GX G).continuous.comp (continuous_fst.comp hθ)).const_smul β₂).add
      (((GX G).continuous.comp hm).const_smul cbar)
  exact
    { b_meas := hb.borel_measurable
      σ_meas := hσ.borel_measurable
      h_meas := hh.borel_measurable
      f_meas := hf.borel_measurable }

end Coefficients

end APosteriori
