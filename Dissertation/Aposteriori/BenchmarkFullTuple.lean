/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.Benchmark

/-!
# The full-tuple-law variant of the linear benchmark

The full-tuple-law variant of §8.1.2 of the a-posteriori paper, with every coefficient, dimension
and law statistic written out, is the scalar system `n = m = d = 1`, `G = 1`, over a finite Lévy
measure `ν` on a countably generated mark space `E`, on the tuple space
`H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`: for `θ = (x, y, z, u)`, a law `μ` on `H` and a law `ρ` on `ℝ`,

`b(t, θ, μ) = 𝔪(μ) − β₁ y`, `σ(t, θ, μ) = σ₀ − β₁ z`, `h(t, θ, μ) = h₀ − β₁ u`,
`f(t, θ, μ) = β₂ x`, `g(x, ρ) = x`,

with a diffusion floor `σ₀ ∈ ℝ^{1×1}`, a jump floor `h₀ ∈ L²(ν; ℝ)`, and the full-tuple mean
statistic

`𝔪(μ) = λ_X m_X(μ) + λ_Y m_Y(μ) + λ_Z m_Z(μ) + λ_U ∫_E m_U(μ)(e) ν(de)`,

where `m(μ) = (m_X, m_Y, m_Z, m_U)(μ) = ∫_H θ μ(dθ)` is the mean of `μ` and `ℝ^{1×1}` is
identified with `ℝ` through the entry of a `1 × 1` matrix. The statistic enters the forward
drift only.

The mark integral `u ↦ ∫_E u dν` is continuous and linear on `L²(ν; F)` for a finite `ν`: for
the constant function `c`, `⟨c, ∫_E u dν⟩ = ⟨c, u⟩_{L²(ν)}`, so
`‖∫_E u dν‖ ≤ ν(E)^{1/2} ‖u‖_{L²(ν)}`. Hence

`|𝔪(μ) − 𝔪(μ')| ≤ L_μ W₂(μ, μ')`, `L_μ = |λ_X| + |λ_Y| + |λ_Z| + |λ_U| ν(E)^{1/2}`,

and Assumption 2.3 holds at every pair of points and laws with the interior constant
`|β₁| + |β₂| + L_μ` and the terminal constant `1`. The origin values are `0, σ₀, h₀, 0`, which
gives Assumption 2.2; the coefficients are continuous, which gives (2.3); and being
time-independent they satisfy Assumption 6.4 with `ω ≡ 0`.

## Main definitions

* `markIntegral` — the mark integral `u ↦ ∫_E u dν` on `L²(ν; F)` for a finite `ν`.
* `matOneEquiv` — the identification of `ℝ^{1×1}` with `ℝ`.
* `correctedFullTupleStat` — the linear statistic `λ_X x + λ_Y y + λ_Z z + λ_U ∫_E u dν`.
* `correctedFullTupleCoeffs` — the coefficients of the full-tuple-law variant.
* `correctedFullTupleLawLip`, `correctedFullTupleLip` — the law constant `L_μ` and the
  Lipschitz constant `max(|β₁| + |β₂| + L_μ, 1)`.

## Main statements

* `inner_integral_eq_inner_const`, `norm_integral_Lp_le` — the mark integral is the pairing with
  a constant and has norm at most `ν(E)^{1/2}`.
* `norm_correctedFullTupleStat_tupleMean_sub_le` — `|𝔪(μ) − 𝔪(μ')| ≤ L_μ W₂(μ, μ')`.
* `lipschitzCoefficients_correctedFullTuple`, `lipschitzTerminalP2_correctedFullTuple` —
  Assumption 2.3 at every pair of points and laws.
* `coeffOrigin_correctedFullTuple` — Assumption 2.2.
* `coeffBorelW2_correctedFullTuple` — (2.3).
* `timeIndependent_correctedFullTuple`, `coeffTimeRegular_correctedFullTuple` — Assumption 6.4.
-/

open MeasureTheory Filter Dissertation.Law Dissertation.WellPosedness
  Dissertation.WellPosedness.System Dissertation.WellPosedness.Existence
open scoped ENNReal

namespace Dissertation.Aposteriori

/-! ### The mark integral on `L²(ν)` -/

section MarkIntegral

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **`⟨c, ∫_E u dν⟩ = ⟨c, u⟩_{L²(ν)}`** for the constant function `c` of `L²(ν; F)`. -/
theorem inner_integral_eq_inner_const (c : F) (u : Lp F 2 ν) :
    inner ℝ c (∫ e, u e ∂ν) = inner ℝ (Lp.const 2 ν c) u := by
  rw [← indicatorConstLp_univ, L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ
    MeasurableSet.univ (measure_ne_top ν _) c u, Measure.restrict_univ]

/-- **`‖∫_E u dν‖ ≤ ν(E)^{1/2} ‖u‖_{L²(ν)}`**. -/
theorem norm_integral_Lp_le (u : Lp F 2 ν) : ‖∫ e, u e ∂ν‖ ≤ √(ν.real Set.univ) * ‖u‖ := by
  have hc : ‖Lp.const 2 ν (∫ e, u e ∂ν)‖ ≤ ‖∫ e, u e ∂ν‖ * √(ν.real Set.univ) := by
    have h := Lp.norm_const_le (p := 2) (μ := ν) (∫ e, u e ∂ν)
    rwa [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at h
  have h1 : ‖∫ e, u e ∂ν‖ ^ 2 ≤ ‖∫ e, u e ∂ν‖ * (√(ν.real Set.univ) * ‖u‖) := by
    rw [← real_inner_self_eq_norm_sq, inner_integral_eq_inner_const, ← mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rcases (norm_nonneg (∫ e, u e ∂ν)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith

/-- The mark integral `u ↦ ∫_E u dν` on `L²(ν; F)`, for a finite measure `ν`. -/
noncomputable def markIntegral : Lp F 2 ν →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ e, u e ∂ν
      map_add' := fun u v => by
        rw [integral_congr_ae (Lp.coeFn_add u v)]
        exact integral_add ((Lp.memLp u).integrable one_le_two)
          ((Lp.memLp v).integrable one_le_two)
      map_smul' := fun c u => by
        rw [integral_congr_ae (Lp.coeFn_smul c u)]
        exact integral_smul c _ }
    (√(ν.real Set.univ)) (norm_integral_Lp_le ν)

end MarkIntegral

/-! ### Scalars -/

section Scalars

/-- The identification of `ℝ^{1×1}` with `ℝ`: a `1 × 1` matrix is sent to its entry. -/
noncomputable def matOneEquiv :
    EuclideanSpace ℝ (Fin 1 × Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodUnique (Fin 1) (Fin 1))

theorem matOneEquiv_apply (z : EuclideanSpace ℝ (Fin 1 × Fin 1)) :
    matOneEquiv z 0 = z (0, 0) := by
  simp [matOneEquiv, Equiv.piCongrLeft']

/-- The inner product on `ℝ¹` is the product of the coordinates. -/
theorem inner_fin_one (a b : EuclideanSpace ℝ (Fin 1)) : inner ℝ a b = a 0 * b 0 := by
  simp [PiLp.inner_apply]
  ring

/-- The squared norm on `ℝ¹` is the squared coordinate. -/
theorem norm_sq_fin_one (a : EuclideanSpace ℝ (Fin 1)) : ‖a‖ ^ 2 = a 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

end Scalars

/-! ### The coefficients -/

section Coefficients

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
  (β₁ β₂ lX lY lZ lU : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1))
  (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν)

/-- The full-tuple linear statistic on `H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`,
`(x, y, z, u) ↦ λ_X x + λ_Y y + λ_Z z + λ_U ∫_E u dν`. -/
noncomputable def correctedFullTupleStat : TupleH ν 1 1 1 →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  lX • ContinuousLinearMap.fst ℝ _ _
    + lY • (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    + lZ • (matOneEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    + lU • (markIntegral ν).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem correctedFullTupleStat_apply (θ : TupleH ν 1 1 1) :
    correctedFullTupleStat ν lX lY lZ lU θ
      = lX • θ.1 + lY • θ.2.1 + lZ • matOneEquiv θ.2.2.1 + lU • ∫ e, θ.2.2.2 e ∂ν :=
  rfl

/-- **The full-tuple-law variant of the linear benchmark**, with the coefficients written out:
`n = m = d = 1`, `G = 1`, and for `θ = (x, y, z, u)` in `H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`, a law
`μ` on `H` with mean `m(μ) = (m_X, m_Y, m_Z, m_U)(μ)` and a law `ρ` on `ℝ`,
`b = 𝔪(μ) − β₁ y` with `𝔪(μ) = λ_X m_X(μ) + λ_Y m_Y(μ) + λ_Z m_Z(μ) + λ_U ∫_E m_U(μ) dν`,
`σ = σ₀ − β₁ z`, `h = h₀ − β₁ u`, `f = β₂ x`, `g(x, ρ) = x`. -/
noncomputable def correctedFullTupleCoeffs : Coeffs ν 1 1 1 where
  b _ θ μ := correctedFullTupleStat ν lX lY lZ lU (tupleMean μ) - β₁ • θ.2.1
  σ _ θ _ := σ₀ - β₁ • θ.2.2.1
  h _ θ _ := h₀ - β₁ • θ.2.2.2
  f _ θ _ := β₂ • θ.1
  g x _ := x

/-- The law constant `L_μ = |λ_X| + |λ_Y| + |λ_Z| + |λ_U| ν(E)^{1/2}` of the statistic. -/
noncomputable def correctedFullTupleLawLip : ℝ :=
  |lX| + |lY| + |lZ| + |lU| * √(ν.real Set.univ)

/-- The Lipschitz constant `max(|β₁| + |β₂| + L_μ, 1)` of the full-tuple-law variant in
Assumption 2.3. -/
noncomputable def correctedFullTupleLip : ℝ :=
  max (|β₁| + |β₂| + correctedFullTupleLawLip ν lX lY lZ lU) 1

variable {ν β₁ β₂ lX lY lZ lU σ₀ h₀}

omit [IsFiniteMeasure ν] in
theorem correctedFullTupleLawLip_nonneg : 0 ≤ correctedFullTupleLawLip ν lX lY lZ lU := by
  unfold correctedFullTupleLawLip
  positivity

/-- **`|𝔪(θ)| ≤ L_μ ‖θ‖`** in the norm of the product `H`. -/
theorem norm_correctedFullTupleStat_le (θ : TupleH ν 1 1 1) :
    ‖correctedFullTupleStat ν lX lY lZ lU θ‖ ≤ correctedFullTupleLawLip ν lX lY lZ lU * ‖θ‖ := by
  rw [correctedFullTupleStat_apply]
  have h1 : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
  have h2 : ‖θ.2.1‖ ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
  have h3 : ‖θ.2.2.1‖ ≤ ‖θ‖ :=
    (norm_fst_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have h4 : ‖θ.2.2.2‖ ≤ ‖θ‖ :=
    (norm_snd_le θ.2.2).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))
  have hU := norm_integral_Lp_le ν θ.2.2.2
  have hs := Real.sqrt_nonneg (ν.real Set.univ)
  have hZ : ‖matOneEquiv θ.2.2.1‖ = ‖θ.2.2.1‖ := LinearIsometryEquiv.norm_map _ _
  calc ‖lX • θ.1 + lY • θ.2.1 + lZ • matOneEquiv θ.2.2.1 + lU • ∫ e, θ.2.2.2 e ∂ν‖
      ≤ |lX| * ‖θ.1‖ + |lY| * ‖θ.2.1‖ + |lZ| * ‖θ.2.2.1‖
          + |lU| * (√(ν.real Set.univ) * ‖θ.2.2.2‖) := by
        refine norm_add₄_le.trans ?_
        simp only [norm_smul, Real.norm_eq_abs, hZ]
        gcongr
    _ ≤ correctedFullTupleLawLip ν lX lY lZ lU * ‖θ‖ := by
        unfold correctedFullTupleLawLip
        have a1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg lX)
        have a2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg lY)
        have a3 := mul_le_mul_of_nonneg_left h3 (abs_nonneg lZ)
        have a4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hs) (abs_nonneg lU)
        nlinarith

/-- **Assumption 2.3, terminal, pointwise, for the full-tuple-law variant**:
`|g(x, ρ) − g(x', ρ')| ≤ |x − x'| + W₂(ρ, ρ')`. -/
theorem lipschitzTerminalP2_correctedFullTuple :
    LipschitzTerminalP2 1 (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀).g := by
  intro x x' ρ ρ'
  simp only [correctedFullTupleCoeffs, one_mul]
  exact le_add_of_nonneg_right (w2P_nonneg _ _)

/-- **Assumption 2.3, terminal, along the diagonal, for the full-tuple-law variant**, with any
constant `L ≥ 1`. -/
theorem terminalLipschitz_correctedFullTuple {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P] {T L : ℝ}
    (hL : 1 ≤ L) :
    TerminalLipschitz ℱ P T L (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀).g :=
  terminalLipschitz_of_lipschitzTerminalP2 fun x x' ρ ρ' =>
    (lipschitzTerminalP2_correctedFullTuple x x' ρ ρ').trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (norm_nonneg _) (w2P_nonneg _ _)))

variable [MeasurableSpace.CountablyGenerated E]

/-- **`|𝔪(μ) − 𝔪(μ')| ≤ L_μ W₂(μ, μ')`** for the Hilbert-norm `W₂` on `P₂(H)`. -/
theorem norm_correctedFullTupleStat_tupleMean_sub_le (μ μ' : P2 (TupleH ν 1 1 1)) :
    ‖correctedFullTupleStat ν lX lY lZ lU (tupleMean μ)
        - correctedFullTupleStat ν lX lY lZ lU (tupleMean μ')‖
      ≤ correctedFullTupleLawLip ν lX lY lZ lU * w2H μ μ' := by
  rw [← map_sub]
  exact (norm_correctedFullTupleStat_le _).trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_toL2 _).trans (norm_toL2_tupleMean_sub_le μ μ'))
    correctedFullTupleLawLip_nonneg)

/-- **Assumption 2.3, interior, pointwise, for the full-tuple-law variant**, with the
Hilbert-norm `W₂`: at every time, pair of points and pair of laws,
`|δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L (|δX| + |δY| + |δZ|_F + ‖δU‖_{L²(ν)} + W₂(μ, μ'))`
with `L = |β₁| + |β₂| + L_μ`. -/
theorem lipschitzCoefficients_correctedFullTuple :
    LipschitzCoefficients (|β₁| + |β₂| + correctedFullTupleLawLip ν lX lY lZ lU)
      (w2H (HX := EuclideanSpace ℝ (Fin 1)) (HY := EuclideanSpace ℝ (Fin 1))
        (HZY := EuclideanSpace ℝ (Fin 1 × Fin 1)) (HUY := Lp (EuclideanSpace ℝ (Fin 1)) 2 ν))
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀).b
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀).σ
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀).h
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀).f := by
  intro t θ θ' μ μ'
  simp only [correctedFullTupleCoeffs]
  have hm := norm_correctedFullTupleStat_tupleMean_sub_le (lX := lX) (lY := lY) (lZ := lZ)
    (lU := lU) μ μ'
  have eb : correctedFullTupleStat ν lX lY lZ lU (tupleMean μ) - β₁ • θ.2.1
      - (correctedFullTupleStat ν lX lY lZ lU (tupleMean μ') - β₁ • θ'.2.1)
      = (correctedFullTupleStat ν lX lY lZ lU (tupleMean μ)
          - correctedFullTupleStat ν lX lY lZ lU (tupleMean μ')) - β₁ • (θ.2.1 - θ'.2.1) := by
    module
  have eσ : σ₀ - β₁ • θ.2.2.1 - (σ₀ - β₁ • θ'.2.2.1) = -(β₁ • (θ.2.2.1 - θ'.2.2.1)) := by
    module
  have eh : h₀ - β₁ • θ.2.2.2 - (h₀ - β₁ • θ'.2.2.2) = -(β₁ • (θ.2.2.2 - θ'.2.2.2)) := by
    module
  have ef : β₂ • θ.1 - β₂ • θ'.1 = β₂ • (θ.1 - θ'.1) := (smul_sub _ _ _).symm
  rw [eb, eσ, eh, ef, norm_neg, norm_neg, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hb := norm_sub_le (correctedFullTupleStat ν lX lY lZ lU (tupleMean μ)
    - correctedFullTupleStat ν lX lY lZ lU (tupleMean μ')) (β₁ • (θ.2.1 - θ'.2.1))
  rw [norm_smul, Real.norm_eq_abs] at hb
  unfold tupleNorm
  simp only [Prod.fst_sub, Prod.snd_sub]
  have nx := norm_nonneg (θ.1 - θ'.1)
  have ny := norm_nonneg (θ.2.1 - θ'.2.1)
  have nz := norm_nonneg (θ.2.2.1 - θ'.2.2.1)
  have nu := norm_nonneg (θ.2.2.2 - θ'.2.2.2)
  have nw := w2H_nonneg μ μ'
  have a1 := abs_nonneg β₁
  have a2 := abs_nonneg β₂
  have aL := correctedFullTupleLawLip_nonneg (ν := ν) (lX := lX) (lY := lY) (lZ := lZ) (lU := lU)
  nlinarith [mul_nonneg a1 nx, mul_nonneg a1 nz, mul_nonneg a1 nu, mul_nonneg a1 nw,
    mul_nonneg a1 ny, mul_nonneg a2 nx, mul_nonneg a2 ny, mul_nonneg a2 nz, mul_nonneg a2 nu,
    mul_nonneg a2 nw, mul_nonneg aL nx, mul_nonneg aL ny, mul_nonneg aL nz, mul_nonneg aL nu]

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **Assumption 2.3, interior, along the diagonal, for the full-tuple-law variant**, with the
Hilbert-norm `W₂` and any constant `L ≥ |β₁| + |β₂| + L_μ`. -/
theorem diagonalLipschitzH_correctedFullTuple {L : ℝ}
    (hL : |β₁| + |β₂| + correctedFullTupleLawLip ν lX lY lZ lU ≤ L) :
    DiagonalLipschitzH ℱ P T L (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
  Eventually.of_forall fun t Θ Θ' _ _ _ _ => Eventually.of_forall fun ω =>
    (lipschitzCoefficients_correctedFullTuple t (Θ ω) (Θ' ω) _ _).trans
      (mul_le_mul_of_nonneg_right hL (add_nonneg (by unfold tupleNorm; positivity)
        (w2H_nonneg _ _)))

/-- **Assumption 2.2 for the full-tuple-law variant**: the origin values are independent of the
time, hence square integrable over `[0, T]`. -/
theorem coeffOrigin_correctedFullTuple (T : ℝ) :
    CoeffOrigin T (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
  originIntegrable_const T _ _ _ _

omit [MeasurableSpace.CountablyGenerated E] in
/-- **The full-tuple-law variant is time-independent.** -/
theorem timeIndependent_correctedFullTuple (T : ℝ) :
    TimeIndependent T (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- **Assumption 6.4 for the full-tuple-law variant**, with `ω ≡ 0`. -/
theorem coeffTimeRegular_correctedFullTuple (T : ℝ) :
    CoeffTimeRegular T (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
  coeffTimeRegular_of_timeIndependent (timeIndependent_correctedFullTuple T)

/-- **(2.3) for the full-tuple-law variant**: the coefficients are continuous on
`[0, T] × H × P₂(H)`, with the Hilbert-norm `W₂` on `P₂(H)`, hence Borel measurable there. -/
theorem coeffBorelW2_correctedFullTuple (T : ℝ) :
    CoeffBorelW2 T (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) := by
  set S := Set.Icc (0 : ℝ) T × TupleH ν 1 1 1 × TupleP2WH ν 1 1 1
  have hθ : Continuous fun p : S => p.2.1 := continuous_fst.comp continuous_snd
  have hm : Continuous fun p : S => tupleMean p.2.2.toP2 :=
    lipschitzWith_tupleMean.continuous.comp (continuous_snd.comp continuous_snd)
  have hb : Continuous fun p : S => correctedFullTupleStat ν lX lY lZ lU (tupleMean p.2.2.toP2)
      - β₁ • p.2.1.2.1 :=
    ((correctedFullTupleStat ν lX lY lZ lU).continuous.comp hm).sub
      ((continuous_fst.comp (continuous_snd.comp hθ)).const_smul β₁)
  have hσ : Continuous fun p : S => σ₀ - β₁ • p.2.1.2.2.1 :=
    continuous_const.sub
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hθ))).const_smul β₁)
  have hh : Continuous fun p : S => h₀ - β₁ • p.2.1.2.2.2 :=
    continuous_const.sub
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hθ))).const_smul β₁)
  have hf : Continuous fun p : S => β₂ • p.2.1.1 :=
    (continuous_fst.comp hθ).const_smul β₂
  exact
    { b_meas := hb.borel_measurable
      σ_meas := hσ.borel_measurable
      h_meas := hh.borel_measurable
      f_meas := hf.borel_measurable }

end Coefficients

end Dissertation.Aposteriori
