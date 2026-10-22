/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkFullTuple
import APosteriori.BenchmarkMonotone

/-!
# Assumption 2.5 for the full-tuple-law variant (Remark D.2)

For the full-tuple-law variant `n = m = d = 1`, `G = 1`, over a finite Lévy measure `ν`,

`b = 𝔪(μ) − β₁ y`, `σ = σ₀ − β₁ z`, `h = h₀ − β₁ u`, `f = β₂ x`, `g(x, ρ) = x`,
`𝔪(μ) = λ_X m_X(μ) + λ_Y m_Y(μ) + λ_Z m_Z(μ) + λ_U ∫_E m_U(μ) dν`,

the interior pairing of the interior inequality of Assumption 2.5 at two points and two laws is,
with `δm = m(μ) − m(μ')`,

`⟨δb, δY⟩ + ⟨δσ, δZ⟩ − ⟨δf, δX⟩ + ⟨δh, δU⟩_{L²(ν)}
  = −β₁ (|δY|² + |δZ|² + ‖δU‖²) − β₂ |δX|² + ⟨𝔪(δm), δY⟩`.

Along two diagonal inputs `δm = 𝔼 δΘ`; with the scalars `x = 𝔼 δX`, `y = 𝔼 δY`, `z = 𝔼 δZ` and
`w = ∫_E 𝔼 δU dν` the expectation is

`−β₁ 𝔼[|δY|² + |δZ|² + ‖δU‖²] − β₂ 𝔼|δX|² + (λ_X x + λ_Y y + λ_Z z + λ_U w) y`.

With `ν_E = ν(E)` and `c = w / ν_E`, the mean-field part is
`β₂ x² + β₁ y² + β₁ z² + β₁ ν_E c² − Q(x, y, z, c)`, where `Q` is the quadratic form of the
`4 × 4` dissipation matrix of Remark D.2,

`[[β₂, −λ_X/2, 0, 0], [−λ_X/2, β₁ − λ_Y, −λ_Z/2, −λ_U ν_E/2], [0, −λ_Z/2, β₁, 0],
  [0, −λ_U ν_E/2, 0, β₁ ν_E]]`

at `c_G = 1`. Cauchy–Schwarz gives `ν_E c² = w² / ν_E ≤ ‖𝔼 δU‖²_{L²(ν)}`, and
`|𝔼 V|² ≤ 𝔼|V|²` bounds each squared mean by its energy. If `Q` dominates
`λ (x² + y² + z² + ν_E u²)`, the splits `𝔼|V|² = (𝔼|V|² − |𝔼 V|²) + |𝔼 V|²` give the interior
inequality of Assumption 2.5 with the constants `(min(β₁, λ), min(β₂, λ))`. The form `Q` at
`(β₁, β₂)` less `ε (x² + y² + z² + ν_E u²)` is `Q` at `(β₁ − ε, β₂ − ε)`, so the Schur condition of
Remark D.2 at the shifted diagonal gives the floor `ε`.

The terminal pairing is `𝔼⟨δg_T, δX_T⟩ = 𝔼|δX_T|²`, which is the terminal half with `α = 1`.

## Main statements

* `interiorPairing_correctedFullTuple`, `integral_interiorPairing_correctedFullTuple` — the
  interior pairing, pointwise and in expectation.
* `correctedFullTuple_mono_arith` — the real inequality behind the interior inequality of Assumption
  2.5.
* `diagonalMonotone_correctedFullTuple_of_floor` — the interior inequality of Assumption 2.5 from a
  floor of the `4 × 4` form.
* `quad4_floor_of_schur` — the Schur condition at the shifted diagonal gives a floor.
* `diagonalMonotone_correctedFullTuple_of_schur` — the interior inequality of Assumption 2.5 under
  the shifted Schur condition.
* `terminalMonotone_correctedFullTuple` — the terminal half with `α = 1`.
* `constants_correctedFullTuple` — the constants are admissible.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence APosteriori.WellPosedness.Existence
            APosteriori.CoupledFBSDEJ.Dissipation
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

/-! ### The `4 × 4` form -/

section Form

/-- **The Schur condition at the shifted diagonal gives a floor of the `4 × 4` form.** For
`ε < β₁`, `ε < β₂` and `ν_E > 0`, if the Schur condition of Remark D.2 holds at
`(β₁ − ε, β₂ − ε)`, then the form dominates `ε (x² + y² + z² + ν_E u²)`. -/
theorem quad4_floor_of_schur {β₁ β₂ νE g lX lY lZ lU ε : ℝ} (hε₁ : ε < β₁) (hε₂ : ε < β₂)
    (hνE : 0 < νE) (hschur : lX ^ 2 * g ^ 2 / 4 < (β₂ - ε) * schur2 (β₁ - ε) νE lY lZ lU)
    (x y z u : ℝ) :
    ε * (x ^ 2 + y ^ 2 + z ^ 2 + νE * u ^ 2) ≤ quad4 β₁ β₂ νE g lX lY lZ lU x y z u := by
  have e : quad4 β₁ β₂ νE g lX lY lZ lU x y z u - ε * (x ^ 2 + y ^ 2 + z ^ 2 + νE * u ^ 2)
      = quad4 (β₁ - ε) (β₂ - ε) νE g lX lY lZ lU x y z u := by
    unfold quad4; ring
  have h0 : 0 ≤ quad4 (β₁ - ε) (β₂ - ε) νE g lX lY lZ lU x y z u := by
    by_cases hv : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ u ≠ 0
    · exact (quad4_pos_of_schur (sub_pos.2 hε₁) (sub_pos.2 hε₂) hνE hschur x y z u hv).le
    · push Not at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      unfold quad4
      simp
  linarith

/-- **The real inequality behind the interior inequality of Assumption 2.5 for the full-tuple-law
variant.** If the `4 × 4` form at `c_G = 1` dominates `λ (x² + y² + z² + ν_E u²)`, `ν_E ≥ 0`,
`w² ≤ ν_E U`, `0 ≤ U ≤ C`, and `x² ≤ D`, `y² ≤ A`, `z² ≤ B`, then
`−β₁ (A + B + C) − β₂ D + (λ_X x + λ_Y y + λ_Z z + λ_U w) y
  ≤ −min(β₁, λ) (A + B + C) − min(β₂, λ) D`. -/
theorem correctedFullTuple_mono_arith {β₁ β₂ νE lX lY lZ lU lam x y z w A B Cc D Uu : ℝ}
    (hfloor : ∀ x y z u : ℝ, lam * (x ^ 2 + y ^ 2 + z ^ 2 + νE * u ^ 2)
      ≤ quad4 β₁ β₂ νE 1 lX lY lZ lU x y z u)
    (hνE : 0 ≤ νE) (hw : w ^ 2 ≤ νE * Uu) (hUu0 : 0 ≤ Uu) (hUu : Uu ≤ Cc) (hx : x ^ 2 ≤ D)
    (hy : y ^ 2 ≤ A) (hz : z ^ 2 ≤ B) :
    -β₁ * (A + B + Cc) - β₂ * D + (lX * x + lY * y + lZ * z + lU * w) * y
      ≤ -min β₁ lam * (A + B + Cc) - min β₂ lam * D := by
  obtain ⟨V, hV0, hVU, hcross⟩ : ∃ V : ℝ, 0 ≤ V ∧ V ≤ Uu
      ∧ (lX * x + lY * y + lZ * z + lU * w) * y
        ≤ (β₂ - lam) * x ^ 2 + (β₁ - lam) * (y ^ 2 + z ^ 2 + V) := by
    rcases hνE.eq_or_lt with h0 | hpos
    · have hw0 : w = 0 := by
        rw [← h0, zero_mul] at hw
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm hw (sq_nonneg w))
      refine ⟨0, le_rfl, hUu0, ?_⟩
      have hf := hfloor x y z 0
      rw [← h0] at hf
      unfold quad4 at hf
      rw [hw0]
      nlinarith
    · refine ⟨w ^ 2 / νE, by positivity, (div_le_iff₀ hpos).2 (by linarith), ?_⟩
      have hf := hfloor x y z (w / νE)
      unfold quad4 at hf
      have e1 : νE * (w / νE) ^ 2 = w ^ 2 / νE := by field_simp
      have e2 : lU * νE * y * (w / νE) = lU * w * y := by field_simp
      have e3 : β₁ * νE * (w / νE) ^ 2 = β₁ * (w ^ 2 / νE) := by field_simp
      rw [e1, e2, e3] at hf
      nlinarith
  have m1 : min β₁ lam ≤ β₁ := min_le_left _ _
  have m2 : min β₁ lam ≤ lam := min_le_right _ _
  have m3 : min β₂ lam ≤ β₂ := min_le_left _ _
  have m4 : min β₂ lam ≤ lam := min_le_right _ _
  have p1 := mul_nonneg (sub_nonneg.2 m1)
    (by nlinarith : (0 : ℝ) ≤ (A + B + Cc) - (y ^ 2 + z ^ 2 + V))
  have p2 := mul_nonneg (sub_nonneg.2 m2)
    (by positivity : (0 : ℝ) ≤ y ^ 2 + z ^ 2 + V)
  have p3 := mul_nonneg (sub_nonneg.2 m3) (sub_nonneg.2 hx)
  have p4 := mul_nonneg (sub_nonneg.2 m4) (sq_nonneg x)
  nlinarith

end Form

/-! ### The interior pairing -/

section Interior

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  {β₁ β₂ lX lY lZ lU : ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}

/-- **The interior pairing of the full-tuple-law variant**, pointwise: the dissipation at
`(β₁, β₂)` plus `⟨𝔪(δm), δY⟩`, with `δm = m(μ) − m(μ')` the difference of the means. -/
theorem interiorPairing_correctedFullTuple (t : ℝ) (θ θ' : TupleH ν 1 1 1)
    (μ μ' : P2 (TupleH ν 1 1 1)) :
    interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) t θ θ' μ μ')
      = dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) β₁ β₂
          (diagDiff (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) t θ θ' μ μ')
        + inner ℝ (correctedFullTupleStat ν lX lY lZ lU (tupleMean μ - tupleMean μ'))
            (θ.2.1 - θ'.2.1) := by
  have eb : correctedFullTupleStat ν lX lY lZ lU (tupleMean μ) - β₁ • θ.2.1
      - (correctedFullTupleStat ν lX lY lZ lU (tupleMean μ') - β₁ • θ'.2.1)
      = correctedFullTupleStat ν lX lY lZ lU (tupleMean μ - tupleMean μ')
        - β₁ • (θ.2.1 - θ'.2.1) := by
    rw [map_sub]; module
  have eσ : σ₀ - β₁ • θ.2.2.1 - (σ₀ - β₁ • θ'.2.2.1) = -(β₁ • (θ.2.2.1 - θ'.2.2.1)) := by
    module
  have eh : h₀ - β₁ • θ.2.2.2 - (h₀ - β₁ • θ'.2.2.2) = -(β₁ • (θ.2.2.2 - θ'.2.2.2)) := by
    module
  have ef : β₂ • θ.1 - β₂ • θ'.1 = β₂ • (θ.1 - θ'.1) := (smul_sub _ _ _).symm
  simp only [interiorPairing, dissipation, diagDiff, correctedFullTupleCoeffs,
    GX_one, GZ_one, GU_one, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  rw [eb, eσ, eh, ef]
  generalize correctedFullTupleStat ν lX lY lZ lU (tupleMean μ - tupleMean μ') = s
  generalize θ.1 - θ'.1 = a₁
  generalize θ.2.1 - θ'.2.1 = a₂
  generalize θ.2.2.1 - θ'.2.2.1 = a₃
  generalize θ.2.2.2 - θ'.2.2.2 = a₄
  simp only [inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

variable [MeasurableSpace.CountablyGenerated E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The expected dissipation along two diagonal inputs, split into the channel energies. -/
theorem integral_dissipation_correctedFullTuple {Θ Θ' : Ω → TupleH ν 1 1 1}
    (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) (t a b : ℝ) :
    ∫ ω, dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) a b
        (diagDiff (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) t (Θ ω) (Θ' ω)
          (lawP2 P Θ) (lawP2 P Θ')) ∂P
      = -a * (∫ ω, ‖(Θ ω - Θ' ω).2.1‖ ^ 2 ∂P + ∫ ω, ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2 ∂P
          + ∫ ω, ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2 ∂P)
        - b * ∫ ω, ‖(Θ ω - Θ' ω).1‖ ^ 2 ∂P := by
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have iX := hd.fst.integrable_norm_pow two_ne_zero
  have iY := hd.snd.fst.integrable_norm_pow two_ne_zero
  have iZ := hd.snd.snd.fst.integrable_norm_pow two_ne_zero
  have iU := hd.snd.snd.snd.integrable_norm_pow two_ne_zero
  have i1 : Integrable (fun ω => -a * (‖(Θ ω - Θ' ω).2.1‖ ^ 2 + ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2
      + ‖(Θ ω - Θ' ω).2.2.2‖ ^ 2)) P := ((iY.add iZ).add iU).const_mul _
  have i2 : Integrable (fun ω => b * ‖(Θ ω - Θ' ω).1‖ ^ 2) P := iX.const_mul _
  have iYZ : Integrable (fun ω => ‖(Θ ω - Θ' ω).2.1‖ ^ 2 + ‖(Θ ω - Θ' ω).2.2.1‖ ^ 2) P :=
    iY.add iZ
  simp only [dissipation, diagDiff, GX_one, GZ_one, GU_one, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, ← Prod.fst_sub, ← Prod.snd_sub]
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_add iYZ iU,
    integral_add iY iZ]

/-- **The expected interior pairing of the full-tuple-law variant along the diagonal.** For
square-integrable random tuples `Θ, Θ'` with laws `μ, μ'` and mean difference
`𝔼 δΘ = 𝔼(Θ − Θ')`, the expected pairing is the expected dissipation at `(β₁, β₂)` plus
`⟨𝔪(𝔼 δΘ), 𝔼 δY⟩`. -/
theorem integral_interiorPairing_correctedFullTuple {Θ Θ' : Ω → TupleH ν 1 1 1}
    (hΘ : MemLp Θ 2 P) (hΘ' : MemLp Θ' 2 P) (t : ℝ) :
    ∫ ω, interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) t (Θ ω) (Θ' ω)
          (lawP2 P Θ) (lawP2 P Θ')) ∂P
      = ∫ ω, dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) β₁ β₂
          (diagDiff (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) t (Θ ω) (Θ' ω)
            (lawP2 P Θ) (lawP2 P Θ')) ∂P
        + inner ℝ (correctedFullTupleStat ν lX lY lZ lU (∫ ω, (Θ ω - Θ' ω) ∂P))
            (∫ ω, (Θ ω - Θ' ω) ∂P).2.1 := by
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hdi : Integrable (fun ω => Θ ω - Θ' ω) P := hd.integrable one_le_two
  set M := ∫ ω, (Θ ω - Θ' ω) ∂P with hM
  have hmean : tupleMean (lawP2 P Θ) - tupleMean (lawP2 P Θ') = M := by
    rw [tupleMean_lawP2 hΘ, tupleMean_lawP2 hΘ',
      ← integral_sub (hΘ.integrable one_le_two) (hΘ'.integrable one_le_two)]
  have hY : MemLp (fun ω => (Θ ω - Θ' ω).2.1) 2 P := hd.snd.fst
  have hM2 : ∫ ω, (Θ ω - Θ' ω).2.1 ∂P = M.2.1 := by
    rw [hM, snd_integral hdi, fst_integral hdi.snd]
  have iD : Integrable (fun ω => dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1)
      (GU 1 ν) β₁ β₂ (diagDiff (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) t (Θ ω)
        (Θ' ω) (lawP2 P Θ) (lawP2 P Θ'))) P := by
    have iX := hd.fst.integrable_norm_pow two_ne_zero
    have iY := hd.snd.fst.integrable_norm_pow two_ne_zero
    have iZ := hd.snd.snd.fst.integrable_norm_pow two_ne_zero
    have iU := hd.snd.snd.snd.integrable_norm_pow two_ne_zero
    simp only [dissipation, diagDiff, GX_one, GZ_one, GU_one, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
    exact (((iY.add iZ).add iU).const_mul _).sub (iX.const_mul _)
  have i1 : Integrable (fun ω => inner ℝ (correctedFullTupleStat ν lX lY lZ lU M)
      (Θ ω - Θ' ω).2.1) P := (hY.integrable one_le_two).const_inner _
  have hpt : ∀ ω, interiorPairing (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν)
        (diagDiff (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) t (Θ ω) (Θ' ω)
          (lawP2 P Θ) (lawP2 P Θ'))
      = dissipation (GX (1 : Matrix (Fin 1) (Fin 1) ℝ)) (GZ 1) (GU 1 ν) β₁ β₂
          (diagDiff (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) t (Θ ω) (Θ' ω)
            (lawP2 P Θ) (lawP2 P Θ'))
        + inner ℝ (correctedFullTupleStat ν lX lY lZ lU M) (Θ ω - Θ' ω).2.1 := fun ω => by
    rw [interiorPairing_correctedFullTuple, hmean]
    rfl
  simp_rw [hpt]
  rw [integral_add iD i1, integral_inner (hY.integrable one_le_two), hM2]

/-- **The interior inequality of Assumption 2.5 for the full-tuple-law variant from a floor of the
`4 × 4` form.** If the `4 × 4` dissipation form of Remark D.2 at `c_G = 1` and `ν_E = ν(E)`
dominates `λ (x² + y² + z² + ν_E u²)`, then the interior half of Assumption 2.5 holds with `G = 1`
and the constants `(min(β₁, λ), min(β₂, λ))`. -/
theorem diagonalMonotone_correctedFullTuple_of_floor {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {T lam : ℝ}
    (hfloor : ∀ x y z u : ℝ, lam * (x ^ 2 + y ^ 2 + z ^ 2 + ν.real Set.univ * u ^ 2)
      ≤ quad4 β₁ β₂ (ν.real Set.univ) 1 lX lY lZ lU x y z u) :
    DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) (min β₁ lam) (min β₂ lam)
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) := by
  refine Eventually.of_forall fun t Θ Θ' _ _ hΘ hΘ' => ?_
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hdi : Integrable (fun ω => Θ ω - Θ' ω) P := hd.integrable one_le_two
  rw [integral_interiorPairing_correctedFullTuple hΘ hΘ' t,
    integral_dissipation_correctedFullTuple hΘ hΘ' t,
    integral_dissipation_correctedFullTuple hΘ hΘ' t]
  set M := ∫ ω, (Θ ω - Θ' ω) ∂P with hM
  have hM1 : ∫ ω, (Θ ω - Θ' ω).1 ∂P = M.1 := (fst_integral hdi).symm
  have hM2 : ∫ ω, (Θ ω - Θ' ω).2.1 ∂P = M.2.1 := by
    rw [hM, snd_integral hdi, fst_integral hdi.snd]
  have hM3 : ∫ ω, (Θ ω - Θ' ω).2.2.1 ∂P = M.2.2.1 := by
    rw [hM, snd_integral hdi, snd_integral hdi.snd, fst_integral hdi.snd.snd]
  have hM4 : ∫ ω, (Θ ω - Θ' ω).2.2.2 ∂P = M.2.2.2 := by
    rw [hM, snd_integral hdi, snd_integral hdi.snd, snd_integral hdi.snd.snd]
  -- each squared mean is at most the channel energy
  have hX := sq_norm_integral_le hd.fst
  have hY := sq_norm_integral_le hd.snd.fst
  have hZ := sq_norm_integral_le hd.snd.snd.fst
  have hU := sq_norm_integral_le hd.snd.snd.snd
  rw [hM1] at hX
  rw [hM2] at hY
  rw [hM3] at hZ
  rw [hM4] at hU
  -- the scalars of the mean
  have hw : ‖∫ e, M.2.2.2 e ∂ν‖ ^ 2 ≤ ν.real Set.univ * ‖M.2.2.2‖ ^ 2 := by
    have h := norm_integral_Lp_le ν M.2.2.2
    calc ‖∫ e, M.2.2.2 e ∂ν‖ ^ 2 ≤ (√(ν.real Set.univ) * ‖M.2.2.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ν.real Set.univ * ‖M.2.2.2‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  have hzn : ‖M.2.2.1‖ = ‖matOneEquiv M.2.2.1‖ := (LinearIsometryEquiv.norm_map _ _).symm
  rw [norm_sq_fin_one] at hX hY hw
  rw [hzn, norm_sq_fin_one] at hZ
  have hinner : inner ℝ (correctedFullTupleStat ν lX lY lZ lU M) M.2.1
      = (lX * M.1 0 + lY * M.2.1 0 + lZ * matOneEquiv M.2.2.1 0
          + lU * (∫ e, M.2.2.2 e ∂ν) 0) * M.2.1 0 := by
    rw [correctedFullTupleStat_apply, inner_fin_one]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hinner]
  exact correctedFullTuple_mono_arith hfloor measureReal_nonneg hw (sq_nonneg _) hU hX hY hZ

/-- **The interior inequality of Assumption 2.5 for the full-tuple-law variant under the Schur
condition at the shifted diagonal.** For `0 < ε < β₁`, `ε < β₂` and `ν(E) > 0`, if
`λ_X² / 4 < (β₂ − ε) ((β₁ − ε − λ_Y) − (λ_Z² + λ_U² ν(E)) / (4 (β₁ − ε)))`, then the interior half
of Assumption 2.5 holds with `G = 1` and `β₁' = β₂' = ε`. -/
theorem diagonalMonotone_correctedFullTuple_of_schur {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {T ε : ℝ} (hε₁ : ε < β₁) (hε₂ : ε < β₂) (hνE : 0 < ν.real Set.univ)
    (hschur : lX ^ 2 * 1 ^ 2 / 4 < (β₂ - ε) * schur2 (β₁ - ε) (ν.real Set.univ) lY lZ lU) :
    DiagonalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) ε ε
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) := by
  have h := diagonalMonotone_correctedFullTuple_of_floor (ℱ := ℱ) (P := P) (T := T)
    (σ₀ := σ₀) (h₀ := h₀) (quad4_floor_of_schur hε₁ hε₂ hνE hschur)
  rwa [min_eq_right hε₁.le, min_eq_right hε₂.le] at h

end Interior

/-! ### The terminal half and the constants -/

section Terminal

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  {β₁ β₂ lX lY lZ lU : ℝ} {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)}
  {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Assumption 2.5, terminal, for the full-tuple-law variant**, with `G = 1` and `α = 1`:
`𝔼⟨δg_T, δX_T⟩ = 𝔼|δX_T|²`. -/
theorem terminalMonotone_correctedFullTuple {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} :
    TerminalMonotone ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀).g := by
  intro ξ ξ' _ _ _ _
  simp only [correctedFullTupleCoeffs, GX_one, ContinuousLinearMap.id_apply, one_mul,
    real_inner_self_eq_norm_sq, le_refl]

/-- **The constants of the full-tuple-law variant are admissible**: with `β₁ > 0`, `β₂ ≥ 0` and
a positive floor `λ`, the pattern `(1, min(β₁, λ), min(β₂, λ))` meets the conditions of
Assumption 2.5 at `n = m = 1`. -/
theorem constants_correctedFullTuple {lam : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hlam : 0 < lam) :
    Constants 1 1 1 (min β₁ lam) (min β₂ lam) where
  α_nonneg := zero_le_one
  β₁_nonneg := (lt_min hβ₁ hlam).le
  β₂_nonneg := le_min hβ₂ hlam.le
  terminal_or_backward := by have := lt_min hβ₁ hlam; linarith
  backward_or_forward := by have := lt_min hβ₁ hlam; have := le_min hβ₂ hlam.le; linarith
  rank_lt h := absurd h (lt_irrefl 1)
  rank_gt h := absurd h (lt_irrefl 1)

end Terminal

end APosteriori
