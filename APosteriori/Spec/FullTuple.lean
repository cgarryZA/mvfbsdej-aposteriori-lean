/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.BenchmarkFullTupleMonotone
import APosteriori.BenchmarkContRate

/-!
# The full-tuple-law variant under the printed assumptions of the a-posteriori paper

The full-tuple-law variant of §6.1.2, with the coefficients written out: `n = m = d = 1`,
`G = 1`, over a finite Lévy measure `ν` on a countably generated mark space,

`b = 𝔪(μ) − β₁ y`, `σ = σ₀ − β₁ z`, `h = h₀ − β₁ u`, `f = β₂ x`, `g(x, ρ) = x`,
`𝔪(μ) = λ_X m_X(μ) + λ_Y m_Y(μ) + λ_Z m_Z(μ) + λ_U ∫_E m_U(μ) dν`.

With `L_μ = |λ_X| + |λ_Y| + |λ_Z| + |λ_U| ν(E)^{1/2}` and `L = max(|β₁| + |β₂| + L_μ, 1)`, for a
horizon `T > 0`, `β₁ > 0`, `β₂ ≥ 0`, and a floor `λ > 0` of the `4 × 4` dissipation form of
Remark D.2 at `c_G = 1` and `ν_E = ν(E)`, the variant satisfies, over any filtered probability
space and for any initial datum in `L²(Ω, ℱ₀; ℝ)`:

* the joint Borel measurability of §2.2 and Assumption 2.2;
* Assumption 2.3 with `L`;
* Assumption 2.4: `G = 1` has full rank and `c_G = s_min(G)⁻² = 1`;
* Assumption 2.5 with `G = 1`, `α = 1` and the constants `min(β₁, λ), min(β₂, λ)`;
* Convention 3.1 on every grid with the same `G`, `L` and constants;
* Assumption 5.4, with `ω ≡ 0`;
* Assumption C.1 with `L_μ`: the law enters only the drift, through `𝔪`, and
  `|𝔪(μ) − 𝔪(ϱ)| ≤ L_μ W₂(μ, ϱ)`.

At the values of §6.1.2 `β₁ = β₂ = ν(E) = 1`, `(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`
the floor is `0.84`, so Assumption 2.5 holds with `α = 1` and `β₁ = β₂ = 0.84`, for every diffusion
floor and jump floor. On the single-mark space `E = {∗}` with `ν = δ_∗` and
`σ₀ = h₀ = 0.5`, `T = 1`, all of the above hold together.

## Main statements

* `offDiagonalLawLipschitz_correctedFullTuple`,
  `terminalOffDiagonalLawLipschitz_correctedFullTuple`, `assumptionC1_correctedFullTuple` —
  Assumption C.1 with `L_μ`.
* `jointBorel_correctedFullTuple` — the joint Borel measurability of §2.2.
* `correctedFullTuple_assumptionsB` — the printed assumptions hold together from a floor of the
  `4 × 4` form.
* `correctedFullTuple_assumptionsB_table6` — the same at the values of §6.1.2, with the floor
  `0.84`.
* `correctedFullTuple_assumptionsB_singleMark` — the same on the single-mark space with
  `σ₀ = h₀ = 0.5` and `T = 1`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law Matrix APosteriori.CoupledFBSDEJ.Dissipation

namespace APosteriori.Spec
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
        APosteriori.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
  [MeasurableSpace.CountablyGenerated E] {β₁ β₂ lX lY lZ lU : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)} {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν}

/-! ### Assumption C.1 -/

/-- **Assumption C.1, interior, for the full-tuple-law variant**, with
`L_μ = |λ_X| + |λ_Y| + |λ_Z| + |λ_U| ν(E)^{1/2}`: the diffusion, jump and driver coefficients do
not depend on the law, and `|b(θ, μ) − b(θ, ϱ)| = |𝔪(μ) − 𝔪(ϱ)| ≤ L_μ W₂(μ, ϱ)`. -/
theorem offDiagonalLawLipschitz_correctedFullTuple (T : ℝ) :
    OffDiagonalLawLipschitz (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) T
      (correctedFullTupleLawLip ν lX lY lZ lU) where
  b t _ θ μ ϱ := by
    have e : correctedFullTupleStat ν lX lY lZ lU (tupleMean μ) - β₁ • θ.2.1
        - (correctedFullTupleStat ν lX lY lZ lU (tupleMean ϱ) - β₁ • θ.2.1)
        = correctedFullTupleStat ν lX lY lZ lU (tupleMean μ)
          - correctedFullTupleStat ν lX lY lZ lU (tupleMean ϱ) := by
      abel
    simp only [correctedFullTupleCoeffs]
    rw [e]
    exact norm_correctedFullTupleStat_tupleMean_sub_le μ ϱ
  σ t _ θ μ ϱ := by
    simp only [correctedFullTupleCoeffs, sub_self, norm_zero]
    exact mul_nonneg correctedFullTupleLawLip_nonneg (w2H_nonneg _ _)
  h t _ θ μ ϱ := by
    simp only [correctedFullTupleCoeffs, sub_self, norm_zero]
    exact mul_nonneg correctedFullTupleLawLip_nonneg (w2H_nonneg _ _)
  f t _ θ μ ϱ := by
    simp only [correctedFullTupleCoeffs, sub_self, norm_zero]
    exact mul_nonneg correctedFullTupleLawLip_nonneg (w2H_nonneg _ _)

omit [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
/-- **Assumption C.1, terminal, for the full-tuple-law variant**, with any `L_μ ≥ 0`: the
terminal function `g(x, ρ) = x` does not depend on the law. -/
theorem terminalOffDiagonalLawLipschitz_correctedFullTuple [IsFiniteMeasure ν] {Lμ : ℝ}
    (hLμ : 0 ≤ Lμ) :
    TerminalOffDiagonalLawLipschitz (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀).g Lμ :=
  fun x ρ ρ' => by
    simp only [correctedFullTupleCoeffs, sub_self, norm_zero]
    exact mul_nonneg hLμ (w2P_nonneg _ _)

/-- **Assumption C.1 for the full-tuple-law variant**, with
`L_μ = |λ_X| + |λ_Y| + |λ_Z| + |λ_U| ν(E)^{1/2}`. -/
theorem assumptionC1_correctedFullTuple (T : ℝ) :
    AssumptionC1 T (correctedFullTupleLawLip ν lX lY lZ lU)
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
  ⟨offDiagonalLawLipschitz_correctedFullTuple T,
    terminalOffDiagonalLawLipschitz_correctedFullTuple correctedFullTupleLawLip_nonneg⟩

/-! ### The printed assumptions together -/

/-- **The joint Borel measurability of §2.2 for the full-tuple-law variant**: the interior
coefficients are continuous on `[0, T] × H × P₂(H)`, and `g(x, ρ) = x` is continuous on `ℝ × P₂(ℝ)`.
-/
theorem jointBorel_correctedFullTuple (T : ℝ) :
    JointBorel T (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
  jointBorel_iff.mpr ⟨APosteriori.coeffBorelW2_correctedFullTuple T,
    continuous_fst.borel_measurable⟩

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ}

/-- **The full-tuple-law variant satisfies the printed assumptions of the a-posteriori paper
together, with one set of data.** Over any filtered probability space, for a horizon `T > 0`, an
initial datum `ξ₀ ∈ L²(Ω, ℱ₀; ℝ)`, `β₁ > 0`, `β₂ ≥ 0`, and a floor `λ > 0` of the `4 × 4`
dissipation form of Remark D.2 at `c_G = 1` and `ν_E = ν(E)`,
`λ (x² + y² + z² + ν_E u²) ≤ Q(x, y, z, u)`, with `L = max(|β₁| + |β₂| + L_μ, 1)`: the joint Borel
measurability of §2.2, Assumption 2.2, Assumption 2.3 with `L`, Assumption 2.4 (`G = 1` of full
rank, `c_G = 1`), Assumption 2.5 with `G = 1`, `α = 1` and `min(β₁, λ), min(β₂, λ)`, Convention 3.1
on every grid with `G = 1`, `L` and `min(β₁, λ), min(β₂, λ)`, Assumption 5.4, and Assumption C.1
with `L_μ`. -/
theorem correctedFullTuple_assumptionsB (hT : 0 < T) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) {lam : ℝ}
    (hlam : 0 < lam)
    (hfloor : ∀ x y z u : ℝ, lam * (x ^ 2 + y ^ 2 + z ^ 2 + ν.real Set.univ * u ^ 2)
      ≤ quad4 β₁ β₂ (ν.real Set.univ) 1 lX lY lZ lU x y z u)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} (hξm : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ : MemLp ξ₀ 2 P) :
    JointBorel T (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀)
      ∧ Assumption22 ℱ P T (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) ξ₀
      ∧ Assumption23 ℱ P T (correctedFullTupleLip ν β₁ β₂ lX lY lZ lU)
          (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀)
      ∧ ((1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
          ∧ sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (min β₁ lam) (min β₂ lam)
          (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀)
      ∧ (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (correctedFullTupleLip ν β₁ β₂ lX lY lZ lU) (min β₁ lam) (min β₂ lam)
          (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀))
      ∧ CoeffTimeRegular T (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀)
      ∧ AssumptionC1 T (correctedFullTupleLawLip ν lX lY lZ lU)
          (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) := by
  have hJ := jointBorel_correctedFullTuple (ν := ν) (β₁ := β₁) (β₂ := β₂) (lX := lX) (lY := lY)
    (lZ := lZ) (lU := lU) (σ₀ := σ₀) (h₀ := h₀) T
  have h23 : Assumption23 ℱ P T (correctedFullTupleLip ν β₁ β₂ lX lY lZ lU)
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
    assumption23_iff.mpr ⟨zero_le_one.trans (le_max_right _ _),
      APosteriori.diagonalLipschitzH_correctedFullTuple (le_max_left _ _),
      APosteriori.terminalLipschitz_correctedFullTuple (le_max_right _ _)⟩
  have hconst := APosteriori.constants_correctedFullTuple hβ₁ hβ₂ hlam
  have hM := APosteriori.diagonalMonotone_correctedFullTuple_of_floor (ℱ := ℱ) (P := P) (T := T)
    (σ₀ := σ₀) (h₀ := h₀) hfloor
  have hMT := APosteriori.terminalMonotone_correctedFullTuple (ℱ := ℱ) (P := P) (T := T)
    (ν := ν) (β₁ := β₁) (β₂ := β₂) (lX := lX) (lY := lY) (lZ := lZ) (lU := lU) (σ₀ := σ₀)
    (h₀ := h₀)
  have h25 := Assumption25.of_monotone hJ h23 hconst hM hMT
  have hreg := APosteriori.coeffTimeRegular_correctedFullTuple (ν := ν) (β₁ := β₁) (β₂ := β₂)
    (lX := lX) (lY := lY) (lZ := lZ) (lU := lU) (σ₀ := σ₀) (h₀ := h₀) T
  exact ⟨hJ, ⟨hξm, hξ, originValues_iff_coeffOrigin.mpr
      (APosteriori.coeffOrigin_correctedFullTuple T)⟩, h23,
          ⟨MVFBSDEJ.WellPosedness.System.rank_one_eq_min, sMin_one⟩, h25,
    convention31_of_assumptions hT hJ h23 h25 hreg, hreg, assumptionC1_correctedFullTuple T⟩

/-- **The full-tuple-law variant at the values of §6.1.2** `β₁ = β₂ = ν(E) = 1`,
`(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)` satisfies the conclusions of
`correctedFullTuple_assumptionsB` with the floor `0.84`: Assumption 2.5 holds with `G = 1`,
`α = 1` and `β₁ = β₂ = 0.84`, for every diffusion floor, jump floor, horizon `T > 0` and initial
datum in `L²(Ω, ℱ₀; ℝ)`. -/
theorem correctedFullTuple_assumptionsB_table6 (hT : 0 < T) (hνE : ν.real Set.univ = 1)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)} (hξm : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ : MemLp ξ₀ 2 P) :
    let C := correctedFullTupleCoeffs ν 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50) σ₀ h₀
    let L := correctedFullTupleLip ν 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50)
    JointBorel T C ∧ Assumption22 ℱ P T C ξ₀ ∧ Assumption23 ℱ P T L C
      ∧ ((1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
          ∧ sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1)
      ∧ Assumption25 ℱ P T (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (21 / 25) (21 / 25) C
      ∧ (∀ N, Convention31 ℱ P T N (1 : Matrix (Fin 1) (Fin 1) ℝ) L (21 / 25) (21 / 25) C)
      ∧ CoeffTimeRegular T C
      ∧ AssumptionC1 T (correctedFullTupleLawLip ν (3 / 20) (1 / 10) (2 / 25) (3 / 50)) C := by
  have h := correctedFullTuple_assumptionsB (ℱ := ℱ) (P := P) (T := T) (ν := ν) (σ₀ := σ₀)
    (h₀ := h₀) (β₁ := 1) (β₂ := 1) (lX := 3 / 20) (lY := 1 / 10) (lZ := 2 / 25) (lU := 3 / 50)
    hT one_pos zero_le_one (lam := 21 / 25) (by norm_num)
    (fun x y z u => by rw [hνE, one_mul]; exact quad4_table6_floor x y z u) hξm hξ
  rwa [min_eq_right (by norm_num : (21 / 25 : ℝ) ≤ 1)] at h

omit [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The instance of §6.1.2 on the single-mark space**: for `E = {∗}`, `ν = δ_∗` (so
`ν(E) = 1`), `σ₀ = 0.5`, `h₀ = 0.5` (the constant function), `T = 1` and every initial datum in
`L²(Ω, ℱ₀; ℝ)`, the full-tuple-law variant at `β₁ = β₂ = 1`,
`(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)` satisfies the conclusions of
`correctedFullTuple_assumptionsB_table6`. -/
theorem correctedFullTuple_assumptionsB_singleMark {ξ₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (hξm : StronglyMeasurable[ℱ 0] ξ₀) (hξ : MemLp ξ₀ 2 P) :
    let ν₁ : Measure Unit := Measure.dirac ()
    let C := correctedFullTupleCoeffs ν₁ 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50)
      (EuclideanSpace.single (0, 0) (1 / 2)) (Lp.const 2 ν₁ (EuclideanSpace.single 0 (1 / 2)))
    let L := correctedFullTupleLip ν₁ 1 1 (3 / 20) (1 / 10) (2 / 25) (3 / 50)
    JointBorel 1 C ∧ Assumption22 ℱ P 1 C ξ₀ ∧ Assumption23 ℱ P 1 L C
      ∧ ((1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1
          ∧ sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1)
      ∧ Assumption25 ℱ P 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (21 / 25) (21 / 25) C
      ∧ (∀ N, Convention31 ℱ P 1 N (1 : Matrix (Fin 1) (Fin 1) ℝ) L (21 / 25) (21 / 25) C)
      ∧ CoeffTimeRegular 1 C
      ∧ AssumptionC1 1 (correctedFullTupleLawLip ν₁ (3 / 20) (1 / 10) (2 / 25) (3 / 50)) C :=
  correctedFullTuple_assumptionsB_table6 one_pos (by simp [measureReal_def]) hξm hξ

end APosteriori.Spec
