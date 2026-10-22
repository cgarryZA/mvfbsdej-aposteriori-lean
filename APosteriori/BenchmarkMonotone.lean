/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Benchmark
import APosteriori.Preamble
import APosteriori.CoupledFBSDEJ.Dissipation

/-!
# Assumption 2.5 for the linear benchmark (Remark D.2)

For the benchmark `b = ā G⁺G 𝔼X − β₁ Gᵀ Y`, `σ = σ₀ − β₁ Gᵀ Z`, `h = h₀ − β₁ Gᵀ U`,
`f = β₂ G X + c̄ G 𝔼X`, `g = G X + Ḡ G 𝔼X`, the interior pairing of the interior inequality of
Assumption 2.5 at two points and two laws is, with `δm = m_X(μ) − m_X(μ')` the difference of the
state means,

`⟨δb, Gᵀ δY⟩ + ⟨δσ, Gᵀ δZ⟩_F − ⟨δf, G δX⟩ + ⟨δh, Gᵀ δU⟩_{L²(ν)}
  = −β₁ (|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²) − β₂ |G δX|² + ā ⟨G⁺G δm, Gᵀ δY⟩ − c̄ ⟨G δm, G δX⟩`.

Along two diagonal inputs the mean difference is `x̄ = 𝔼 δX`; with `ȳ = 𝔼 δY` the expectation is

`−β₁ 𝔼[|Gᵀ δY|² + |Gᵀ δZ|²_F + ‖Gᵀ δU‖²] − β₂ 𝔼|G δX|² + ā ⟨G⁺G x̄, Gᵀ ȳ⟩ − c̄ |G x̄|²`.

The backward mean term `−c̄ |G x̄|²` is sign-definite, and the only indefinite term is the forward
cross-term `ā ⟨G⁺G x̄, Gᵀ ȳ⟩`. With `|G⁺G x̄| ≤ g |G x̄|`, `g = √c_G`, it is at most `|ā| g a c`
for `a = |G x̄|`, `c = |Gᵀ ȳ|`. If the `2 × 2` dissipation form `(β₂ + c̄) a² − ā g a c + β₁ c²`
dominates `λ (a² + c²)`, the split
`𝔼|G δX|² = (𝔼|G δX|² − a²) + a²`, `𝔼|Gᵀ δY|² = (𝔼|Gᵀ δY|² − c²) + c²`, with both variances
nonnegative, gives the interior inequality of Assumption 2.5 with the constants
`(min(β₁, λ), min(β₂, λ))`. By the determinant condition `ā² c_G / 4 < (β₂ + c̄) β₁` with `β₁ > 0`
the form dominates `λ = ((β₂ + c̄) β₁ − ā² c_G / 4) / (β₂ + c̄ + β₁) > 0`, since the form of the
shifted matrix has discriminant `−4 ((β₂ + c̄) β₁ − ā² c_G / 4)² / (β₂ + c̄ + β₁)² ≤ 0`.

The terminal pairing is `𝔼⟨δg_T, G δX_T⟩ = 𝔼|G δX_T|² + Ḡ |G 𝔼 δX_T|²`, so the terminal half
holds with `α = 1` when `Ḡ ≥ 0`. With `β₁ > 0`, `β₂ ≥ 0`, and `β₂ > 0` when `m > n`, the
constants `(1, min(β₁, λ), min(β₂, λ))` are admissible in every rank regime.

## Main definitions

* `detFloor` — the floor `((β₂ + c̄) β₁ − ā² g² / 4) / (β₂ + c̄ + β₁)` of the dissipation form.
* `benchFloor` — `detFloor` at `g = s_min(G)⁻¹`.

## Main statements

* `sq_norm_integral_le` — `|𝔼 V|² ≤ 𝔼|V|²`.
* `interiorPairing_bench`, `integral_interiorPairing_bench` — the interior pairing.
* `diagonalMonotone_bench_of_floor` — the interior inequality of Assumption 2.5 from a floor of the
  dissipation form.
* `quad2_floor_of_det`, `detFloor_pos` — the determinant condition gives a positive floor.
* `diagonalMonotone_bench` — the interior inequality of Assumption 2.5 for `G` of full rank under
  the determinant condition.
* `integral_inner_bench_g`, `terminalMonotone_bench` — the terminal half with `α = 1`.
* `constants_bench` — the constants are admissible.
* `assumption25_bench` — Remark D.2: Assumption 2.5 holds for the benchmark.
-/

open MeasureTheory Filter ProbabilityTheory MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence APosteriori.WellPosedness.Existence
            MVFBSDEJ.WellPosedness.Enlarged APosteriori.CoupledFBSDEJ.Dissipation
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

/-! ### `|𝔼 V|² ≤ 𝔼|V|²` -/

section Jensen

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **`|𝔼 V|² ≤ 𝔼|V|²`** for a square-integrable `V` with values in a real Hilbert space: the
difference is `𝔼|V − 𝔼 V|² ≥ 0`. -/
theorem sq_norm_integral_le {V : Ω → H} (hV : MemLp V 2 P) :
    ‖∫ ω, V ω ∂P‖ ^ 2 ≤ ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  set c := ∫ ω, V ω ∂P
  have hi : Integrable V P := hV.integrable one_le_two
  have hsq : Integrable (fun ω => ‖V ω‖ ^ 2) P := hV.integrable_norm_pow two_ne_zero
  have hin : Integrable (fun ω => inner ℝ c (V ω)) P := hi.const_inner c
  have h0 : 0 ≤ ∫ ω, ‖V ω - c‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∀ ω, ‖V ω - c‖ ^ 2 = ‖V ω‖ ^ 2 - 2 * inner ℝ c (V ω) + ‖c‖ ^ 2 := fun ω => by
    rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [hexp] at h0
  have h1 : Integrable (fun ω => ‖V ω‖ ^ 2 - 2 * inner ℝ c (V ω)) P := hsq.sub (hin.const_mul 2)
  rw [integral_add h1 (integrable_const _), integral_sub hsq (hin.const_mul 2),
    integral_const_mul, integral_inner hi, real_inner_self_eq_norm_sq, integral_const,
    probReal_univ, one_smul] at h0
  linarith

end Jensen

/-! ### The interior pairing -/

section Interior

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}

/-- **The interior pairing of the benchmark**, pointwise: the dissipation at `(β₁, β₂)` plus the
mean-field terms `ā ⟨G⁺G δm, Gᵀ δY⟩ − c̄ ⟨G δm, G δX⟩`, with `δm = m_X(μ) − m_X(μ')`. -/
theorem interiorPairing_bench (t : ℝ) (θ θ' : TupleH ν n m d) (μ μ' : P2 (TupleH ν n m d)) :
    interiorPairing (GX G) (GZ G) (GU G ν)
        (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t θ θ' μ μ')
      = dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
          (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t θ θ' μ μ')
        + abar * inner ℝ (kerPerpProj G ((tupleMean μ).1 - (tupleMean μ').1))
            (ContinuousLinearMap.adjoint (GX G) (θ.2.1 - θ'.2.1))
        - cbar * inner ℝ (GX G ((tupleMean μ).1 - (tupleMean μ').1)) (GX G (θ.1 - θ'.1)) := by
  simp only [interiorPairing, dissipation, diagDiff, benchCoeffs]
  generalize ContinuousLinearMap.adjoint (GX G) = A
  generalize ContinuousLinearMap.adjoint (GZ (d := d) G) = Az
  generalize ContinuousLinearMap.adjoint (GU G ν) = Au
  have eb : abar • kerPerpProj G (tupleMean μ).1 - β₁ • A θ.2.1
      - (abar • kerPerpProj G (tupleMean μ').1 - β₁ • A θ'.2.1)
      = abar • kerPerpProj G ((tupleMean μ).1 - (tupleMean μ').1)
        - β₁ • A (θ.2.1 - θ'.2.1) := by
    rw [map_sub, map_sub]; module
  have eσ : σ₀ - β₁ • Az θ.2.2.1 - (σ₀ - β₁ • Az θ'.2.2.1) = -(β₁ • Az (θ.2.2.1 - θ'.2.2.1)) := by
    rw [map_sub]; module
  have eh : h₀ - β₁ • Au θ.2.2.2 - (h₀ - β₁ • Au θ'.2.2.2) = -(β₁ • Au (θ.2.2.2 - θ'.2.2.2)) := by
    rw [map_sub]; module
  have ef : β₂ • GX G θ.1 + cbar • GX G (tupleMean μ).1
        - (β₂ • GX G θ'.1 + cbar • GX G (tupleMean μ').1)
      = β₂ • GX G (θ.1 - θ'.1) + cbar • GX G ((tupleMean μ).1 - (tupleMean μ').1) := by
    rw [map_sub, map_sub]; module
  rw [eb, eσ, eh, ef]
  generalize (tupleMean μ).1 - (tupleMean μ').1 = δm
  simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [IsProbabilityMeasure P] in
/-- The squared norm of a continuous linear image of a square-integrable map is integrable. -/
theorem integrable_norm_clm_sq {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →L[ℝ] F') {V : Ω → F} (hV : MemLp V 2 P) :
    Integrable (fun ω => ‖L (V ω)‖ ^ 2) P :=
  (L.comp_memLp' hV).integrable_norm_pow two_ne_zero

/-- **The expected interior pairing of the benchmark along the diagonal.** For square-integrable
random tuples `Θ, Θ'` with laws `μ, μ'` and mean difference `𝔼 δΘ = 𝔼(Θ − Θ')`, the expected
pairing is the expected dissipation at `(β₁, β₂)` plus
`ā ⟨G⁺G 𝔼 δX, Gᵀ 𝔼 δY⟩ − c̄ |G 𝔼 δX|²`. -/
theorem integral_interiorPairing_bench {Θ Θ' : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P)
    (hΘ' : MemLp Θ' 2 P) (t : ℝ) :
    ∫ ω, interiorPairing (GX G) (GZ G) (GU G ν)
        (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
          (lawP2 P Θ')) ∂P
      = ∫ ω, dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
          (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
            (lawP2 P Θ')) ∂P
        + abar * inner ℝ (kerPerpProj G (∫ ω, (Θ ω - Θ' ω) ∂P).1)
            (ContinuousLinearMap.adjoint (GX G) (∫ ω, (Θ ω - Θ' ω) ∂P).2.1)
        - cbar * ‖GX G (∫ ω, (Θ ω - Θ' ω) ∂P).1‖ ^ 2 := by
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hdi : Integrable (fun ω => Θ ω - Θ' ω) P := hd.integrable one_le_two
  set M := ∫ ω, (Θ ω - Θ' ω) ∂P with hM
  have hmean : (tupleMean (lawP2 P Θ)).1 - (tupleMean (lawP2 P Θ')).1 = M.1 := by
    rw [tupleMean_lawP2 hΘ, tupleMean_lawP2 hΘ', ← Prod.fst_sub,
      ← integral_sub (hΘ.integrable one_le_two) (hΘ'.integrable one_le_two)]
  have hX : MemLp (fun ω => (Θ ω - Θ' ω).1) 2 P := hd.fst
  have hY : MemLp (fun ω => (Θ ω - Θ' ω).2.1) 2 P := hd.snd.fst
  have hZ : MemLp (fun ω => (Θ ω - Θ' ω).2.2.1) 2 P := hd.snd.snd.fst
  have hU : MemLp (fun ω => (Θ ω - Θ' ω).2.2.2) 2 P := hd.snd.snd.snd
  have hM1 : ∫ ω, (Θ ω - Θ' ω).1 ∂P = M.1 := (fst_integral hdi).symm
  have hM2 : ∫ ω, (Θ ω - Θ' ω).2.1 ∂P = M.2.1 := by
    rw [hM, snd_integral hdi, fst_integral hdi.snd]
  have iD : Integrable (fun ω => dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
      (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
        (lawP2 P Θ'))) P := by
    simp only [dissipation, diagDiff]
    have hYZU : Integrable (fun ω => ‖ContinuousLinearMap.adjoint (GX G) (Θ ω - Θ' ω).2.1‖ ^ 2
        + ‖ContinuousLinearMap.adjoint (GZ G) (Θ ω - Θ' ω).2.2.1‖ ^ 2
        + ‖ContinuousLinearMap.adjoint (GU G ν) (Θ ω - Θ' ω).2.2.2‖ ^ 2) P :=
      ((integrable_norm_clm_sq _ hY).add (integrable_norm_clm_sq _ hZ)).add
        (integrable_norm_clm_sq _ hU)
    exact (hYZU.const_mul _).sub ((integrable_norm_clm_sq _ hX).const_mul _)
  have hAY : Integrable (fun ω => ContinuousLinearMap.adjoint (GX G) (Θ ω - Θ' ω).2.1) P :=
    ((ContinuousLinearMap.adjoint (GX G)).comp_memLp' hY).integrable one_le_two
  have hGX : Integrable (fun ω => GX G (Θ ω - Θ' ω).1) P :=
    ((GX G).comp_memLp' hX).integrable one_le_two
  have i1 : Integrable (fun ω => abar * inner ℝ (kerPerpProj G M.1)
      (ContinuousLinearMap.adjoint (GX G) (Θ ω - Θ' ω).2.1)) P :=
    (hAY.const_inner _).const_mul _
  have i2 : Integrable (fun ω => cbar * inner ℝ (GX G M.1) (GX G (Θ ω - Θ' ω).1)) P :=
    (hGX.const_inner _).const_mul _
  have hpt : ∀ ω, interiorPairing (GX G) (GZ G) (GU G ν)
        (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
          (lawP2 P Θ'))
      = dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
          (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
            (lawP2 P Θ'))
        + abar * inner ℝ (kerPerpProj G M.1)
            (ContinuousLinearMap.adjoint (GX G) (Θ ω - Θ' ω).2.1)
        - cbar * inner ℝ (GX G M.1) (GX G (Θ ω - Θ' ω).1) := fun ω => by
    rw [interiorPairing_bench, hmean]
    rfl
  simp_rw [hpt]
  have i12 : Integrable (fun ω => dissipation (GX G) (GZ G) (GU G ν) β₁ β₂
      (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
        (lawP2 P Θ')) + abar * inner ℝ (kerPerpProj G M.1)
          (ContinuousLinearMap.adjoint (GX G) (Θ ω - Θ' ω).2.1)) P := iD.add i1
  rw [integral_sub i12 i2, integral_add iD i1, integral_const_mul, integral_const_mul,
    integral_inner hAY, integral_inner hGX,
    (ContinuousLinearMap.adjoint (GX G)).integral_comp_comm (hY.integrable one_le_two),
    (GX G).integral_comp_comm (hX.integrable one_le_two), hM1, hM2, real_inner_self_eq_norm_sq]

/-! ### Monotonicity from a floor of the dissipation form -/

/-- The expected dissipation along two diagonal inputs, split into the backward and forward
energies. -/
theorem integral_dissipation_bench {Θ Θ' : Ω → TupleH ν n m d} (hΘ : MemLp Θ 2 P)
    (hΘ' : MemLp Θ' 2 P) (t a b : ℝ) :
    ∫ ω, dissipation (GX G) (GZ G) (GU G ν) a b
        (diagDiff (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) t (Θ ω) (Θ' ω) (lawP2 P Θ)
          (lawP2 P Θ')) ∂P
      = -a * ∫ ω, (‖ContinuousLinearMap.adjoint (GX G) (Θ ω - Θ' ω).2.1‖ ^ 2
          + ‖ContinuousLinearMap.adjoint (GZ G) (Θ ω - Θ' ω).2.2.1‖ ^ 2
          + ‖ContinuousLinearMap.adjoint (GU G ν) (Θ ω - Θ' ω).2.2.2‖ ^ 2) ∂P
        - b * ∫ ω, ‖GX G (Θ ω - Θ' ω).1‖ ^ 2 ∂P := by
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hX : MemLp (fun ω => (Θ ω - Θ' ω).1) 2 P := hd.fst
  have hY : MemLp (fun ω => (Θ ω - Θ' ω).2.1) 2 P := hd.snd.fst
  have hZ : MemLp (fun ω => (Θ ω - Θ' ω).2.2.1) 2 P := hd.snd.snd.fst
  have hU : MemLp (fun ω => (Θ ω - Θ' ω).2.2.2) 2 P := hd.snd.snd.snd
  simp only [dissipation, diagDiff, ← Prod.fst_sub, ← Prod.snd_sub]
  have hYZU : Integrable (fun ω => ‖ContinuousLinearMap.adjoint (GX G) (Θ ω - Θ' ω).2.1‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (GZ G) (Θ ω - Θ' ω).2.2.1‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (GU G ν) (Θ ω - Θ' ω).2.2.2‖ ^ 2) P :=
    ((integrable_norm_clm_sq _ hY).add (integrable_norm_clm_sq _ hZ)).add
      (integrable_norm_clm_sq _ hU)
  rw [integral_sub (hYZU.const_mul _) ((integrable_norm_clm_sq _ hX).const_mul _),
    integral_const_mul, integral_const_mul]

/-- **The interior inequality of Assumption 2.5 for the benchmark from a floor of the dissipation
form.** If `|G⁺G x| ≤ g |G x|` for every `x` and the form `(β₂ + c̄) a² − ā g a c + β₁ c²` dominates
`λ (a² + c²)`, then the benchmark satisfies the interior half of Assumption 2.5 with the constants
`(min(β₁, λ), min(β₂, λ))`. -/
theorem diagonalMonotone_bench_of_floor {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T g lam : ℝ}
    (hg : ∀ x, ‖kerPerpProj G x‖ ≤ g * ‖GX G x‖)
    (hlam : ∀ x y : ℝ, lam * (x ^ 2 + y ^ 2) ≤ quad2 β₁ β₂ cbar abar g x y) :
    DiagonalMonotone ℱ P T G (min β₁ lam) (min β₂ lam)
      (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) := by
  refine Eventually.of_forall fun t Θ Θ' _ _ hΘ hΘ' => ?_
  have hd : MemLp (fun ω => Θ ω - Θ' ω) 2 P := hΘ.sub hΘ'
  have hdi : Integrable (fun ω => Θ ω - Θ' ω) P := hd.integrable one_le_two
  have hX : MemLp (fun ω => (Θ ω - Θ' ω).1) 2 P := hd.fst
  have hY : MemLp (fun ω => (Θ ω - Θ' ω).2.1) 2 P := hd.snd.fst
  have hZ : MemLp (fun ω => (Θ ω - Θ' ω).2.2.1) 2 P := hd.snd.snd.fst
  have hU : MemLp (fun ω => (Θ ω - Θ' ω).2.2.2) 2 P := hd.snd.snd.snd
  rw [integral_interiorPairing_bench hΘ hΘ' t, integral_dissipation_bench hΘ hΘ' t,
    integral_dissipation_bench hΘ hΘ' t]
  set M := ∫ ω, (Θ ω - Θ' ω) ∂P with hM
  have hM1 : ∫ ω, (Θ ω - Θ' ω).1 ∂P = M.1 := (fst_integral hdi).symm
  have hM2 : ∫ ω, (Θ ω - Θ' ω).2.1 ∂P = M.2.1 := by
    rw [hM, snd_integral hdi, fst_integral hdi.snd]
  set A := ContinuousLinearMap.adjoint (GX G)
  -- the forward and backward energies dominate the squared means
  have hQ : ‖GX G M.1‖ ^ 2 ≤ ∫ ω, ‖GX G (Θ ω - Θ' ω).1‖ ^ 2 ∂P := by
    have h := sq_norm_integral_le ((GX G).comp_memLp' hX)
    rwa [Function.comp_def, (GX G).integral_comp_comm (hX.integrable one_le_two), hM1] at h
  have hP : ‖A M.2.1‖ ^ 2 ≤ ∫ ω, (‖A (Θ ω - Θ' ω).2.1‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (GZ G) (Θ ω - Θ' ω).2.2.1‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (GU G ν) (Θ ω - Θ' ω).2.2.2‖ ^ 2) ∂P := by
    have h := sq_norm_integral_le (A.comp_memLp' hY)
    rw [Function.comp_def, A.integral_comp_comm (hY.integrable one_le_two), hM2] at h
    refine h.trans (integral_mono (integrable_norm_clm_sq _ hY)
      (((integrable_norm_clm_sq _ hY).add (integrable_norm_clm_sq _ hZ)).add
        (integrable_norm_clm_sq _ hU)) fun ω => ?_)
    dsimp only
    have := sq_nonneg ‖ContinuousLinearMap.adjoint (GZ (d := d) G) (Θ ω - Θ' ω).2.2.1‖
    have := sq_nonneg ‖ContinuousLinearMap.adjoint (GU G ν) (Θ ω - Θ' ω).2.2.2‖
    linarith
  generalize ∫ ω, ‖GX G (Θ ω - Θ' ω).1‖ ^ 2 ∂P = Qq at hQ ⊢
  generalize ∫ ω, (‖A (Θ ω - Θ' ω).2.1‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (GZ G) (Θ ω - Θ' ω).2.2.1‖ ^ 2
      + ‖ContinuousLinearMap.adjoint (GU G ν) (Θ ω - Θ' ω).2.2.2‖ ^ 2) ∂P = Pp at hP ⊢
  -- the cross term
  set a := ‖GX G M.1‖ with ha
  set c := ‖A M.2.1‖ with hc
  have ha0 : 0 ≤ a := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have hcross : |inner ℝ (kerPerpProj G M.1) (A M.2.1)| ≤ g * a * c :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg M.1) hc0)
  generalize inner ℝ (kerPerpProj G M.1) (A M.2.1) = tt at hcross ⊢
  have hf1 := hlam a c
  have hf2 := hlam a (-c)
  unfold quad2 at hf1 hf2
  have hkey : abar * tt ≤ (β₂ + cbar) * a ^ 2 + β₁ * c ^ 2 - lam * (a ^ 2 + c ^ 2) := by
    have htt := abs_le.mp hcross
    rcases le_total 0 abar with hab | hab
    · have : abar * tt ≤ abar * (g * a * c) := mul_le_mul_of_nonneg_left htt.2 hab
      nlinarith
    · have : abar * tt ≤ abar * (-(g * a * c)) := mul_le_mul_of_nonpos_left htt.1 hab
      nlinarith
  have m1 : min β₁ lam ≤ β₁ := min_le_left _ _
  have m2 : min β₁ lam ≤ lam := min_le_right _ _
  have m3 : min β₂ lam ≤ β₂ := min_le_left _ _
  have m4 : min β₂ lam ≤ lam := min_le_right _ _
  have p1 := mul_nonneg (sub_nonneg.mpr m1) (sub_nonneg.mpr hP)
  have p2 := mul_nonneg (sub_nonneg.mpr m3) (sub_nonneg.mpr hQ)
  have p3 := mul_nonneg (sub_nonneg.mpr m2) (sq_nonneg c)
  have p4 := mul_nonneg (sub_nonneg.mpr m4) (sq_nonneg a)
  nlinarith

/-! ### The determinant condition -/

/-- The floor `((β₂ + c̄) β₁ − ā² g² / 4) / (β₂ + c̄ + β₁)` of the `2 × 2` dissipation form
`(β₂ + c̄) a² − ā g a c + β₁ c²`. -/
noncomputable def detFloor (β₁ β₂ cbar abar g : ℝ) : ℝ :=
  ((β₂ + cbar) * β₁ - abar ^ 2 * g ^ 2 / 4) / (β₂ + cbar + β₁)

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- Under the determinant condition with `β₁ > 0`, the first diagonal entry `β₂ + c̄` is
positive. -/
theorem add_pos_of_det {β₁ β₂ cbar abar g : ℝ} (hβ₁ : 0 < β₁)
    (hdet : abar ^ 2 * g ^ 2 / 4 < (β₂ + cbar) * β₁) : 0 < β₂ + cbar := by
  by_contra h
  have : (β₂ + cbar) * β₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hβ₁.le
  nlinarith [sq_nonneg (abar * g)]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The floor is positive** under the determinant condition with `β₁ > 0`. -/
theorem detFloor_pos {β₁ β₂ cbar abar g : ℝ} (hβ₁ : 0 < β₁)
    (hdet : abar ^ 2 * g ^ 2 / 4 < (β₂ + cbar) * β₁) : 0 < detFloor β₁ β₂ cbar abar g :=
  div_pos (by linarith) (by linarith [add_pos_of_det hβ₁ hdet])

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The determinant condition gives a floor of the dissipation form**: for `β₁ > 0` and
`ā² g² / 4 < (β₂ + c̄) β₁`, `(β₂ + c̄) x² − ā g x y + β₁ y² ≥ λ (x² + y²)` with
`λ = ((β₂ + c̄) β₁ − ā² g² / 4) / (β₂ + c̄ + β₁)`. -/
theorem quad2_floor_of_det {β₁ β₂ cbar abar g : ℝ} (hβ₁ : 0 < β₁)
    (hdet : abar ^ 2 * g ^ 2 / 4 < (β₂ + cbar) * β₁) (x y : ℝ) :
    detFloor β₁ β₂ cbar abar g * (x ^ 2 + y ^ 2) ≤ quad2 β₁ β₂ cbar abar g x y := by
  have ha := add_pos_of_det hβ₁ hdet
  set a := β₂ + cbar with ha_def
  set k := abar ^ 2 * g ^ 2 / 4 with hk
  have hk0 : 0 ≤ k := by positivity
  have hs : 0 < a + β₁ := by linarith
  have hq : quad2 β₁ β₂ cbar abar g x y = a * x ^ 2 - abar * g * x * y + β₁ * y ^ 2 := by
    unfold quad2; rw [ha_def]
  rw [hq, detFloor, ← ha_def, ← hk, div_mul_eq_mul_div, div_le_iff₀ hs]
  -- the shifted form `(a² + k) x² − (a + β₁) ā g x y + (β₁² + k) y²` is nonnegative
  have hpos : 0 < a ^ 2 + k := by positivity
  have hsq : (a ^ 2 + k) * ((a ^ 2 + k) * x ^ 2 - (a + β₁) * abar * g * x * y
      + (β₁ ^ 2 + k) * y ^ 2)
      = ((a ^ 2 + k) * x - (a + β₁) * abar * g * y / 2) ^ 2 + (a * β₁ - k) ^ 2 * y ^ 2 := by
    rw [hk]; ring
  have hnn : 0 ≤ (a ^ 2 + k) * x ^ 2 - (a + β₁) * abar * g * x * y + (β₁ ^ 2 + k) * y ^ 2 := by
    have h0 : 0 ≤ (a ^ 2 + k) * ((a ^ 2 + k) * x ^ 2 - (a + β₁) * abar * g * x * y
        + (β₁ ^ 2 + k) * y ^ 2) := by
      rw [hsq]; positivity
    exact (mul_nonneg_iff_of_pos_left hpos).mp h0
  have e : (a + β₁) * (a * x ^ 2 - abar * g * x * y + β₁ * y ^ 2)
      - (a * β₁ - k) * (x ^ 2 + y ^ 2)
      = (a ^ 2 + k) * x ^ 2 - (a + β₁) * abar * g * x * y + (β₁ ^ 2 + k) * y ^ 2 := by ring
  nlinarith

/-- The floor of the benchmark's dissipation form at `g = s_min(G)⁻¹ = √c_G`. -/
noncomputable def benchFloor (G : Matrix (Fin m) (Fin n) ℝ) (abar cbar β₁ β₂ : ℝ) : ℝ :=
  detFloor β₁ β₂ cbar abar (sMin G)⁻¹

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The determinant condition in the form `ā² c_G / 4 < (β₂ + c̄) β₁`, with
`c_G = s_min(G)⁻²`, is the one at `g = s_min(G)⁻¹`. -/
theorem det_inv_sMin_iff :
    abar ^ 2 * (sMin G)⁻¹ ^ 2 / 4 < (β₂ + cbar) * β₁
      ↔ abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁ := by
  rw [inv_pow]

/-- **The interior inequality of Assumption 2.5 for the benchmark under the determinant condition**:
for `G` of full rank, `β₁ > 0` and `ā² c_G / 4 < (β₂ + c̄) β₁` with `c_G = s_min(G)⁻²`, the interior
half of Assumption 2.5 holds with the constants `(min(β₁, λ), min(β₂, λ))`, `λ = benchFloor > 0`. -/
theorem diagonalMonotone_bench {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
    (hG : G.rank = min m n) (hβ₁ : 0 < β₁)
    (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁) :
    DiagonalMonotone ℱ P T G (min β₁ (benchFloor G abar cbar β₁ β₂))
      (min β₂ (benchFloor G abar cbar β₁ β₂)) (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀) :=
  diagonalMonotone_bench_of_floor (norm_kerPerpProj_le_inv_sMin_mul hG)
    (quad2_floor_of_det hβ₁ (det_inv_sMin_iff.mpr hdet))

end Interior

/-! ### The terminal half -/

section Terminal

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The expected terminal pairing of the benchmark along the diagonal.** For square-integrable
random vectors `ξ, ξ'` with laws `ρ, ρ'`,
`𝔼⟨g(ξ, ρ) − g(ξ', ρ'), G (ξ − ξ')⟩ = 𝔼|G (ξ − ξ')|² + Ḡ |G 𝔼(ξ − ξ')|²`. -/
theorem integral_inner_bench_g {ξ ξ' : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemLp ξ 2 P)
    (hξ' : MemLp ξ' 2 P) :
    ∫ ω, inner ℝ ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g (ξ ω) (lawP2 P ξ)
        - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g (ξ' ω) (lawP2 P ξ'))
        (GX G (ξ ω - ξ' ω)) ∂P
      = ∫ ω, ‖GX G (ξ ω - ξ' ω)‖ ^ 2 ∂P + Gbar * ‖GX G (∫ ω, (ξ ω - ξ' ω) ∂P)‖ ^ 2 := by
  have hd : MemLp (fun ω => ξ ω - ξ' ω) 2 P := hξ.sub hξ'
  have hGd : Integrable (fun ω => GX G (ξ ω - ξ' ω)) P :=
    ((GX G).comp_memLp' hd).integrable one_le_two
  have hmean : barycentre (lawP2 P ξ) - barycentre (lawP2 P ξ') = ∫ ω, (ξ ω - ξ' ω) ∂P := by
    rw [barycentre_lawP2 hξ, barycentre_lawP2 hξ',
      integral_sub (hξ.integrable one_le_two) (hξ'.integrable one_le_two)]
  have hpt : ∀ ω, inner ℝ ((benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g (ξ ω) (lawP2 P ξ)
        - (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g (ξ' ω) (lawP2 P ξ'))
        (GX G (ξ ω - ξ' ω))
      = ‖GX G (ξ ω - ξ' ω)‖ ^ 2
        + Gbar * inner ℝ (GX G (∫ ω, (ξ ω - ξ' ω) ∂P)) (GX G (ξ ω - ξ' ω)) := fun ω => by
    have e : GX G (ξ ω) + Gbar • GX G (barycentre (lawP2 P ξ))
        - (GX G (ξ' ω) + Gbar • GX G (barycentre (lawP2 P ξ')))
        = GX G (ξ ω - ξ' ω) + Gbar • GX G (barycentre (lawP2 P ξ) - barycentre (lawP2 P ξ')) := by
      rw [map_sub, map_sub]; module
    simp only [benchCoeffs, e, hmean, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  simp_rw [hpt]
  rw [integral_add (integrable_norm_clm_sq _ hd) ((hGd.const_inner _).const_mul _),
    integral_const_mul, integral_inner hGd, ← (GX G).integral_comp_comm (hd.integrable one_le_two),
    real_inner_self_eq_norm_sq]

/-- **Assumption 2.5, terminal, for the benchmark**, with `α = 1` when `Ḡ ≥ 0`:
`𝔼|G δX_T|² ≤ 𝔼⟨δg_T, G δX_T⟩`. -/
theorem terminalMonotone_bench {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
    (hGbar : 0 ≤ Gbar) :
    TerminalMonotone ℱ P T G 1 (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g := by
  intro ξ ξ' _ _ hξ hξ'
  rw [integral_inner_bench_g hξ hξ', one_mul]
  exact le_add_of_nonneg_right (mul_nonneg hGbar (sq_nonneg _))

end Terminal

/-! ### Remark D.2 -/

section RemarkD2

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {G : Matrix (Fin m) (Fin n) ℝ} {abar cbar Gbar β₁ β₂ : ℝ}
  {σ₀ : EuclideanSpace ℝ (Fin n × Fin d)} {h₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 ν}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The benchmark's constants are admissible** in every rank regime: with `β₁ > 0`, `β₂ ≥ 0`,
`β₂ > 0` when `m > n`, and a positive floor `λ`, the pattern `(1, min(β₁, λ), min(β₂, λ))` meets
the conditions of Assumption 2.5. -/
theorem constants_bench {lam : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hβ₂m : n < m → 0 < β₂)
    (hlam : 0 < lam) : Constants n m 1 (min β₁ lam) (min β₂ lam) where
  α_nonneg := zero_le_one
  β₁_nonneg := (lt_min hβ₁ hlam).le
  β₂_nonneg := le_min hβ₂ hlam.le
  terminal_or_backward := by have := lt_min hβ₁ hlam; linarith
  backward_or_forward := by have := lt_min hβ₁ hlam; have := le_min hβ₂ hlam.le; linarith
  rank_lt _ := lt_min hβ₁ hlam
  rank_gt h := ⟨zero_lt_one, lt_min (hβ₂m h) hlam⟩

/-- **Remark D.2: Assumption 2.5 holds for the benchmark.** For `G` of full rank, `β₁ > 0`,
`β₂ ≥ 0` with `β₂ > 0` when `m > n`, `Ḡ ≥ 0`, and the determinant condition
`ā² c_G / 4 < (β₂ + c̄) β₁` with `c_G = s_min(G)⁻²`, the constants
`(α, β₁', β₂') = (1, min(β₁, λ), min(β₂, λ))`, `λ = benchFloor > 0`, are admissible, and the
interior and terminal inequalities of Assumption 2.5 hold with them along the diagonal. -/
theorem assumption25_bench {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
    (hG : G.rank = min m n) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hβ₂m : n < m → 0 < β₂)
    (hGbar : 0 ≤ Gbar) (hdet : abar ^ 2 * (sMin G ^ 2)⁻¹ / 4 < (β₂ + cbar) * β₁) :
    0 < benchFloor G abar cbar β₁ β₂
      ∧ Constants n m 1 (min β₁ (benchFloor G abar cbar β₁ β₂))
          (min β₂ (benchFloor G abar cbar β₁ β₂))
      ∧ DiagonalMonotone ℱ P T G (min β₁ (benchFloor G abar cbar β₁ β₂))
          (min β₂ (benchFloor G abar cbar β₁ β₂)) (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀)
      ∧ TerminalMonotone ℱ P T G 1 (benchCoeffs ν G abar cbar Gbar β₁ β₂ σ₀ h₀).g := by
  have hlam : 0 < benchFloor G abar cbar β₁ β₂ :=
    detFloor_pos hβ₁ (det_inv_sMin_iff.mpr hdet)
  exact ⟨hlam, constants_bench hβ₁ hβ₂ hβ₂m hlam, diagonalMonotone_bench hG hβ₁ hdet,
    terminalMonotone_bench hGbar⟩

end RemarkD2

end APosteriori
