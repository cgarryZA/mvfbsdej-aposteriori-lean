/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.FreezingStep
import APosteriori.RegIntegrand
import APosteriori.Preamble

/-!
# The coefficient-freezing sum (Lemma B.1)

Let `Θ = (X, Y, Z, U)` solve the system (1.1), sample it on the uniform grid `t_i = i τ`,
`τ = T / N`, as `Θ̌_i = (X_{t_i}, Y_{t_i}, Ž_i, Ǔ_i)` with `Ž_i, Ǔ_i` the conditional cell
averages, and let `μ̌_i` be the law of `Θ̌_i`. For `s ∈ [t_i, t_{i+1}]` the coefficient-freezing
defects are

`δ_i ψ(s) = ψ(s, Θ_s, μ_s) − ψ(t_i, Θ̌_i, μ̌_i)`, `ψ ∈ {b, σ, f}`,
`δ_i h(s) = h(s, Θ⁻_s, μ⁻_s) − h(t_i, Θ̌_i, μ̌_i)`,

with `Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s)` and `μ⁻_s` its law. Under Assumption 2.3, the first half
(B.2) of Lemma B.1 of the a-posteriori paper bounds

`∑_i ∫_{t_i}^{t_{i+1}} 𝔼[|δ_i b|² + |δ_i σ|²_F + |δ_i f|² + ‖δ_i h‖²_{L²(ν)}] ds
  ≤ 20 L² max(T, 1) Reg(τ) + 24 K ω(τ)²`,

with `ω` the coefficient time modulus (6.3), `Reg` the path-regularity modulus
(6.2), and `K = T (1 + 2 (M_X + M_Y)) + 2 (E_Z + E_U)` for the second moments
`M_X = sup_{t ≤ T} 𝔼|X_t|²`, `M_Y = sup_{t ≤ T} 𝔼|Y_t|²`, `E_Z = 𝔼 ∫_0^T |Z_s|²_F ds`,
`E_U = 𝔼 ∫_0^T ‖U_s‖²_{L²(ν)} ds`; the constant depends on the solution through these moments. It
is finite for a solution in the class `𝒮`. The bound is stated in `[0, ∞]`, where the time modulus
takes its values.

The defect splits at the single time `s` (`lintegral_freezeSqAt_le`):
`δ_i ψ(s) = [ψ(s, Θ_s, μ_s) − ψ(s, Θ̌_i, μ̌_i)] + [ψ(s, Θ̌_i, μ̌_i) − ψ(t_i, Θ̌_i, μ̌_i)]`. The
first bracket compares two diagonal inputs at time `s`: `Θ̌_i` is `ℱ_{t_i}`-, hence
`ℱ_s`-measurable, and Assumption 2.3 holds at almost every `s`, which suffices inside the `ds`
integral. It contributes `20 L² 𝔼|Θ_s − Θ̌_i|²_H`, whose `X, Y` channels are at most the state part
of `Reg(τ)` at every `s` of the cell and whose `Z, U` channels integrate to the cell's share of the
integrand part. The second bracket moves the time at the fixed input `(Θ̌_i, μ̌_i)`, with
`|s − t_i| ≤ τ`, and contributes `24 ω(τ)² (1 + 2 𝔼|Θ̌_i|²_H)`; here
`τ 𝔼|Ž_i|²_F ≤ 𝔼 ∫_{t_i}^{t_{i+1}} |Z_s|²_F ds` by Pythagoras for the conditional cell average,
and likewise for `U`. The jump coefficient is evaluated at `(Θ⁻_s, μ⁻_s)`, which agrees with
`(Θ_s, μ_s)` almost surely at almost every `s`.

## Main definitions

* `sampledTuple` — the sampled tuple `Θ̌_i = (X_{t_i}, Y_{t_i}, Ž_i, Ǔ_i)`.
* `freezeSq` — the squared freezing defect `|δ_i b|² + |δ_i σ|²_F + |δ_i f|² + ‖δ_i h‖²`.
* `freezeSum` — the freezing sum on the left of (B.2).
* `freezeMoment` — the moment constant `T (1 + 2 (M_X + M_Y)) + 2 (E_Z + E_U)`.

## Main statements

* `stronglyMeasurable_sampledTuple`, `memLp_sampledTuple` — `Θ̌_i` is a diagonal input at `t_i`.
* `stronglyMeasurable_tupleAt_of_weakTuple`, `ae_memLp_tupleAt_of_weakSolution` — `Θ_s` is a
  diagonal input at almost every `s`.
* `setLIntegral_freezeSq_le` — the bound on one cell.
* `freezeSum_le` — (B.2).
* `freezeSum_le_mul` — (B.2) in the form `C (ω(τ)² + Reg(τ))`.
* `freezeMoment_lt_top` — the constant is finite for a solution in `𝒮`.
-/

open MeasureTheory Filter MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Existence APosteriori.WellPosedness.Existence LevyStochCalc
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

/-! ### The sampled tuple -/

section Sampled

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {E : Type v} [MeasurableSpace E] {n m d : ℕ}

/-- **The sampled tuple** `Θ̌_i = (X_{t_i}, Y_{t_i}, Ž_i, Ǔ_i)` on the uniform grid with `N` steps
on `[0, T]`, with `Ž_i, Ǔ_i` the conditional cell averages. -/
noncomputable def sampledTuple (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (ν : Measure E) (T : ℝ)
    (N : ℕ) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ) (Z : Fin m → ℝ → Ω → Fin d → ℝ)
    (U : Fin m → ℝ → Ω → E → ℝ) (i : ℕ) (ω : Ω) : TupleH ν n m d :=
  (stateVec X (gridPt T N i) ω, stateVec Y (gridPt T N i) ω, zCell ℱ P T N Z i ω,
    uCell ℱ P ν T N U i ω)

variable {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ} {N i : ℕ} {X : Fin n → ℝ → Ω → ℝ}
  {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- `Θ̌_i` is strongly `ℱ_{t_i}`-measurable. -/
theorem stronglyMeasurable_sampledTuple (h : PaperWeakTuple ℱ P ν T X Y Z U) (hT : 0 ≤ T)
    (hi : i ≤ N) :
    StronglyMeasurable[ℱ (gridPt T N i)] (sampledTuple ℱ P ν T N X Y Z U i) :=
  (stronglyMeasurable_stateVec_X h hT hi).prodMk ((stronglyMeasurable_stateVec_Y h hT hi).prodMk
    (stronglyMeasurable_zCell.prodMk stronglyMeasurable_uCell))

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The squared channel norms of `Θ̌_i` are those of its four channels. -/
theorem ofReal_channelSq_sampledTuple (ω : Ω) :
    ENNReal.ofReal (channelSq (sampledTuple ℱ P ν T N X Y Z U i ω))
      = ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 + ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2
        + ‖zCell ℱ P T N Z i ω‖ₑ ^ 2 + ‖uCell ℱ P ν T N U i ω‖ₑ ^ 2 :=
  ofReal_channelSq _

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- The squared channel norms of `Θ_s − Θ̌_i` are those of the channel increments. -/
theorem ofReal_channelSq_tupleAt_sub_sampledTuple (s : ℝ) (ω : Ω) :
    ENNReal.ofReal (channelSq (tupleAt ν X Y Z U s ω - sampledTuple ℱ P ν T N X Y Z U i ω))
      = ‖stateVec X s ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2
        + ‖stateVec Y s ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2
        + ‖zMat Z ω s - zCell ℱ P T N Z i ω‖ₑ ^ 2
        + ‖uFib ν U ω s - uCell ℱ P ν T N U i ω‖ₑ ^ 2 :=
  ofReal_channelSq _

end Sampled

section Solution

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {T L : ℝ} {N i : ℕ} {C : Coeffs ν n m d}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}

/-- **`Θ̌_i` is square integrable** for a solution in `ℍ²_weak`, `T > 0` and `i < N`. -/
theorem memLp_sampledTuple (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T)
    (hi : i < N) : MemLp (sampledTuple ℱ P ν T N X Y Z U i) 2 P := by
  have hti : gridPt T N i ∈ Set.Icc 0 T := ⟨gridPt_nonneg hT.le N i, gridPt_le hT.le hi.le⟩
  exact MemLp.of_fst_snd ⟨memLp_stateVec_X h hT hti, MemLp.of_fst_snd ⟨memLp_stateVec_Y h hT hti,
    MemLp.of_fst_snd ⟨memLp_zCell h.toPaperWeakTuple hT.le hi,
      memLp_uCell h.toPaperWeakTuple hT.le hi⟩⟩⟩

omit [IsProbabilityMeasure P] in
/-- **`Θ_s` is strongly `ℱ_s`-measurable** at every time `s ∈ [0, T]`, for a tuple in
`ℍ²_weak`. -/
theorem stronglyMeasurable_tupleAt_of_weakTuple (h : PaperWeakTuple ℱ P ν T X Y Z U) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) : StronglyMeasurable[ℱ s] (tupleAt ν X Y Z U s) :=
  (stronglyMeasurable_stateVec fun k => h.X_adapted k s hs).prodMk
    ((stronglyMeasurable_stateVec fun k => h.Y_adapted k s hs).prodMk
      (((progressivelyMeasurable_zMat_of_tuple h).stronglyMeasurable_eval s).prodMk
        ((progressivelyMeasurable_uFib_of_tuple h).stronglyMeasurable_eval s)))

/-- **`Θ_s` is square integrable at almost every time** `s ∈ [0, T]`, for a solution in
`ℍ²_weak` and `T > 0`: its states are square integrable at every time, and its integrands at
almost every time by Tonelli's theorem. -/
theorem ae_memLp_tupleAt_of_weakSolution (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ)
    (hT : 0 < T) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), MemLp (tupleAt ν X Y Z U s) 2 P := by
  have hw := h.toPaperWeakTuple
  have hz := ae_lintegral_lt_top (P := P) (φ := fun ω s => ‖zMat Z ω s‖ₑ ^ 2)
    (measurable_enorm_sq (stronglyMeasurable_zMat_of_tuple hw)) (zMat_energy_lt_top hw).ne
  have hu := ae_lintegral_lt_top (P := P) (φ := fun ω s => ‖uFib ν U ω s‖ₑ ^ 2)
    (measurable_enorm_sq (stronglyMeasurable_uFib_of_tuple hw)) (uFib_energy_lt_top hw).ne
  filter_upwards [ae_restrict_mem measurableSet_Icc, hz, hu] with s hs hzs hus
  have hzm : MemLp (fun ω => zMat Z ω s) 2 P := memLp_two_of_lintegral_enorm_sq_lt_top
    (((progressivelyMeasurable_zMat_of_tuple hw).stronglyMeasurable_eval s).mono
      (ℱ.le s)).aestronglyMeasurable hzs
  have hum : MemLp (fun ω => uFib ν U ω s) 2 P := memLp_two_of_lintegral_enorm_sq_lt_top
    (((progressivelyMeasurable_uFib_of_tuple hw).stronglyMeasurable_eval s).mono
      (ℱ.le s)).aestronglyMeasurable hus
  exact MemLp.of_fst_snd ⟨memLp_stateVec_X h hT hs,
    MemLp.of_fst_snd ⟨memLp_stateVec_Y h hT hs, MemLp.of_fst_snd ⟨hzm, hum⟩⟩⟩

end Solution

/-! ### The freezing sum -/

section Sum

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}

/-- **The squared coefficient-freezing defect** at a time `s` of the `i`-th cell:
`|δ_i b(s)|² + |δ_i σ(s)|²_F + |δ_i f(s)|² + ‖δ_i h(s)‖²_{L²(ν)}`, with
`δ_i ψ(s) = ψ(s, Θ_s, μ_s) − ψ(t_i, Θ̌_i, μ̌_i)` for `ψ ∈ {b, σ, f}` and
`δ_i h(s) = h(s, Θ⁻_s, μ⁻_s) − h(t_i, Θ̌_i, μ̌_i)`, `Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s)`. -/
noncomputable def freezeSq (ℱ : Filtration ℝ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [SigmaFinite ν] (T : ℝ)
    (N : ℕ) (C : Coeffs ν n m d) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) (i : ℕ) (s : ℝ) (ω : Ω) :
    ℝ≥0∞ :=
  ‖C.b s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
      - C.b (gridPt T N i) (sampledTuple ℱ P ν T N X Y Z U i ω)
        (lawP2 P (sampledTuple ℱ P ν T N X Y Z U i))‖ₑ ^ 2
    + ‖C.σ s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
      - C.σ (gridPt T N i) (sampledTuple ℱ P ν T N X Y Z U i ω)
        (lawP2 P (sampledTuple ℱ P ν T N X Y Z U i))‖ₑ ^ 2
    + ‖C.f s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
      - C.f (gridPt T N i) (sampledTuple ℱ P ν T N X Y Z U i ω)
        (lawP2 P (sampledTuple ℱ P ν T N X Y Z U i))‖ₑ ^ 2
    + ‖C.h s (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s ω)
        (lawP2 P (tupleAt ν (leftLimProc X) (leftLimProc Y) Z U s))
      - C.h (gridPt T N i) (sampledTuple ℱ P ν T N X Y Z U i ω)
        (lawP2 P (sampledTuple ℱ P ν T N X Y Z U i))‖ₑ ^ 2

/-- **The coefficient-freezing sum** on the left of (B.2):
`∑_{i < N} ∫_{t_i}^{t_{i+1}} 𝔼[|δ_i b|² + |δ_i σ|²_F + |δ_i f|² + ‖δ_i h‖²_{L²(ν)}] ds`. -/
noncomputable def freezeSum (ℱ : Filtration ℝ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [SigmaFinite ν] (T : ℝ)
    (N : ℕ) (C : Coeffs ν n m d) (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ)
    (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    ∫⁻ ω, freezeSq ℱ P ν T N C X Y Z U i s ω ∂P

/-- **The moment constant** `T (1 + 2 (M_X + M_Y)) + 2 (E_Z + E_U)` of the freezing sum, with
`M_X = sup_{t ≤ T} 𝔼|X_t|²`, `M_Y = sup_{t ≤ T} 𝔼|Y_t|²`, `E_Z = 𝔼 ∫_0^T |Z_s|²_F ds` and
`E_U = 𝔼 ∫_0^T ‖U_s‖²_{L²(ν)} ds`. -/
noncomputable def freezeMoment (P : Measure Ω) (ν : Measure E) (T : ℝ) (X : Fin n → ℝ → Ω → ℝ)
    (Y : Fin m → ℝ → Ω → ℝ) (Z : Fin m → ℝ → Ω → Fin d → ℝ) (U : Fin m → ℝ → Ω → E → ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal T * (1 + 2 * ((⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P)
      + ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P))
    + 2 * (∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P
      + ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P)

end Sum

/-! ### The bound -/

section Bound

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {T L : ℝ} {N i : ℕ} {C : Coeffs ν n m d}
  {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ} {Z : Fin m → ℝ → Ω → Fin d → ℝ}
  {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {ξ₀ : Fin n → Ω → ℝ}

/-- A time `s` of the `i`-th cell lies within the step `τ = T / N` of the node `t_i`. -/
theorem abs_sub_gridPt_le {s : ℝ} (hs : s ∈ Set.Icc (gridPt T N i) (gridPt T N (i + 1))) :
    |s - gridPt T N i| ≤ T / N := by
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1), ← gridPt_succ_sub]
  linarith [hs.2]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **The second moment of a conditional cell average**: for `V` jointly strongly measurable of
finite energy on `[0, T]` and `i < N`, `τ 𝔼|V̌_i|² ≤ 𝔼 ∫_{t_i}^{t_{i+1}} |V_s|² ds`, by Pythagoras
for the conditional cell average against `0`. -/
theorem mul_lintegral_cellAvg_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {V : Ω → ℝ → H} (hT : 0 ≤ T) (hi : i < N)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hfin : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    ENNReal.ofReal (T / N) * ∫⁻ ω, ‖cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 ∂volume ∂P := by
  have e := lintegral_cell_sq_eq (ℱ := ℱ) hV ((lintegral_cell_le_horizon hT hi V).trans_lt hfin)
    (A := fun _ => (0 : H)) stronglyMeasurable_const.aestronglyMeasurable (memLp_const 0)
  simp only [zero_sub, enorm_neg] at e
  rw [← gridPt_succ_sub, e]
  exact le_self_add

/-- **The freezing defect on one cell.** For a solution in `ℍ²_weak` under Assumption 2.3 with
constant `L`, `T > 0` and `i < N`,
`∫_{t_i}^{t_{i+1}} 𝔼[|δ_i b|² + |δ_i σ|²_F + |δ_i f|² + ‖δ_i h‖²] ds
  ≤ 20 L² (τ Reg_state(τ) + 𝔼 ∫_{t_i}^{t_{i+1}} (|Z_s − Ž_i|²_F + ‖U_s − Ǔ_i‖²) ds)
    + 24 ω(τ)² τ (1 + 2 𝔼|Θ̌_i|²_H)`. -/
theorem setLIntegral_freezeSq_le (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ)
    (hT : 0 < T) (hi : i < N) (hL : DiagonalLipschitzH ℱ P T L C) :
    ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ∫⁻ ω, freezeSq ℱ P ν T N C X Y Z U i s ω ∂P
      ≤ ENNReal.ofReal (20 * L ^ 2) * (ENNReal.ofReal (T / N) * regState P T N X Y
          + ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
            (‖zMat Z ω s - zCell ℱ P T N Z i ω‖ₑ ^ 2
              + ‖uFib ν U ω s - uCell ℱ P ν T N U i ω‖ₑ ^ 2) ∂volume ∂P)
        + ENNReal.ofReal (T / N) * (24 * timeModulus T C (T / N) ^ 2
          * (1 + 2 * ∫⁻ ω,
            ENNReal.ofReal (channelSq (sampledTuple ℱ P ν T N X Y Z U i ω)) ∂P)) := by
  have hw := h.toPaperWeakTuple
  set S := Set.Icc (gridPt T N i) (gridPt T N (i + 1)) with hS
  have hST : S ⊆ Set.Icc 0 T := Icc_gridPt_subset hT.le hi
  set Θc := sampledTuple ℱ P ν T N X Y Z U i with hΘc
  set K := 24 * timeModulus T C (T / N) ^ 2
    * (1 + 2 * ∫⁻ ω, ENNReal.ofReal (channelSq (Θc ω)) ∂P) with hK
  have hΘc2 : MemLp Θc 2 P := memLp_sampledTuple h hT hi
  have hΘcm := stronglyMeasurable_sampledTuple hw hT.le hi.le
  have hti : gridPt T N i ∈ Set.Icc 0 T := ⟨gridPt_nonneg hT.le N i, gridPt_le hT.le hi.le⟩
  -- the defect at almost every time of the cell
  have hstep : ∀ᵐ s ∂(volume.restrict S), ∫⁻ ω, freezeSq ℱ P ν T N C X Y Z U i s ω ∂P
      ≤ ENNReal.ofReal (20 * L ^ 2)
          * ∫⁻ ω, ENNReal.ofReal (channelSq (tupleAt ν X Y Z U s ω - Θc ω)) ∂P + K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae_restrict_of_subset hST hL,
      ae_restrict_of_ae_restrict_of_subset hST (ae_memLp_tupleAt_of_weakSolution h hT),
      ae_restrict_of_ae_restrict_of_subset hST (hw.ae_ae_tupleAt_leftLimProc_eq hT.le)]
      with s hs hLs hms hleft
    have hsT : s ∈ Set.Icc 0 T := hST hs
    have hLip := hLs _ _ (stronglyMeasurable_tupleAt_of_weakTuple hw hsT)
      (hΘcm.mono (ℱ.mono hs.1)) hms hΘc2
    have hmod : ∀ θ μ, _ := fun θ μ =>
      enorm_sub_le_timeModulus_mul (C := C) hsT hti (abs_sub_gridPt_le hs) θ μ
    have hcongr : ∫⁻ ω, freezeSq ℱ P ν T N C X Y Z U i s ω ∂P
        = ∫⁻ ω, freezeSqAt C s (gridPt T N i) (tupleAt ν X Y Z U s ω) (Θc ω)
          (lawP2 P (tupleAt ν X Y Z U s)) (lawP2 P Θc) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hleft] with ω hω
      simp only [freezeSq, freezeSqAt, hω, lawP2_congr hleft, hΘc]
    rw [hcongr]
    exact lintegral_freezeSqAt_le hms hΘc2 hLip hmod
  -- the channel increments on the cell
  have hXY : ∀ s ∈ S, ∫⁻ ω, ENNReal.ofReal (channelSq (tupleAt ν X Y Z U s ω - Θc ω)) ∂P
      ≤ regState P T N X Y + ∫⁻ ω, (‖zMat Z ω s - zCell ℱ P T N Z i ω‖ₑ ^ 2
          + ‖uFib ν U ω s - uCell ℱ P ν T N U i ω‖ₑ ^ 2) ∂P := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := hST hs
    have hXm : AEMeasurable (fun ω => ‖stateVec X s ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2) P :=
      ((((stronglyMeasurable_stateVec fun k => hw.X_adapted k s hsT).mono (ℱ.le s)).sub
        ((stronglyMeasurable_stateVec_X hw hT.le hi.le).mono (ℱ.le _))).enorm.pow_const
          2).aemeasurable
    have hYm : AEMeasurable (fun ω => ‖stateVec Y s ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2) P :=
      ((((stronglyMeasurable_stateVec fun k => hw.Y_adapted k s hsT).mono (ℱ.le s)).sub
        ((stronglyMeasurable_stateVec_Y hw hT.le hi.le).mono (ℱ.le _))).enorm.pow_const
          2).aemeasurable
    have hstate : ∫⁻ ω, ‖stateVec X s ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖stateVec Y s ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P ≤ regState P T N X Y :=
      le_iSup₂_of_le i (Finset.mem_range.mpr hi) (le_iSup₂_of_le s hs le_rfl)
    simp_rw [hΘc, ofReal_channelSq_tupleAt_sub_sampledTuple, add_assoc]
    rw [lintegral_add_left' hXm, lintegral_add_left' hYm, ← add_assoc]
    exact add_le_add_left hstate _
  have hR : Measurable fun p : Ω × ℝ => ‖zMat Z p.1 p.2 - zCell ℱ P T N Z i p.1‖ₑ ^ 2
      + ‖uFib ν U p.1 p.2 - uCell ℱ P ν T N U i p.1‖ₑ ^ 2 :=
    (measurable_cellDefect_integrand (stronglyMeasurable_zMat_of_tuple hw) _ _).add
      (measurable_cellDefect_integrand (stronglyMeasurable_uFib_of_tuple hw) _ _)
  have hswap : ∫⁻ s in S, ∫⁻ ω, (‖zMat Z ω s - zCell ℱ P T N Z i ω‖ₑ ^ 2
        + ‖uFib ν U ω s - uCell ℱ P ν T N U i ω‖ₑ ^ 2) ∂P
      = ∫⁻ ω, ∫⁻ s in S, (‖zMat Z ω s - zCell ℱ P T N Z i ω‖ₑ ^ 2
        + ‖uFib ν U ω s - uCell ℱ P ν T N U i ω‖ₑ ^ 2) ∂volume ∂P :=
    lintegral_lintegral_swap (hR.comp measurable_swap).aemeasurable
  have hvol : volume S = ENNReal.ofReal (T / N) := volume_Icc_gridPt T N i
  calc ∫⁻ s in S, ∫⁻ ω, freezeSq ℱ P ν T N C X Y Z U i s ω ∂P
      ≤ ∫⁻ s in S, (ENNReal.ofReal (20 * L ^ 2)
          * ∫⁻ ω, ENNReal.ofReal (channelSq (tupleAt ν X Y Z U s ω - Θc ω)) ∂P + K) :=
        lintegral_mono_ae hstep
    _ = ENNReal.ofReal (20 * L ^ 2)
          * (∫⁻ s in S, ∫⁻ ω, ENNReal.ofReal (channelSq (tupleAt ν X Y Z U s ω - Θc ω)) ∂P)
        + ENNReal.ofReal (T / N) * K := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const, hvol, mul_comm K]
    _ ≤ ENNReal.ofReal (20 * L ^ 2) * (∫⁻ s in S, (regState P T N X Y
          + ∫⁻ ω, (‖zMat Z ω s - zCell ℱ P T N Z i ω‖ₑ ^ 2
            + ‖uFib ν U ω s - uCell ℱ P ν T N U i ω‖ₑ ^ 2) ∂P))
        + ENNReal.ofReal (T / N) * K := by
        exact add_le_add (mul_le_mul_right (setLIntegral_mono' measurableSet_Icc hXY) _) le_rfl
    _ = _ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, hvol, hswap,
          mul_comm (regState P T N X Y)]

/-- **(B.2), the coefficient-freezing sum of Lemma B.1.** For a solution
`Θ = (X, Y, Z, U)` of (1.1) in `ℍ²_weak`, under Assumption 2.3 along the diagonal with constant
`L` and the Hilbert-norm `W₂`, `T > 0` and `N ≥ 1` steps of size `τ = T / N`,
`∑_i ∫_{t_i}^{t_{i+1}} 𝔼[|δ_i b|² + |δ_i σ|²_F + |δ_i f|² + ‖δ_i h‖²_{L²(ν)}] ds
  ≤ 20 L² max(T, 1) Reg(τ) + 24 K ω(τ)²`,
with `K = freezeMoment` the moment constant `T (1 + 2 (M_X + M_Y)) + 2 (E_Z + E_U)` and `ω` the
coefficient time modulus, in `[0, ∞]`. -/
theorem freezeSum_le (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T)
    (hN : 0 < N) (hL : DiagonalLipschitzH ℱ P T L C) :
    freezeSum ℱ P ν T N C X Y Z U
      ≤ ENNReal.ofReal (20 * L ^ 2 * max T 1) * reg ℱ P ν T N X Y Z U
        + 24 * freezeMoment P ν T X Y Z U * timeModulus T C (T / N) ^ 2 := by
  have hw := h.toPaperWeakTuple
  set τ := ENNReal.ofReal (T / N) with hτ
  set ω2 := timeModulus T C (T / N) ^ 2 with hω2
  set MX := ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec X t ω‖ₑ ^ 2 ∂P with hMX
  set MY := ⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖stateVec Y t ω‖ₑ ^ 2 ∂P with hMY
  set Zc : ℕ → ℝ≥0∞ := fun i => ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P with hZc
  set Uc : ℕ → ℝ≥0∞ := fun i => ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P with hUc
  set R : ℕ → ℝ≥0∞ := fun i => ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    (‖zMat Z ω s - zCell ℱ P T N Z i ω‖ₑ ^ 2 + ‖uFib ν U ω s - uCell ℱ P ν T N U i ω‖ₑ ^ 2)
      ∂volume ∂P with hR
  -- the second moment of the sampled tuple on one cell
  have hmom : ∀ i ∈ Finset.range N, τ * (1 + 2 * ∫⁻ ω,
        ENNReal.ofReal (channelSq (sampledTuple ℱ P ν T N X Y Z U i ω)) ∂P)
      ≤ τ * (1 + 2 * (MX + MY)) + 2 * (Zc i + Uc i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hti : gridPt T N i ∈ Set.Icc 0 T := ⟨gridPt_nonneg hT.le N i, gridPt_le hT.le hi'.le⟩
    have hz := mul_lintegral_cellAvg_sq_le (ℱ := ℱ) (V := zMat Z) hT.le hi'
      (stronglyMeasurable_zMat_of_tuple hw) (zMat_energy_lt_top hw)
    have hu := mul_lintegral_cellAvg_sq_le (ℱ := ℱ) (V := uFib ν U) hT.le hi'
      (stronglyMeasurable_uFib_of_tuple hw) (uFib_energy_lt_top hw)
    have hX : ∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P ≤ MX := le_iSup₂_of_le _ hti le_rfl
    have hY : ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P ≤ MY := le_iSup₂_of_le _ hti le_rfl
    have hXm : AEMeasurable (fun ω => ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2) P :=
      (((stronglyMeasurable_stateVec_X hw hT.le hi'.le).mono (ℱ.le _)).enorm.pow_const
        2).aemeasurable
    have hYm : AEMeasurable (fun ω => ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2) P :=
      (((stronglyMeasurable_stateVec_Y hw hT.le hi'.le).mono (ℱ.le _)).enorm.pow_const
        2).aemeasurable
    have hZs : StronglyMeasurable[ℱ (gridPt T N i)] (zCell ℱ P T N Z i) :=
      stronglyMeasurable_zCell
    have hZm : AEMeasurable (fun ω => ‖zCell ℱ P T N Z i ω‖ₑ ^ 2) P :=
      ((hZs.mono (ℱ.le _)).enorm.pow_const 2).aemeasurable
    have hsplit : ∫⁻ ω, ENNReal.ofReal (channelSq (sampledTuple ℱ P ν T N X Y Z U i ω)) ∂P
        = ∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖zCell ℱ P T N Z i ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖uCell ℱ P ν T N U i ω‖ₑ ^ 2 ∂P := by
      have hXY : AEMeasurable (fun ω => ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2
          + ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2) P := hXm.add hYm
      have hXYZ : AEMeasurable (fun ω => ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2
          + ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 + ‖zCell ℱ P T N Z i ω‖ₑ ^ 2) P := hXY.add hZm
      simp_rw [ofReal_channelSq_sampledTuple]
      rw [lintegral_add_left' hXYZ, lintegral_add_left' hXY, lintegral_add_left' hXm]
    rw [hsplit]
    calc τ * (1 + 2 * (∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖zCell ℱ P T N Z i ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖uCell ℱ P ν T N U i ω‖ₑ ^ 2 ∂P))
        = τ * (1 + 2 * (∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
            + ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P))
          + 2 * (τ * ∫⁻ ω, ‖zCell ℱ P T N Z i ω‖ₑ ^ 2 ∂P
            + τ * ∫⁻ ω, ‖uCell ℱ P ν T N U i ω‖ₑ ^ 2 ∂P) := by ring
      _ ≤ τ * (1 + 2 * (MX + MY)) + 2 * (Zc i + Uc i) := by
        gcongr
        · exact hz
        · exact hu
  -- sum the cell bounds
  have hcell := fun i (hi : i ∈ Finset.range N) =>
    setLIntegral_freezeSq_le (L := L) h hT (Finset.mem_range.mp hi) hL
  have hsumN : ∑ _i ∈ Finset.range N, τ = ENNReal.ofReal T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hτ, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  have hZsum : ∑ i ∈ Finset.range N, Zc i
      = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P :=
    sum_lintegral_cells (measurable_enorm_sq (stronglyMeasurable_zMat_of_tuple hw)) hT.le hN.ne'
  have hUsum : ∑ i ∈ Finset.range N, Uc i
      = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P :=
    sum_lintegral_cells (measurable_enorm_sq (stronglyMeasurable_uFib_of_tuple hw)) hT.le hN.ne'
  have hRsum : ∑ i ∈ Finset.range N, R i = regIntegrand ℱ P ν T N Z U := rfl
  calc freezeSum ℱ P ν T N C X Y Z U
      ≤ ∑ i ∈ Finset.range N, (ENNReal.ofReal (20 * L ^ 2) * (τ * regState P T N X Y + R i)
          + τ * (24 * ω2 * (1 + 2 * ∫⁻ ω,
            ENNReal.ofReal (channelSq (sampledTuple ℱ P ν T N X Y Z U i ω)) ∂P))) :=
        Finset.sum_le_sum hcell
    _ = ENNReal.ofReal (20 * L ^ 2) * ((∑ _i ∈ Finset.range N, τ) * regState P T N X Y
          + ∑ i ∈ Finset.range N, R i)
        + 24 * ω2 * ∑ i ∈ Finset.range N, τ * (1 + 2 * ∫⁻ ω,
            ENNReal.ofReal (channelSq (sampledTuple ℱ P ν T N X Y Z U i ω)) ∂P) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          Finset.mul_sum (s := Finset.range N) (a := 24 * ω2)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ ENNReal.ofReal (20 * L ^ 2) * (ENNReal.ofReal T * regState P T N X Y
          + regIntegrand ℱ P ν T N Z U)
        + 24 * ω2 * ∑ i ∈ Finset.range N, (τ * (1 + 2 * (MX + MY)) + 2 * (Zc i + Uc i)) := by
        rw [hsumN, hRsum]
        gcongr with i hi
        exact hmom i hi
    _ = ENNReal.ofReal (20 * L ^ 2) * (ENNReal.ofReal T * regState P T N X Y
          + regIntegrand ℱ P ν T N Z U) + 24 * ω2 * freezeMoment P ν T X Y Z U := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumN, ← Finset.mul_sum,
          Finset.sum_add_distrib, hZsum, hUsum]
        rfl
    _ ≤ ENNReal.ofReal (20 * L ^ 2 * max T 1) * reg ℱ P ν T N X Y Z U
        + 24 * freezeMoment P ν T X Y Z U * ω2 := by
        have h1 : ENNReal.ofReal (20 * L ^ 2) * (ENNReal.ofReal T * regState P T N X Y
            + regIntegrand ℱ P ν T N Z U)
            ≤ ENNReal.ofReal (20 * L ^ 2 * max T 1) * reg ℱ P ν T N X Y Z U := by
          rw [ENNReal.ofReal_mul (p := 20 * L ^ 2) (q := max T 1) (by positivity), mul_assoc, reg,
            mul_add (ENNReal.ofReal (max T 1))]
          refine mul_le_mul_right (add_le_add ?_ ?_) _
          · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
          · exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (le_max_right _ _))
        have h2 : 24 * ω2 * freezeMoment P ν T X Y Z U = 24 * freezeMoment P ν T X Y Z U * ω2 := by
          ring
        rw [h2]
        exact add_le_add_left h1 _

/-- **(B.2) in the form `C (ω(τ)² + Reg(τ))`**, with
`C = max(20 L² max(T, 1), 24 K)` and `K = freezeMoment`. -/
theorem freezeSum_le_mul (h : PaperWeakSolution D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) (hT : 0 < T)
    (hN : 0 < N) (hL : DiagonalLipschitzH ℱ P T L C) :
    freezeSum ℱ P ν T N C X Y Z U
      ≤ max (ENNReal.ofReal (20 * L ^ 2 * max T 1)) (24 * freezeMoment P ν T X Y Z U)
        * (timeModulus T C (T / N) ^ 2 + reg ℱ P ν T N X Y Z U) := by
  calc freezeSum ℱ P ν T N C X Y Z U
      ≤ ENNReal.ofReal (20 * L ^ 2 * max T 1) * reg ℱ P ν T N X Y Z U
        + 24 * freezeMoment P ν T X Y Z U * timeModulus T C (T / N) ^ 2 :=
        freezeSum_le h hT hN hL
    _ ≤ max (ENNReal.ofReal (20 * L ^ 2 * max T 1)) (24 * freezeMoment P ν T X Y Z U)
          * reg ℱ P ν T N X Y Z U
        + max (ENNReal.ofReal (20 * L ^ 2 * max T 1)) (24 * freezeMoment P ν T X Y Z U)
          * timeModulus T C (T / N) ^ 2 :=
        add_le_add (mul_le_mul_left (le_max_left _ _) _) (mul_le_mul_left (le_max_right _ _) _)
    _ = _ := by rw [add_comm, ← mul_add]

/-- **The moment constant is finite for a solution in `𝒮`.** -/
theorem freezeMoment_lt_top (h : SolutionS D ℱ hℱW hℱN T C ξ₀ X Y Z U γ) :
    freezeMoment P ν T X Y Z U < ⊤ := by
  have hw := h.toPaperWeakTuple
  unfold freezeMoment
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top h2.lt_top
      (ENNReal.add_lt_top.mpr ⟨h.X_supE, h.Y_supE⟩)⟩),
    ENNReal.mul_lt_top h2.lt_top
      (ENNReal.add_lt_top.mpr ⟨zMat_energy_lt_top hw, uFib_energy_lt_top hw⟩)⟩

end Bound

end APosteriori
