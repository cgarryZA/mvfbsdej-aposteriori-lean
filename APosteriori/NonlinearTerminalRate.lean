/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonlinearTerminalRep
import APosteriori.Reg
import LevyStochCalc.BSDEJ.AddOnePointRate

/-!
# The cell defect of the jump integrand of the scalar feedback system

For a solution `(X, Y, Z, U)` of the scalar system `b = −κ y`, `σ = −κ z`, `h = h₀ − κ u`,
`f = κ⁻¹ x`, `Y_T = g(X_T)`, with `κ > 0` and `g` continuous and nondecreasing,

`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖U_t − Ǔ_i‖²_{L²(ν)} dt ≤ ‖h₀‖² (T / N) / (4 κ²)`,

with `Ǔ_i` the conditional cell average. The constant depends neither on the horizon nor on `g`,
and `ν(E) = ∞` is allowed.

The variable `R_T = X_T − κ Y_T` is a `1`-Lipschitz function of `S_T = X_T + κ Y_T`, and `S_T` is
the sum of a variable measurable at time `0` and of the compensated integral of
`e^{−(T − s)} h₀(e)`. The jump integrand `V` of `R_T` satisfies
`e^{−(T − s)} V_s = h₀ − 2κ U_s`, so the rate for the weighted jump integrand of a Lipschitz
function applies to `U = (h₀ − e^{−(T − s)} V_s) / (2κ)`.

## Main statements

* `SolutionS.cellDefect_uFib_nlTerm_le` — the bound.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.Law
  LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability

universe u v w

/-! ### One-coordinate classes -/

section Coordinate

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- The first coordinate, as a linear isometry from `L²(ν; ℝ¹)` to `L²(ν)`. -/
noncomputable def coordLp (ν : Measure E) : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν where
  toLinearMap := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).compLpL 2 ν).toLinearMap
  norm_map' u := by
    change ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).compLp u‖ = ‖u‖
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).coeFn_compLp u] with e he
    rw [he]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- The isometry reads the first coordinate, almost everywhere. -/
theorem coeFn_coordLp (u : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    coordLp ν u =ᵐ[ν] fun e => u e 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).coeFn_compLp u

/-- The class of the coordinate of `h₀` has the norm of `h₀`. -/
theorem norm_toLp_coord_floor (h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν) :
    ‖(memLp_coord_floor h₀).toLp fun e => h₀ e 0‖ = ‖h₀‖ := by
  rw [← (coordLp ν).norm_map h₀]
  exact congrArg _ (Lp.ext ((MemLp.coeFn_toLp _).trans (coeFn_coordLp h₀).symm))

end Coordinate

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T κ : ℝ} {g : ℝ → ℝ}
  {h₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 ν} {ξ₀ : Fin 1 → Ω → ℝ}
  {X : Fin 1 → ℝ → Ω → ℝ} {Y : Fin 1 → ℝ → Ω → ℝ} {Z : Fin 1 → ℝ → Ω → Fin d → ℝ}
  {U : Fin 1 → ℝ → Ω → E → ℝ} {γ : Fin 1 → ℝ → Ω → E → ℝ}

/-- **The cell defect of the jump integrand of the scalar feedback system** is at most
`‖h₀‖² (T / N) / (4 κ²)`, for `κ > 0`, a continuous nondecreasing `g` and every horizon `T > 0`,
every solution in the class `𝒮` over a filtration `ℱ` with a witness `𝒲`, and every number `N`
of steps. The diffusion floor is zero and the initial datum is arbitrary. -/
theorem SolutionS.cellDefect_uFib_nlTerm_le (𝒲 : D.CrossWitness ℱ)
    (h : SolutionS D ℱ hℱW hℱN T (nlTermCoeffs ν κ g 0 h₀) ξ₀ X Y Z U γ) (hT : 0 < T)
    (hκ : 0 < κ) (hgm : Monotone g) (hgc : Continuous g) (N : ℕ) :
    cellDefect ℱ P T N (uFib ν U)
      ≤ ENNReal.ofReal (‖h₀‖ ^ 2 * (T / N) / (4 * κ ^ 2)) := by
  have hU := h.toPaperWeakSolution.toPaperWeakTuple
  obtain ⟨hX0, hY0, hX02, hY02⟩ := h.initial_nlTerm hT
  obtain ⟨I, Z', J, V, hI, hJ, hV, hS, hR⟩ := h.exists_nlTerm_representation hT hκ.ne'
  set c : ℝ → ℝ := fun s => Real.exp (-(T - s)) with hc
  have hcm : MonotoneOn c (Set.Icc 0 T) := fun s _ t _ hst =>
    Real.exp_le_exp.mpr (by linarith)
  have hcT : c T = 1 := by simp [hc]
  have hc0 : 0 ≤ c 0 := (Real.exp_pos _).le
  have hκ' : κ ≠ 0 := hκ.ne'
  -- the Brownian part of `S_T` vanishes
  have hBz : Brownian.Multidim.MultidimBrownianMotion.vectorIntegral D.W hℱW I =ᵐ[P] 0 := by
    have hz : ∀ j, (I j).integral (D.W.W j) (hℱW j) =ᵐ[P] 0 := fun j => by
      have hf : (I j).toFun = fun _ _ => 0 := funext fun ω => funext fun s => by
        by_cases hs : s ∈ Set.Icc 0 T
        · rw [hI j ω s hs]
          simp
        · exact (I j).vanishing ω s hs
      have e : I j = Brownian.Ito.HorizonIntegrand.zero P ℱ T := by
        generalize I j = G at hf
        cases G
        simp only at hf
        subst hf
        rfl
      rw [e]
      exact Brownian.Ito.HorizonIntegrand.integral_zero (D.W.W j) (hℱW j) hT
    filter_upwards [ae_all_iff.mpr hz] with ω hω
    exact Finset.sum_eq_zero fun j _ => hω j
  have hBm : AEStronglyMeasurable[ℱ 0]
      (Brownian.Multidim.MultidimBrownianMotion.vectorIntegral D.W hℱW I) P :=
    ⟨0, stronglyMeasurable_zero, hBz⟩
  have hB2 : MemLp (Brownian.Multidim.MultidimBrownianMotion.vectorIntegral D.W hℱW I) 2 P :=
    Brownian.Multidim.MultidimBrownianMotion.memLp_vectorIntegral D.W hℱW I
  have hS0m : StronglyMeasurable[ℱ 0] fun ω => Real.exp (-T) * (X 0 0 ω + κ * Y 0 0 ω) :=
    ((hX0.add (hY0.const_mul κ)).const_mul (Real.exp (-T))).stronglyMeasurable
  have hR0m : StronglyMeasurable[ℱ 0] fun ω => Real.exp T * (X 0 0 ω - κ * Y 0 0 ω) :=
    ((hX0.sub (hY0.const_mul κ)).const_mul (Real.exp T)).stronglyMeasurable
  have hrep : (fun ω => reflectedMap κ g (X 0 T ω + κ * Y 0 T ω)) =ᵐ[P] fun ω =>
      Real.exp T * (X 0 0 ω - κ * Y 0 0 ω)
        + Driver.LevyDriver.jointIntegral hℱW hℱN Z' V ω :=
    (h.reflectedMap_terminal hT hκ.le hgm hgc).trans hR
  -- the jump integrand as an affine function of the weighted integrand of `R_T`
  have hUV : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      coordLp ν (uFib ν U ω s) =ᵐ[ν] fun e => -(1 / (2 * κ)) * (c s * V.toFun ω s e)
        + ((1 / (2 * κ)) • coordLp ν h₀ : Lp ℝ 2 ν) e := by
    filter_upwards [Measure.ae_ae_of_ae_prod hV, h.ae_ae_memLp_jump_nlTerm hT] with ω h1 h2
    filter_upwards [Measure.ae_ae_of_ae_prod h1, h2] with s h3 h4
    filter_upwards [h3, coeFn_coordLp (uFib ν U ω s), coeFn_uLift h4,
      Lp.coeFn_smul (1 / (2 * κ)) (coordLp ν h₀), coeFn_coordLp h₀] with e e1 e2 e3 e4 e5
    rw [e2, uFib, e3, e4, Pi.smul_apply, e5, smul_eq_mul]
    simp only [hc] at *
    rw [e1]
    field_simp
    ring
  have key := BSDEJ.HilbertCell.cellDefect_le_of_ae_eq_affine hℱW hℱN 𝒲 hT
    (memLp_coord_floor h₀) hJ
    (ℓ := fun ω => Real.exp (-T) * (X 0 0 ω + κ * Y 0 0 ω)
      + Brownian.Multidim.MultidimBrownianMotion.vectorIntegral D.W hℱW I ω)
    (hS0m.aestronglyMeasurable.add hBm)
    (((hX02.add (hY02.const_mul κ)).const_mul _).add hB2)
    (hS.trans (Eventually.of_forall fun ω => (add_assoc _ _ _).symm))
    (lipschitzWith_reflectedMap hκ.le hgm hgc) hR0m.aestronglyMeasurable
    ((hX02.sub (hY02.const_mul κ)).const_mul _) hrep hc0 hcm hc0 hcm
    hUV N
  rw [BSDEJ.HilbertCell.cellDefect_linearIsometry_comp hT.le
    (stronglyMeasurable_uFib_of_tuple hU) (uFib_energy_lt_top hU) (coordLp ν) N] at key
  refine (show _ ≤ _ from key).trans (le_of_eq (congrArg _ ?_))
  change (-(1 / (2 * κ))) ^ 2 * (((1 : ℝ≥0) * (c T * c T) * _) ^ 2 * (T / N)) = _
  rw [norm_toLp_coord_floor, hcT, NNReal.coe_one]
  field_simp
  ring

end APosteriori
