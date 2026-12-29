/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Existence.CoeffBorel
import MVFBSDEJ.WellPosedness.Existence.OriginBound
import MVFBSDEJ.WellPosedness.System.CrossEval
import MVFBSDEJ.WellPosedness.System.Perturbation
import MVFBSDEJ.WellPosedness.System.SolvesMemLp

/-!
# Comparison of a solution with uncoupled linear equations

Let `Θ' = (X', Y', Z', U')` be given by a linear forward equation for `X'` with coefficients
`(b, σ, η)` and a linear backward equation for `(Y', Z', U')` with drift `f` and terminal value `ζ`,
with no relation between the integrands and `Θ'`. Then `Θ'` solves the system (1.1) with the
coefficients `C` and with the forcing given by the residuals `b − b(·, Θ')`, …, `ζ − g(X'_T)`, and
the stability estimate bounds the distance of `Θ'` to a solution by the size of these residuals.

## Main statements

* `solvesForced_of_linear` — linear legs solve the forced system.
* `Solves.supSize_sub_linear_le` — the distance to a solution.
* `sum_energy_le_of_ae_le` — the energies of a family from a bound at almost every time.
-/

open MeasureTheory Filter MVFBSDEJ.Law
open scoped ENNReal NNReal

namespace MVFBSDEJ.WellPosedness.System

open MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
open MVFBSDEJ.WellPosedness.Existence LevyStochCalc LevyStochCalc.Probability
  LevyStochCalc.BSDEJ.Solves

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}

omit [IsProbabilityMeasure P] in
/-- The difference of two integrands of finite energy has finite energy. -/
theorem energy_sub_ne_top {a b : Ω → ℝ → ℝ} (ham : Measurable (Function.uncurry a))
    (hbm : Measurable (Function.uncurry b)) (ha : Brownian.Ito.energy P T a ≠ ⊤)
    (hb : Brownian.Ito.energy P T b ≠ ⊤) :
    Brownian.Ito.energy P T (fun ω s => a ω s - b ω s) ≠ ⊤ := by
  have h := Brownian.Ito.energy_add_ne_top (H₂ := fun ω s => -1 * b ω s) ham (hbm.const_mul (-1)) ha
    (Brownian.Ito.energy_const_mul_ne_top hbm hb (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

variable [SigmaFinite ν]

omit [IsProbabilityMeasure P] in
/-- The difference of two marked integrands of finite marked energy has finite marked energy. -/
theorem markedEnergy_sub_ne_top {a b : Ω → ℝ → E → ℝ}
    (ham : Measurable fun p : Ω × ℝ × E => a p.1 p.2.1 p.2.2)
    (hbm : Measurable fun p : Ω × ℝ × E => b p.1 p.2.1 p.2.2)
    (ha : Poisson.Compensated.markedEnergy P ν T a ≠ ⊤)
    (hb : Poisson.Compensated.markedEnergy P ν T b ≠ ⊤) :
    Poisson.Compensated.markedEnergy P ν T (fun ω s e => a ω s e - b ω s e) ≠ ⊤ := by
  have hb' : Poisson.Compensated.markedEnergy P ν T (fun ω s e => -1 * b ω s e) ≠ ⊤ := by
    simpa [Poisson.Compensated.markedEnergy] using hb
  have h := Poisson.Compensated.markedEnergy_add_ne_top ham (hbm.const_mul (-1)) ha hb'
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

/-- **The energies on `[0, T]` of four families of integrands** — a drift, a diffusion, a jump
integrand and a driver — are at most the integral of any bound, at almost every time, for the
expected sum of their squares. -/
theorem sum_energy_le_of_ae_le {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [Fintype ζ]
    {x : ι → Ω → ℝ → ℝ} {z : ι → κ → Ω → ℝ → ℝ} {u : ι → Ω → ℝ → E → ℝ} {y : ζ → Ω → ℝ → ℝ}
    (hx : ∀ i, Measurable (Function.uncurry (x i)))
    (hz : ∀ i j, Measurable (Function.uncurry (z i j)))
    (hu : ∀ i, Measurable fun p : Ω × ℝ × E => u i p.1 p.2.1 p.2.2)
    (hy : ∀ k, Measurable (Function.uncurry (y k))) {F : ℝ → ℝ≥0∞}
    (hF : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∫⁻ ω, (esq (fun i => x i ω s) + ∑ i, esq (fun j => z i j ω s)
        + ∑ i, ∫⁻ e, (‖u i ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν + esq (fun k => y k ω s)) ∂P ≤ F s) :
    ∑ i, Brownian.Ito.energy P T (x i) + ∑ i, ∑ j, Brownian.Ito.energy P T (z i j)
        + ∑ i, Poisson.Compensated.markedEnergy P ν T (u i) + ∑ k, Brownian.Ito.energy P T (y k)
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, F s := by
  have hAm := measurable_sampleEnergy_add (P := P) (ν := ν) (x := x) (z := z) (u := u) hx hz hu
  calc _ = ∫⁻ s in Set.Icc (0 : ℝ) T, (sampleEnergy P x s + ∑ i, sampleEnergy P (z i) s
          + markedSampleEnergy P ν u s + sampleEnergy P y s) := by
        rw [lintegral_add_left hAm, lintegral_sampleEnergy_add (P := P) (ν := ν) (x := x) (z := z)
          (u := u) hx hz hu T, lintegral_sampleEnergy hy T]
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hF] with s hs
        refine le_trans ?_ hs
        calc _ ≤ ∫⁻ ω, esq (fun i => x i ω s) ∂P + ∫⁻ ω, ∑ i, esq (fun j => z i j ω s) ∂P
              + ∫⁻ ω, ∑ i, ∫⁻ e, (‖u i ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P
              + ∫⁻ ω, esq (fun k => y k ω s) ∂P := by
              gcongr
              · exact le_lintegral_finsetSum _ _
              · exact (Finset.sum_le_sum fun i _ => le_lintegral_finsetSum _ _).trans
                  (le_lintegral_finsetSum _ _)
              · exact le_lintegral_finsetSum _ _
              · exact le_lintegral_finsetSum _ _
          _ ≤ _ := (add_le_add (add_le_add (le_lintegral_add _ _) le_rfl) le_rfl).trans
              ((add_le_add (le_lintegral_add _ _) le_rfl).trans (le_lintegral_add _ _))

variable [MeasurableSpace.CountablyGenerated E] {n m d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {C : Coeffs ν n m d}
  {ξ₀ x₀ : Fin n → Ω → ℝ} {X X' : Fin n → ℝ → Ω → ℝ} {Y Y' : Fin m → ℝ → Ω → ℝ}
  {Z Z' : Fin m → ℝ → Ω → Fin d → ℝ} {U U' : Fin m → ℝ → Ω → E → ℝ}
  {γ : Fin n → ℝ → Ω → E → ℝ} {b : Fin n → Ω → ℝ → ℝ} {σ : Fin n → ℝ → Ω → Fin d → ℝ}
  {η : Fin n → ℝ → Ω → E → ℝ} {f : Fin m → Ω → ℝ → ℝ} {ζ : Fin m → Ω → ℝ}
  {L cG α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}

/-- **Linear equations solve the forced system.** A linear forward equation for `X'` and a linear
backward equation for `(Y', Z', U')` solve the system (1.1) with the coefficients `C` forced by the
residuals of the integrands and of the terminal value. -/
theorem solvesForced_of_linear
    (hX : ∀ i, LinearFSDEJ D ℱ hℱW hℱN T (x₀ i) (b i) (X' i) (σ i) (η i))
    (hY : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (ζ k) (f k) (Y' k) (Z' k) (U' k))
    (hC : CoeffBorel T C) (hg : ∀ ρ, Measurable fun x => C.g x ρ) (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hL : DiagonalLipschitz ℱ P T L C) (horig : ∫⁻ s in Set.Icc (0 : ℝ) T, originSq C s ≠ ⊤)
    (hζm : ∀ k, StronglyMeasurable[ℱ T] (ζ k))
    (hζ : ∀ k, MemLp (fun ω => ζ k ω - terminalVal P T C X' k ω) 2 P) :
    SolvesForced D ℱ hℱW hℱN T 1 C x₀
      (fun i ω s => b i ω s - driftProc P T C X' Y' Z' U' i ω s)
      (fun i s ω j => σ i s ω j - diffusionProc P T C X' Y' Z' U' i s ω j)
      (fun i s ω e => η i s ω e - jumpProc T (coeffJump P T C X' Y' Z' U') i s ω e)
      (fun k ω s => f k ω s - driverProc P T C X' Y' Z' U' k ω s)
      (fun k ω => ζ k ω - terminalVal P T C X' k ω) X' Y' Z' U' (coeffJump P T C X' Y' Z' U') := by
  have hΘ := ProgTuple.of_legs hX hY
  have hcr := hC.crossEval hΘ
  have hXe : ∀ i, Brownian.Ito.energy P T (fun ω s => X' i s ω) ≠ ⊤ := fun i =>
    (energy_le_of_biSup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (((hX i).linearBSDEJ hT.le).lintegral_biSup_sq_lt_top 𝒲 hℱ0 hnull hT))).ne
  have hYe : ∀ k, Brownian.Ito.energy P T (fun ω s => Y' k s ω) ≠ ⊤ := fun k =>
    (energy_le_of_biSup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hY k).lintegral_biSup_sq_lt_top 𝒲 hℱ0 hnull hT))).ne
  have hfin := ((hΘ.coeffEnergy_le hXe hYe hcr hL).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.sum_lt_top.mpr fun i _ => (hXe i).lt_top, ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun k _ => (hYe k).lt_top,
          ENNReal.sum_lt_top.mpr fun k _ => ENNReal.sum_lt_top.mpr fun j _ =>
            ((hY k).Z_sq j).lt_top⟩, ENNReal.sum_lt_top.mpr fun k _ => (hY k).U_sq.lt_top⟩⟩),
      ENNReal.mul_lt_top (by norm_num) horig.lt_top⟩)).ne
  simp only [ne_eq, ENNReal.add_eq_top, ENNReal.sum_eq_top, not_or, not_exists, not_and,
    Finset.mem_univ, true_implies] at hfin
  obtain ⟨⟨⟨hb, hσ⟩, hη⟩, hf⟩ := hfin
  exact
  { forcing :=
    { qb_meas := fun i => (hX i).b_meas.sub (hcr.b_meas i)
      qb_prog := fun i => (hX i).b_prog.sub (hcr.b_prog i)
      qb_vanish := fun i ω s hs => by
        simp only [(hX i).b_vanish ω s hs, driftProc, Set.indicator_of_notMem hs, sub_self]
      qb_sq := fun i => energy_sub_ne_top (hX i).b_meas (hcr.b_meas i) (hX i).b_sq (hb i)
      qσ_meas := fun i j => ((hX i).σ_meas j).sub (hcr.σ_meas i j)
      qσ_prog := fun i j => ((hX i).σ_prog j).sub (hcr.σ_prog i j)
      qσ_vanish := fun i ω s hs => by
        funext j
        simp only [(hX i).σ_vanish ω s hs, diffusionProc, Set.indicator_of_notMem hs, sub_self,
          Pi.zero_apply]
      qσ_sq := fun i j => energy_sub_ne_top ((hX i).σ_meas j) (hcr.σ_meas i j) ((hX i).σ_sq j)
        (hσ i j)
      qh_meas := fun i => (hX i).γ_meas.sub (hcr.h_meas i)
      qh_prog := fun i => by
        simpa only [neg_one_mul, ← sub_eq_add_neg] using
          Poisson.Compensated.markedProgressivelyMeasurable_add (hX i).γ_prog
            (Poisson.Compensated.markedProgressivelyMeasurable_const_mul (hcr.h_prog i) (-1))
      qh_vanish := fun i ω s e hs => by
        simp only [(hX i).γ_vanish ω s e hs, jumpProc, Set.indicator_of_notMem hs, sub_self]
      qh_sq := fun i => markedEnergy_sub_ne_top (hX i).γ_meas (hcr.h_meas i) (hX i).γ_sq (hη i)
      qf_meas := fun k => (hY k).φ_meas.sub (hcr.f_meas k)
      qf_prog := fun k => (hY k).φ_prog.sub (hcr.f_prog k)
      qf_vanish := fun k ω s hs => by
        simp only [(hY k).φ_vanish ω s hs, driverProc, Set.indicator_of_notMem hs, sub_self]
      qf_sq := fun k => energy_sub_ne_top (hY k).φ_meas (hcr.f_meas k) (hY k).φ_sq (hf k)
      qg_meas := fun k => (hζm k).sub
        (stronglyMeasurable_terminalVal hg (fun i => (hX i).X_adapted T) k)
      qg_sq := hζ }
    jump_rep := hcr.jump_rep
    fwd := fun i => by convert hX i using 1 <;> ext <;> ring
    bwd := fun k => by convert hY k using 1 <;> ext <;> ring }

/-- **The distance of a solution to linear equations** is at most the stability constant times the
size of the differences of the initial values and of the residuals of the linear equations. -/
theorem Solves.supSize_sub_linear_le (h : Solves D ℱ hℱW hℱN T C ξ₀ X Y Z U γ)
    (hX : ∀ i, LinearFSDEJ D ℱ hℱW hℱN T (x₀ i) (b i) (X' i) (σ i) (η i))
    (hY : ∀ k, LinearBSDEJ D ℱ hℱW hℱN T (ζ k) (f k) (Y' k) (Z' k) (U' k))
    (hC : CoeffBorel T C) (hg : ∀ ρ, Measurable fun x => C.g x ρ) (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hL : DiagonalLipschitz ℱ P T L C) (horig : ∫⁻ s in Set.Icc (0 : ℝ) T, originSq C s ≠ ⊤)
    (hζm : ∀ k, StronglyMeasurable[ℱ T] (ζ k))
    (hζ : ∀ k, MemLp (fun ω => ζ k ω - terminalVal P T C X' k ω) 2 P)
    (hLT : TerminalLipschitz ℱ P T L C.g) (hcG : 0 ≤ cG)
    (hGf : n ≤ m → GCoerciveForward (GX G) cG) (hGb : m ≤ n → GCoerciveBackward (GX G) cG)
    (hconst : Constants n m α β₁ β₂) (hM : DiagonalMonotone ℱ P T G β₁ β₂ C)
    (hMT : TerminalMonotone ℱ P T G α C.g) :
    supSize P ν T (fun i t ω => X i t ω - X' i t ω) (fun k t ω => Y k t ω - Y' k t ω)
        (fun k t ω j => Z k t ω j - Z' k t ω j) (fun k t ω e => U k t ω e - U' k t ω e)
      ≤ ENNReal.ofReal (aprioriConst T (10 * L ^ 2) (4 * L ^ 2) ‖GX G‖ cG α β₁ β₂ 1)
        * dataSize P ν T (fun i ω => ξ₀ i ω - x₀ i ω)
          (fun i ω s => driftProc P T C X' Y' Z' U' i ω s - b i ω s)
          (fun i s ω j => diffusionProc P T C X' Y' Z' U' i s ω j - σ i s ω j)
          (fun i s ω e => jumpProc T (coeffJump P T C X' Y' Z' U') i s ω e - η i s ω e)
          (fun k ω s => driverProc P T C X' Y' Z' U' k ω s - f k ω s)
          (fun k ω => terminalVal P T C X' k ω - ζ k ω) := by
  have h' := h.supSize_sub_le (solvesForced_of_linear hX hY hC hg 𝒲 hℱ0 hnull hT hL horig hζm hζ)
    𝒲 hℱ0 hnull hT one_pos le_rfl le_rfl hL hLT hcG hGf hGb hconst hM hMT
  simpa only [Pi.zero_apply, zero_sub, neg_sub] using h'

end MVFBSDEJ.WellPosedness.System
