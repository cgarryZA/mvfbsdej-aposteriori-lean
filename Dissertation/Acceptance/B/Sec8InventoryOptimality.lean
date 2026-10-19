/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.PaperSpec.B.Sec9Control
import Dissertation.Acceptance.B.Sec8Inventory
import Dissertation.Aposteriori.InventoryContinuous
import Dissertation.WellPosedness.BrownianPoisson.ItoLevy
import LevyStochCalc.Ito.SecondMomentBilinear
import LevyStochCalc.Brownian.ItoZero
import LevyStochCalc.Poisson.CompensatedPullOut
import LevyStochCalc.Poisson.CompensatedRange
import LevyStochCalc.Probability.ProgressiveCadlag

/-!
# The Pontryagin verification of the inventory benchmark, §8.2.4: proofs

Let `(X, Y, Z, U)` solve the inventory benchmark, so that the adjoint `Y` solves
`Y_t = Q_T (X_T − m_T) + Q̄_T m_T + ∫_t^T (−κ Y − ā 𝔼Y + Q (X − m) + Q̄ m) ds − ∫ Z dW − ∫ U dÑ`,
`m = 𝔼X`, and let `dx_t = ∫_0^t (−κ dx − ā 𝔼 dx + du) ds` be the variation of the state under
a square-integrable progressive variation `du` of the control `u = −Y/R`. The objective
`J = 𝔼[∫_0^T (Q (X − m)² + Q̄ m² + R u²) dt + Q_T (X_T − m_T)² + Q̄_T m_T²]` expands as
`J(X + dx, u + du) = J(X, u) + J(dx, du) + 2K` with the bilinear cross term `K`.

The variation is an Itô–Lévy process with no martingale part, so the bilinear second-moment
formula gives `𝔼[dx_T Y_T] = ∫_0^T 𝔼[Y g − dx f] ds` with `g` the drift of `dx` and `f` the
driver. Centring the cross term and `R u = −Y` give
`K = ∫_0^T h + 𝔼[dx_T Y_T]` with `h = 𝔼[(Q (X − m) + Q̄ m) dx − Y du]`, and the mean-field terms
of `𝔼[Y g − dx f]` cancel, leaving `−h`; hence `K = 0` and `J(X + dx, u + du) − J(X, u) =
J(dx, du) ≥ 0`. The time integrands are integrable because every process involved, and the
means `m` and `𝔼 dx`, are in `L²(P ⊗ dt)` on `[0, T]`.

## Main statements

* `Dissertation.Acceptance.B.integral_mul_terminal_ode` — `𝔼[x_T Y_T]` for a backward solution
  `Y` and a process `x` of the form `∫_0^t g`.
* `Dissertation.Acceptance.B.inventoryCost_add` — the expansion of the objective at a sum.
* `Dissertation.Acceptance.B.sec8_inventory_optimality` — the verification, and
  `sec8_inventory_optimality_hypotheses` — its hypotheses can be met.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Dissertation.Acceptance.B

open LevyStochCalc

universe u v w

section ODE

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}

/-- A process `x_t = ∫_0^t g`, frozen after `T`, is an Itô–Lévy process with drift `g 𝟙_{[0,T]}`
and no martingale part. -/
theorem isItoLevyProcess_ode {T : ℝ} (hT : 0 < T) {x g : ℝ → Ω → ℝ}
    (hxm : Measurable (Function.uncurry x))
    (hx : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, x t ω = ∫ s in Set.Icc (0 : ℝ) t, g s ω) :
    Ito.Setting.IsItoLevyProcess D.W D.N ℱ hℱW hℱN (BSDEJ.Solves.clampT T x) 0
      (fun s ω => (Set.Icc 0 T).indicator (fun s => g s ω) s) 0 (fun _ _ _ => 0) where
  measurable_path := hxm.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
  σ_meas := fun _ => measurable_const
  σ_prog := fun _ => Probability.progressivelyMeasurable_const ℱ 0
  σ_sq := fun _ _ _ => by simp
  γ_meas := measurable_const
  γ_prog := Poisson.Compensated.markedProgressivelyMeasurable_zero ℱ
  γ_sq := fun _ _ => by simp
  decomposition := by
    intro t ht
    have hW := fun j : Fin d => Brownian.Ito.stochasticIntegralBrownian_ae_zero (D.W.W j) ℱ
      (hℱW j) measurable_const (Probability.progressivelyMeasurable_const ℱ 0)
      (fun _ _ => by simp) t
    have hN := Poisson.Compensated.stochasticIntegral_ae_zero_of_vanishing D.N hℱN
      (fun (_ : Ω) (_ : ℝ) (_ : E) => (0 : ℝ)) measurable_const
      (Poisson.Compensated.markedProgressivelyMeasurable_zero ℱ)
      (fun _ _ => by simp [Poisson.Compensated.markedEnergy]) ht (fun _ _ _ _ => rfl)
    filter_upwards [hx, ae_all_iff.mpr hW, hN] with ω hω hWω hNω
    have hmT : min t T ∈ Set.Icc (0 : ℝ) T := ⟨le_min ht hT.le, min_le_right _ _⟩
    have hWs : D.W.stochasticIntegral ℱ hℱW 0 (fun _ => measurable_const)
        (fun _ => Probability.progressivelyMeasurable_const ℱ 0) (fun _ _ _ => by simp) t ω
        = 0 := Finset.sum_eq_zero fun j _ => hWω j
    rw [hWs, hNω, BSDEJ.Solves.clampT, hω _ hmT, setIntegral_indicator measurableSet_Icc,
      Set.Icc_inter_Icc]
    simp

/-- A deterministic measurable function of time is a progressively measurable process. -/
theorem progressivelyMeasurable_of_time {f : ℝ → ℝ} (hf : Measurable f) :
    Probability.ProgressivelyMeasurable ℱ fun (_ : Ω) s => f s := fun t =>
  ((hf.indicator measurableSet_Iic).comp (@measurable_snd Ω ℝ (ℱ t) _)).stronglyMeasurable

/-- The pairing of a solution `(Y, Z, U)` of a linear backward equation with drift `φ` and a
process `x_t = ∫_0^t g` vanishing at `0`: `𝔼[x_T Y_T] = ∫_0^T 𝔼[−x_s φ_s + Y_s g_s] ds`. -/
theorem integral_mul_terminal_ode (𝒲 : D.CrossWitness ℱ) {T : ℝ} (hT : 0 < T)
    {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → Fin d → ℝ}
    {U : ℝ → Ω → E → ℝ}
    (hY : WellPosedness.BrownianPoisson.LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U)
    {x g : ℝ → Ω → ℝ} (hxm : Measurable (Function.uncurry x))
    (hgp : Probability.ProgressivelyMeasurable ℱ fun ω s => g s ω)
    (hgq : Brownian.Ito.energy P T (fun ω s => g s ω) ≠ ⊤)
    (hx : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, x t ω = ∫ s in Set.Icc (0 : ℝ) t, g s ω) :
    ∫ ω, x T ω * Y T ω ∂P
      = ∫ s in Set.Icc (0 : ℝ) T, ∫ ω, x s ω * -φ ω s + Y s ω * g s ω ∂P := by
  have h1 := isItoLevyProcess_ode (D := D) (hℱW := hℱW) (hℱN := hℱN) hT hxm hx
  have hgm : Measurable (Function.uncurry fun ω s => g s ω) := hgp.measurable_uncurry
  set b : ℝ → Ω → ℝ := fun s ω => (Set.Icc 0 T).indicator (fun s => g s ω) s with hb
  have hbv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → b s ω = 0 := fun ω s hs =>
    Set.indicator_of_notMem hs _
  have hbm : Measurable (Function.uncurry fun ω s => b s ω) := by
    have : (Function.uncurry fun ω s => b s ω)
        = (Prod.snd ⁻¹' Set.Icc (0 : ℝ) T).indicator (Function.uncurry fun ω s => g s ω) := by
      funext p
      simp [hb, Set.indicator, Function.uncurry]
    rw [this]
    exact hgm.indicator (measurable_snd measurableSet_Icc)
  have hbp : Probability.ProgressivelyMeasurable ℱ fun ω s => b s ω := by
    have : (fun ω s => b s ω) = fun ω s => g s ω * (Set.Icc (0 : ℝ) T).indicator 1 s := by
      funext ω s
      simp [hb, Set.indicator]
    rw [this]
    exact hgp.mul (progressivelyMeasurable_of_time (measurable_one.indicator measurableSet_Icc))
  have hbe : Brownian.Ito.energy P T (fun ω s => b s ω) ≠ ⊤ := by
    refine ne_of_eq_of_ne ?_ hgq
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp [hb, Set.indicator_of_mem hs]
  have key := Ito.SecondMoment.integral_mul_eq_of_isItoLevyProcess h1
    (hY.isItoLevyProcess_clampT hT) 𝒲 stronglyMeasurable_const MemLp.zero hbm hbp
    (fun T' _ => BSDEJ.Solves.drift_sq_int_global (b := fun ω s => b s ω) hbv hbe T')
    hY.stronglyMeasurable_initial (hY.memLp_initial hT.le) hY.φ_meas.neg
    (continuous_neg.comp_progressivelyMeasurable neg_zero hY.φ_prog)
    (fun T' _ => BSDEJ.Solves.neg_drift_sq_int_global hY.φ_vanish hY.φ_sq T') hT
  simp only [BSDEJ.Solves.clampT, min_self, Pi.zero_apply, zero_mul, integral_zero,
    zero_add, add_zero, Finset.sum_const_zero] at key
  rw [key]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  simp only [min_eq_left hs.2, hb, Set.indicator_of_mem hs]

end ODE

section Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The quadratic objective at a sum of square-integrable states and controls:
`𝔼[Q (x + y − 𝔼(x + y))² + Q̄ (𝔼(x + y))² + R (c + d)²]` is the sum of the two objectives plus
twice the bilinear cross term. -/
theorem integral_quad_add {x y c d : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P)
    (hc : MemLp c 2 P) (hd : MemLp d 2 P) (Q Qb R : ℝ) :
    ∫ ω, Q * (x ω + y ω - ∫ w, (x w + y w) ∂P) ^ 2 + Qb * (∫ w, (x w + y w) ∂P) ^ 2
        + R * (c ω + d ω) ^ 2 ∂P
      = (∫ ω, Q * (x ω - ∫ w, x w ∂P) ^ 2 + Qb * (∫ w, x w ∂P) ^ 2 + R * c ω ^ 2 ∂P)
        + (∫ ω, Q * (y ω - ∫ w, y w ∂P) ^ 2 + Qb * (∫ w, y w ∂P) ^ 2 + R * d ω ^ 2 ∂P)
        + 2 * ∫ ω, Q * (x ω - ∫ w, x w ∂P) * (y ω - ∫ w, y w ∂P)
            + Qb * (∫ w, x w ∂P) * (∫ w, y w ∂P) + R * c ω * d ω ∂P := by
  rw [integral_add (hx.integrable one_le_two) (hy.integrable one_le_two)]
  set mx := ∫ w, x w ∂P
  set my := ∫ w, y w ∂P
  have hx' : MemLp (fun ω => x ω - mx) 2 P := hx.sub (memLp_const mx)
  have hy' : MemLp (fun ω => y ω - my) 2 P := hy.sub (memLp_const my)
  have iA : Integrable (fun ω => Q * (x ω - mx) ^ 2 + Qb * mx ^ 2 + R * c ω ^ 2) P :=
    ((hx'.integrable_sq.const_mul Q).add (integrable_const _)).add (hc.integrable_sq.const_mul R)
  have iB : Integrable (fun ω => Q * (y ω - my) ^ 2 + Qb * my ^ 2 + R * d ω ^ 2) P :=
    ((hy'.integrable_sq.const_mul Q).add (integrable_const _)).add (hd.integrable_sq.const_mul R)
  have iK : Integrable (fun ω => Q * (x ω - mx) * (y ω - my) + Qb * mx * my + R * c ω * d ω) P :=
    (((hx'.integrable_mul hy').const_mul Q).congr (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply]; ring)).add (integrable_const _) |>.add
      (((hc.integrable_mul hd).const_mul R).congr (Eventually.of_forall fun ω => by
        simp only [Pi.mul_apply]; ring))
  rw [← integral_const_mul, ← integral_add iA iB]
  refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
    (integral_add (iA.add iB) (iK.const_mul 2))
  ring

/-- The objective of §8.2.4 at a sum of states and controls is the sum of the two objectives plus
twice the bilinear cross term, for states square integrable at every time of `[0, T]`, controls
square integrable at almost every time, and integrable time integrands. -/
theorem inventoryCost_add {T R Q Qbar QT QbarT : ℝ} (hT : 0 ≤ T) {A B a b : ℝ → Ω → ℝ}
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) T, MemLp (A t) 2 P)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, MemLp (B t) 2 P)
    (ha : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), MemLp (a t) 2 P)
    (hb : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), MemLp (b t) 2 P)
    (iA : IntegrableOn (fun t => ∫ ω, Q * (A t ω - ∫ w, A t w ∂P) ^ 2
      + Qbar * (∫ w, A t w ∂P) ^ 2 + R * a t ω ^ 2 ∂P) (Set.Icc 0 T))
    (iB : IntegrableOn (fun t => ∫ ω, Q * (B t ω - ∫ w, B t w ∂P) ^ 2
      + Qbar * (∫ w, B t w ∂P) ^ 2 + R * b t ω ^ 2 ∂P) (Set.Icc 0 T))
    (iK : IntegrableOn (fun t => ∫ ω, Q * (A t ω - ∫ w, A t w ∂P) * (B t ω - ∫ w, B t w ∂P)
      + Qbar * (∫ w, A t w ∂P) * (∫ w, B t w ∂P) + R * a t ω * b t ω ∂P) (Set.Icc 0 T)) :
    PaperSpec.B.inventoryCost P T R Q Qbar QT QbarT (fun t ω => A t ω + B t ω)
        (fun t ω => a t ω + b t ω)
      = PaperSpec.B.inventoryCost P T R Q Qbar QT QbarT A a
        + PaperSpec.B.inventoryCost P T R Q Qbar QT QbarT B b
        + 2 * ((∫ t in Set.Icc (0 : ℝ) T, ∫ ω, Q * (A t ω - ∫ w, A t w ∂P)
              * (B t ω - ∫ w, B t w ∂P) + Qbar * (∫ w, A t w ∂P) * (∫ w, B t w ∂P)
              + R * a t ω * b t ω ∂P)
          + ∫ ω, QT * (A T ω - ∫ w, A T w ∂P) * (B T ω - ∫ w, B T w ∂P)
              + QbarT * (∫ w, A T w ∂P) * (∫ w, B T w ∂P) ∂P) := by
  have hTm : T ∈ Set.Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hrun : ∫ t in Set.Icc (0 : ℝ) T, ∫ ω, Q * (A t ω + B t ω - ∫ w, (A t w + B t w) ∂P) ^ 2
        + Qbar * (∫ w, (A t w + B t w) ∂P) ^ 2 + R * (a t ω + b t ω) ^ 2 ∂P
      = ∫ t in Set.Icc (0 : ℝ) T, ((∫ ω, Q * (A t ω - ∫ w, A t w ∂P) ^ 2
          + Qbar * (∫ w, A t w ∂P) ^ 2 + R * a t ω ^ 2 ∂P)
        + (∫ ω, Q * (B t ω - ∫ w, B t w ∂P) ^ 2 + Qbar * (∫ w, B t w ∂P) ^ 2
          + R * b t ω ^ 2 ∂P)
        + 2 * ∫ ω, Q * (A t ω - ∫ w, A t w ∂P) * (B t ω - ∫ w, B t w ∂P)
          + Qbar * (∫ w, A t w ∂P) * (∫ w, B t w ∂P) + R * a t ω * b t ω ∂P) := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have ha' := (ae_restrict_iff' measurableSet_Icc).mp ha
    have hb' := (ae_restrict_iff' measurableSet_Icc).mp hb
    filter_upwards [ha', hb'] with t hat hbt ht
    exact integral_quad_add (hA t ht) (hB t ht) (hat ht) (hbt ht) Q Qbar R
  have hter := integral_quad_add (hA T hTm) (hB T hTm) (MemLp.zero (μ := P))
    (MemLp.zero (μ := P)) QT QbarT 0
  simp only [Pi.zero_apply, add_zero, zero_mul, mul_zero] at hter
  have h1 := integral_add (iA.add iB) (iK.const_mul 2)
  simp only [Pi.add_apply] at h1
  unfold PaperSpec.B.inventoryCost
  rw [hrun, h1, integral_add iA iB, integral_const_mul, hter]
  ring

/-- Jensen's inequality in `L²` for a probability measure: `(𝔼 x)² ≤ 𝔼 x²`. -/
theorem sq_integral_le_integral_sq {x : Ω → ℝ} (hx : MemLp x 2 P) :
    (∫ ω, x ω ∂P) ^ 2 ≤ ∫ ω, x ω ^ 2 ∂P := by
  have h := variance_nonneg x P
  rw [variance_eq_sub hx] at h
  simpa [Pi.pow_apply] using h

/-- Centring the first factor of a pairing: `𝔼[a (x − 𝔼x)(y − 𝔼y) + b 𝔼x 𝔼y]
= 𝔼[(a (x − 𝔼x) + b 𝔼x) y]`. -/
theorem integral_centred_mul {x y : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P) (a b : ℝ) :
    ∫ ω, a * (x ω - ∫ w, x w ∂P) * (y ω - ∫ w, y w ∂P) + b * (∫ w, x w ∂P) * (∫ w, y w ∂P) ∂P
      = ∫ ω, (a * (x ω - ∫ w, x w ∂P) + b * ∫ w, x w ∂P) * y ω ∂P := by
  set mx := ∫ w, x w ∂P with hmx
  set my := ∫ w, y w ∂P with hmy
  have hx' : MemLp (fun ω => x ω - mx) 2 P := hx.sub (memLp_const mx)
  have i1 : Integrable (fun ω => (a * (x ω - mx) + b * mx) * y ω) P :=
    (((hx'.const_mul a).add (memLp_const (b * mx))).integrable_mul hy).congr
      (Eventually.of_forall fun ω => by simp only [Pi.mul_apply, Pi.add_apply])
  have hy' : MemLp (fun ω => y ω - my) 2 P := hy.sub (memLp_const my)
  have hcx : ∫ ω, x ω - mx ∂P = 0 := by
    rw [integral_sub (hx.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hcy : ∫ ω, y ω - my ∂P = 0 := by
    rw [integral_sub (hy.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have i2 : Integrable (fun ω => a * my * (x ω - mx)) P :=
    (hx'.integrable one_le_two).const_mul _
  have i3 : Integrable (fun ω => b * mx * (y ω - my)) P :=
    (hy'.integrable one_le_two).const_mul _
  calc ∫ ω, a * (x ω - mx) * (y ω - my) + b * mx * my ∂P
      = ∫ ω, (a * (x ω - mx) + b * mx) * y ω
          + (a * my * (x ω - mx) + b * mx * (y ω - my)) * -1 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω => by ring)
    _ = ∫ ω, (a * (x ω - mx) + b * mx) * y ω ∂P := by
        have i23 : Integrable (fun ω => (a * my * (x ω - mx) + b * mx * (y ω - my)) * -1) P :=
          (i2.add i3).mul_const _
        rw [integral_add i1 i23, integral_mul_const, integral_add i2 i3,
          integral_const_mul, integral_const_mul, hcx, hcy]
        ring

/-- Averaging out the first factor keeps a jointly measurable function in `L²`:
`p ↦ ∫ f(w, p.2) dP` is in `L²(P ⊗ ν)` when `f` is. -/
theorem memLp_integral_fst {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    {f : Ω × β → ℝ} (hfm : StronglyMeasurable f) (hf : MemLp f 2 (P.prod ν)) :
    MemLp (fun p : Ω × β => ∫ w, f (w, p.2) ∂P) 2 (P.prod ν) := by
  have hgm : StronglyMeasurable fun y => ∫ w, f (w, y) ∂P := hfm.integral_prod_left'
  have hsq : Integrable (fun y => ∫ w, f (w, y) ^ 2 ∂P) ν := hf.integrable_sq.integral_prod_right
  have hsl : ∀ᵐ y ∂ν, MemLp (fun w => f (w, y)) 2 P := by
    filter_upwards [hf.integrable_sq.prod_left_ae] with y hy
    exact (memLp_two_iff_integrable_sq
      (hfm.comp_measurable measurable_prodMk_right).aestronglyMeasurable).mpr hy
  have hg : MemLp (fun y => ∫ w, f (w, y) ∂P) 2 ν := by
    refine (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr
      (hsq.mono' (hgm.aestronglyMeasurable.pow 2) ?_)
    filter_upwards [hsl] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_integral_le_integral_sq hy
  exact hg.comp_measurePreserving measurePreserving_snd

omit [IsProbabilityMeasure P] in
/-- The objective of §8.2.4 depends only on the states and controls on `[0, T]`. -/
theorem inventoryCost_congr {T R Q Qbar QT QbarT : ℝ} (hT : 0 ≤ T) {A A' a a' : ℝ → Ω → ℝ}
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) T, A t = A' t) (ha : ∀ t ∈ Set.Icc (0 : ℝ) T, a t = a' t) :
    PaperSpec.B.inventoryCost P T R Q Qbar QT QbarT A a
      = PaperSpec.B.inventoryCost P T R Q Qbar QT QbarT A' a' := by
  unfold PaperSpec.B.inventoryCost
  rw [hA T ⟨hT, le_rfl⟩]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [hA t ht, ha t ht]

omit [IsProbabilityMeasure P] in
/-- The objective of §8.2.4 is nonnegative for nonnegative weights. -/
theorem inventoryCost_nonneg {T R Q Qbar QT QbarT : ℝ} (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hQbar : 0 ≤ Qbar) (hQT : 0 ≤ QT) (hQbarT : 0 ≤ QbarT) (A a : ℝ → Ω → ℝ) :
    0 ≤ PaperSpec.B.inventoryCost P T R Q Qbar QT QbarT A a := by
  unfold PaperSpec.B.inventoryCost
  refine add_nonneg (setIntegral_nonneg measurableSet_Icc fun t _ =>
    integral_nonneg fun ω => by positivity) (integral_nonneg fun ω => by positivity)

end Expansion

section Energy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

/-- A process with `𝔼 sup_{t ≤ T} |x_t|² < ∞` is square integrable at every time of `[0, T]`. -/
theorem memLp_of_lintegral_biSup {x : ℝ → Ω → ℝ} {t : ℝ} (hxm : AEStronglyMeasurable (x t) P)
    (hq : ∫⁻ ω, ⨆ s ∈ Set.Icc (0 : ℝ) T, ‖x s ω‖ₑ ^ 2 ∂P < ⊤) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    MemLp (x t) 2 P := by
  refine (memLp_two_iff_integrable_sq hxm).mpr ⟨hxm.pow 2, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hq
  rw [enorm_pow]
  exact le_biSup (fun s => ‖x s ω‖ₑ ^ 2) ht

/-- A process with `𝔼 sup_{t ≤ T} |x_t|² < ∞` has finite energy on `[0, T]`. -/
theorem energy_ne_top_of_lintegral_biSup {x : ℝ → Ω → ℝ}
    (hq : ∫⁻ ω, ⨆ s ∈ Set.Icc (0 : ℝ) T, ‖x s ω‖ₑ ^ 2 ∂P < ⊤) :
    Brownian.Ito.energy P T (fun ω s => x s ω) ≠ ⊤ := by
  have hV : volume (Set.Icc (0 : ℝ) T) ≠ ⊤ := measure_Icc_lt_top.ne
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hV hq.ne) ?_
  unfold Brownian.Ito.energy
  rw [← lintegral_const_mul' _ _ hV]
  refine lintegral_mono fun ω => ?_
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, (‖x s ω‖₊ : ℝ≥0∞) ^ 2
      ≤ ∫⁻ _ in Set.Icc (0 : ℝ) T, ⨆ s ∈ Set.Icc (0 : ℝ) T, ‖x s ω‖ₑ ^ 2 :=
        setLIntegral_mono' measurableSet_Icc fun s hs =>
          le_biSup (fun s => ‖x s ω‖ₑ ^ 2) hs
    _ = volume (Set.Icc (0 : ℝ) T) * ⨆ s ∈ Set.Icc (0 : ℝ) T, ‖x s ω‖ₑ ^ 2 := by
        rw [setLIntegral_const, mul_comm]

/-- A jointly measurable process of finite `∫_0^T 𝔼|x_t|² dt` has finite energy on `[0, T]`. -/
theorem energy_ne_top_of_lintegral_swap [SFinite P] {x : ℝ → Ω → ℝ}
    (hxm : Measurable (Function.uncurry fun ω s => x s ω))
    (hq : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P < ⊤) :
    Brownian.Ito.energy P T (fun ω s => x s ω) ≠ ⊤ := by
  unfold Brownian.Ito.energy
  rw [lintegral_lintegral_swap ((hxm.nnnorm.coe_nnreal_ennreal.pow_const 2).aemeasurable)]
  exact hq.ne

/-- A jointly measurable process of finite `∫_0^T 𝔼|x_t|² dt` is square integrable at almost every
time of `[0, T]`. -/
theorem ae_memLp_of_lintegral [SFinite P] {x : ℝ → Ω → ℝ}
    (hxm : Measurable (Function.uncurry fun ω s => x s ω))
    (hq : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P < ⊤) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), MemLp (x t) 2 P := by
  have hm : Measurable fun t => ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P :=
    ((hxm.comp measurable_swap).enorm.pow_const 2).lintegral_prod_right'
  filter_upwards [ae_lt_top hm hq.ne] with t ht
  have hxt : AEStronglyMeasurable (x t) P :=
    (hxm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hxt).mpr ⟨hxt.pow 2, ?_⟩
  simpa only [HasFiniteIntegral, enorm_pow] using ht

end Energy

open Dissertation.Aposteriori Dissertation.WellPosedness.Enlarged
  Dissertation.WellPosedness.System

/-- §8.2.4: the continuous Pontryagin verification of the inventory benchmark. -/
theorem sec8_inventory_optimality : PaperSpec.B.sec8_inventory_optimality.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ P _ D h𝒢₀ hind₀ T hT κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hR hQ hQbar hQT
    hQbarT X Y Z U hsol du dx hdup hdxp hduq hdxq hdxc hdx
  dsimp only
  obtain ⟨γ, hsolE⟩ := hsol
  set ℱ := enlJoint 𝒢₀ D h𝒢₀ with hℱ
  have 𝒲 := crossWitnessEnl D h𝒢₀ hind₀
  have hℱ0 := hF0_enlJoint D h𝒢₀
  have hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s :=
    fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0
  obtain ⟨X', Y', hXe, hYe, hs⟩ := hsolE.toPaperWeakSolution.exists_solves hT
  have hYb := hs.linearBSDEJ 0
  have hXb := (hs.linearFSDEJ 0).linearBSDEJ hT.le
  have hXm : ∀ t ∈ Set.Icc (0 : ℝ) T, MemLp (X' 0 t) 2 P := fun t ht =>
    hXb.memLp_of_mem_Icc 𝒲 hℱ0 hnull hT ht
  have hYm : ∀ t ∈ Set.Icc (0 : ℝ) T, MemLp (Y' 0 t) 2 P := fun t ht =>
    hYb.memLp_of_mem_Icc 𝒲 hℱ0 hnull hT ht
  have hTm : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hdxm : Measurable (Function.uncurry fun ω s => dx s ω) := hdxp.measurable_uncurry
  have hdum : Measurable (Function.uncurry fun ω s => du s ω) := hdup.measurable_uncurry
  have hdxt : ∀ t ∈ Set.Icc (0 : ℝ) T, MemLp (dx t) 2 P := fun t ht =>
    memLp_of_lintegral_biSup ((hdxp.stronglyMeasurable_eval t).mono (ℱ.le t)).aestronglyMeasurable
      hdxq ht
  have hdut := ae_memLp_of_lintegral hdum hduq
  have hXum : Measurable (Function.uncurry fun ω s => X' 0 s ω) :=
    hXb.measurable_uncurry.comp measurable_swap
  have hYum : Measurable (Function.uncurry fun ω s => Y' 0 s ω) :=
    hYb.measurable_uncurry.comp measurable_swap
  have FX := Brownian.Ito.memLp_of_energy_ne_top hXum (hXb.energy_lt_top 𝒲 hT).ne
  have FY := Brownian.Ito.memLp_of_energy_ne_top hYum (hYb.energy_lt_top 𝒲 hT).ne
  have Fdx := Brownian.Ito.memLp_of_energy_ne_top hdxm (energy_ne_top_of_lintegral_biSup hdxq)
  have Fdu := Brownian.Ito.memLp_of_energy_ne_top hdum (energy_ne_top_of_lintegral_swap hdum hduq)
  unfold Brownian.Ito.energyMeasure at FX FY Fdx Fdu
  have Fm := memLp_integral_fst hXum.stronglyMeasurable FX
  have Fdm := memLp_integral_fst hdxm.stronglyMeasurable Fdx
  -- the objective only sees `[0, T]`, where `X = X'` and `Y = Y'`
  have hc1 := inventoryCost_congr (P := P) (R := R) (Q := Q) (Qbar := Qbar) (QT := QT)
    (QbarT := QbarT) hT.le (A := fun t ω => X 0 t ω + dx t ω)
    (A' := fun t ω => X' 0 t ω + dx t ω) (a := fun t ω => -Y 0 t ω / R + du t ω)
    (a' := fun t ω => -Y' 0 t ω / R + du t ω)
    (fun t ht => by funext ω; rw [hXe 0 t ht]) (fun t ht => by funext ω; rw [hYe 0 t ht])
  have hc2 := inventoryCost_congr (P := P) (R := R) (Q := Q) (Qbar := Qbar) (QT := QT)
    (QbarT := QbarT) hT.le (A := X 0) (A' := X' 0) (a := fun t ω => -Y 0 t ω / R)
    (a' := fun t ω => -Y' 0 t ω / R)
    (fun t ht => (hXe 0 t ht).symm) (fun t ht => by funext ω; rw [hYe 0 t ht])
  rw [hc1, hc2]
  have hu : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), MemLp (fun ω => -Y' 0 t ω / R) 2 P := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ((hYm t ht).const_mul (-1 / R)).ae_eq (Eventually.of_forall fun ω => by
      dsimp only
      ring)
  have hR0 : R ≠ 0 := hR.ne'
  have iA : IntegrableOn (fun t => ∫ ω, Q * (X' 0 t ω - ∫ w, X' 0 t w ∂P) ^ 2
      + Qbar * (∫ w, X' 0 t w ∂P) ^ 2 + R * (-Y' 0 t ω / R) ^ 2 ∂P) (Set.Icc 0 T) := by
    have hG : Integrable (fun p : Ω × ℝ => Q * (X' 0 p.2 p.1 - ∫ w, X' 0 p.2 w ∂P) ^ 2
        + Qbar * (∫ w, X' 0 p.2 w ∂P) ^ 2 + R * (-Y' 0 p.2 p.1 / R) ^ 2)
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
      refine ((((FX.sub Fm).integrable_sq.const_mul Q).add (Fm.integrable_sq.const_mul Qbar)).add
        (FY.integrable_sq.const_mul R⁻¹)).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Function.uncurry_apply_pair]
      field_simp
    exact hG.integral_prod_right
  have iB : IntegrableOn (fun t => ∫ ω, Q * (dx t ω - ∫ w, dx t w ∂P) ^ 2
      + Qbar * (∫ w, dx t w ∂P) ^ 2 + R * du t ω ^ 2 ∂P) (Set.Icc 0 T) := by
    have hG : Integrable (fun p : Ω × ℝ => Q * (dx p.2 p.1 - ∫ w, dx p.2 w ∂P) ^ 2
        + Qbar * (∫ w, dx p.2 w ∂P) ^ 2 + R * du p.2 p.1 ^ 2)
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
      (((Fdx.sub Fdm).integrable_sq.const_mul Q).add (Fdm.integrable_sq.const_mul Qbar)).add
        (Fdu.integrable_sq.const_mul R)
    exact hG.integral_prod_right
  have iK : IntegrableOn (fun t => ∫ ω, Q * (X' 0 t ω - ∫ w, X' 0 t w ∂P)
      * (dx t ω - ∫ w, dx t w ∂P) + Qbar * (∫ w, X' 0 t w ∂P) * (∫ w, dx t w ∂P)
      + R * (-Y' 0 t ω / R) * du t ω ∂P) (Set.Icc 0 T) := by
    have hG : Integrable (fun p : Ω × ℝ => Q * (X' 0 p.2 p.1 - ∫ w, X' 0 p.2 w ∂P)
        * (dx p.2 p.1 - ∫ w, dx p.2 w ∂P) + Qbar * (∫ w, X' 0 p.2 w ∂P) * (∫ w, dx p.2 w ∂P)
        + R * (-Y' 0 p.2 p.1 / R) * du p.2 p.1)
        (P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
      refine ((((FX.sub Fm).integrable_mul (Fdx.sub Fdm)).const_mul Q).add
        ((Fm.integrable_mul Fdm).const_mul Qbar) |>.add
        ((FY.integrable_mul Fdu).const_mul (-1))).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.uncurry_apply_pair]
      field_simp
    exact hG.integral_prod_right
  have hexp := inventoryCost_add (P := P) (R := R) (Q := Q) (Qbar := Qbar) (QT := QT)
    (QbarT := QbarT) hT.le hXm hdxt hu hdut iA iB iK
  set h : ℝ → ℝ := fun t => ∫ ω, (Q * (X' 0 t ω - ∫ w, X' 0 t w ∂P) + Qbar * ∫ w, X' 0 t w ∂P)
    * dx t ω - Y' 0 t ω * du t ω ∂P with hh
  have hdut' := (ae_restrict_iff' measurableSet_Icc).mp hdut
  -- the running cross term is `∫ h`
  have hK1 : (∫ t in Set.Icc (0 : ℝ) T, ∫ ω, Q * (X' 0 t ω - ∫ w, X' 0 t w ∂P)
      * (dx t ω - ∫ w, dx t w ∂P) + Qbar * (∫ w, X' 0 t w ∂P) * (∫ w, dx t w ∂P)
      + R * (-Y' 0 t ω / R) * du t ω ∂P) = ∫ t in Set.Icc (0 : ℝ) T, h t := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hdut'] with t hdu ht
    have hdu := hdu ht
    have i1 : Integrable (fun ω => Q * (X' 0 t ω - ∫ w, X' 0 t w ∂P)
        * (dx t ω - ∫ w, dx t w ∂P) + Qbar * (∫ w, X' 0 t w ∂P) * (∫ w, dx t w ∂P)) P :=
      ((((hXm t ht).sub (memLp_const (∫ w, X' 0 t w ∂P))).integrable_mul
        ((hdxt t ht).sub (memLp_const (∫ w, dx t w ∂P)))).const_mul Q |>.congr
        (Eventually.of_forall fun ω => by simp only [Pi.mul_apply, Pi.sub_apply]; ring)).add
        (integrable_const _)
    have i2 : Integrable (fun ω => Y' 0 t ω * du t ω) P := (hYm t ht).integrable_mul hdu
    have i3 : Integrable (fun ω => (Q * (X' 0 t ω - ∫ w, X' 0 t w ∂P)
        + Qbar * ∫ w, X' 0 t w ∂P) * dx t ω) P :=
      ((((hXm t ht).sub (memLp_const (∫ w, X' 0 t w ∂P))).const_mul Q).add
        (memLp_const (Qbar * ∫ w, X' 0 t w ∂P))).integrable_mul (hdxt t ht)
    have e : (fun ω => R * (-Y' 0 t ω / R) * du t ω) = fun ω => -(Y' 0 t ω * du t ω) := by
      funext ω
      field_simp
    rw [integral_add i1 (by rw [e]; exact i2.neg), integral_centred_mul (hXm t ht) (hdxt t ht),
      e, integral_neg, hh]
    dsimp only
    rw [integral_sub i3 i2]
    ring
  -- the terminal cross term is `𝔼[dx_T Y_T]`
  have hK2 : (∫ ω, QT * (X' 0 T ω - ∫ w, X' 0 T w ∂P) * (dx T ω - ∫ w, dx T w ∂P)
      + QbarT * (∫ w, X' 0 T w ∂P) * (∫ w, dx T w ∂P) ∂P) = ∫ ω, dx T ω * Y' 0 T ω ∂P := by
    rw [integral_centred_mul (hXm T hTm) (hdxt T hTm)]
    have hb := barycentre_lawP2_apply (P := P)
      (fun i => (Subsingleton.elim i 0) ▸ hXm T hTm : ∀ i : Fin 1, MemLp (X' i T) 2 P) 0
    refine integral_congr_ae ?_
    filter_upwards [hYb.ae_eq_terminal hT.le] with ω hω
    rw [hω]
    simp only [terminalVal, inventoryCoeffs, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hb]
    ring
  -- `𝔼[dx_T Y_T] = ∫ (−h)` by the pairing of the adjoint with the variation
  have hδm : Measurable fun s => ∫ w, dx s w ∂P :=
    (hdxm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  set g : ℝ → Ω → ℝ := fun s ω => -κ * dx s ω - abar * (∫ w, dx s w ∂P) + du s ω with hg
  have hgp : Probability.ProgressivelyMeasurable ℱ fun ω s => g s ω :=
    (((continuous_const_mul (-κ)).comp_progressivelyMeasurable (mul_zero _) hdxp).sub
      (progressivelyMeasurable_of_time (hδm.const_mul abar))).add hdup
  have Fg : MemLp (fun p : Ω × ℝ => g p.2 p.1) 2
      (Brownian.Ito.energyMeasure P T) :=
    (((Fdx.const_mul (-κ)).sub (Fdm.const_mul abar)).add Fdu).ae_eq
      (Eventually.of_forall fun p => by simp [hg, Function.uncurry_apply_pair])
  have hgq : Brownian.Ito.energy P T (fun ω s => g s ω) ≠ ⊤ := by
    rw [Brownian.Ito.energy_eq_eLpNorm_sq hgp.measurable_uncurry]
    exact ENNReal.pow_ne_top Fg.eLpNorm_lt_top.ne
  have hK3 : ∫ ω, dx T ω * Y' 0 T ω ∂P = ∫ t in Set.Icc (0 : ℝ) T, -h t := by
    rw [integral_mul_terminal_ode 𝒲 hT hYb (x := dx) (g := g) (hdxm.comp measurable_swap) hgp hgq
      hdx]
    have htupA := (ae_restrict_iff' measurableSet_Icc).mp (hs.ae_memLp_tupleAt 𝒲 hℱ0 hnull hT)
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hdut', htupA] with t hdu htup ht
    have hdu := hdu ht
    have htup := htup ht
    have hf : ∀ ω, driverProc P T (inventoryCoeffs ν κ abar R Q Qbar QT QbarT σ₀ h₀) X' Y' Z U 0
        ω t = -κ * Y' 0 t ω + Q * X' 0 t ω
          + (-abar * ∫ w, Y' 0 t w ∂P + (Qbar - Q) * ∫ w, X' 0 t w ∂P) := fun ω => by
      rw [driverProc_of_mem (P := P) ht, ← snd_fst_tupleMean_lawP2_tupleAt_apply htup 0,
        ← fst_tupleMean_lawP2_tupleAt_apply htup 0]
      simp only [inventoryCoeffs, tupleAt, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg,
        WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hf, hg, hh]
    set mX := ∫ w, X' 0 t w ∂P
    set mY := ∫ w, Y' 0 t w ∂P
    set δm := ∫ w, dx t w ∂P
    have i2 : Integrable (fun ω => Y' 0 t ω * du t ω) P := (hYm t ht).integrable_mul hdu
    have i3 : Integrable (fun ω => (Q * (X' 0 t ω - mX) + Qbar * mX) * dx t ω) P :=
      ((((hXm t ht).sub (memLp_const mX)).const_mul Q).add
        (memLp_const (Qbar * mX))).integrable_mul (hdxt t ht)
    have iH : Integrable (fun ω => (Q * (X' 0 t ω - mX) + Qbar * mX) * dx t ω
        - Y' 0 t ω * du t ω) P := i3.sub i2
    have iC : Integrable (fun ω => abar * (mY * dx t ω - δm * Y' 0 t ω)) P :=
      ((((hdxt t ht).integrable one_le_two).const_mul mY).sub
        (((hYm t ht).integrable one_le_two).const_mul δm)).const_mul abar
    calc ∫ ω, dx t ω * -(-κ * Y' 0 t ω + Q * X' 0 t ω + (-abar * mY + (Qbar - Q) * mX))
          + Y' 0 t ω * (-κ * dx t ω - abar * δm + du t ω) ∂P
        = ∫ ω, -((Q * (X' 0 t ω - mX) + Qbar * mX) * dx t ω - Y' 0 t ω * du t ω)
            + abar * (mY * dx t ω - δm * Y' 0 t ω) ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = -∫ ω, (Q * (X' 0 t ω - mX) + Qbar * mX) * dx t ω - Y' 0 t ω * du t ω ∂P := by
          have iHn : Integrable (fun ω => -((Q * (X' 0 t ω - mX) + Qbar * mX) * dx t ω
              - Y' 0 t ω * du t ω)) P := iH.neg
          rw [integral_add iHn iC, integral_neg, integral_const_mul,
            integral_sub (((hdxt t ht).integrable one_le_two).const_mul mY)
              (((hYm t ht).integrable one_le_two).const_mul δm),
            integral_const_mul, integral_const_mul]
          ring
  have hK : (∫ t in Set.Icc (0 : ℝ) T, ∫ ω, Q * (X' 0 t ω - ∫ w, X' 0 t w ∂P)
      * (dx t ω - ∫ w, dx t w ∂P) + Qbar * (∫ w, X' 0 t w ∂P) * (∫ w, dx t w ∂P)
      + R * (-Y' 0 t ω / R) * du t ω ∂P)
      + (∫ ω, QT * (X' 0 T ω - ∫ w, X' 0 T w ∂P) * (dx T ω - ∫ w, dx T w ∂P)
        + QbarT * (∫ w, X' 0 T w ∂P) * (∫ w, dx T w ∂P) ∂P) = 0 := by
    rw [hK1, hK2, hK3, integral_neg, add_neg_cancel]
  rw [hexp, hK]
  refine ⟨by ring, ?_⟩
  have := inventoryCost_nonneg (P := P) (T := T) hR.le hQ.le hQbar.le hQT.le hQbarT.le dx du
  linarith

/-- **The hypotheses of the verification can be met.** Over a probability space carrying a Lévy
driver with `d = 1` and `ν = δ₀` on `ℝ`, with `𝒢₀ = ⊥` and `T = 1`: at `κ = 1/2`, `ā = 3/10`,
`R = 1`, `Q = 1`, `Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10`, `σ₀ = h₀ = 1/2` the weights are
positive, the inventory benchmark has a solution started at `X₀ = 1`, and the zero variation
`du = dx = 0` is admissible. -/
theorem sec8_inventory_optimality_hypotheses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ)))
      (hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P),
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 / 5 ∧ (0 : ℝ) < 9 / 10 ∧ (0 : ℝ) < 7 / 10
      ∧ (∃ (X Y : Fin 1 → ℝ → Ω → ℝ) (Z : Fin 1 → ℝ → Ω → Fin 1 → ℝ)
        (U : Fin 1 → ℝ → Ω → ℝ → ℝ),
        PaperSpec.B.ContinuousSolution D bot_le hind₀ 1
          (inventoryCoeffs (Measure.dirac (0 : ℝ)) (1 / 2) (3 / 10) 1 1 (4 / 5) (9 / 10) (7 / 10)
            (EuclideanSpace.single (0, 0) (1 / 2))
            (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2))))
          (fun _ => WithLp.toLp 2 fun _ => 1) X Y Z U)
      ∧ LevyStochCalc.Probability.ProgressivelyMeasurable (enlJoint ⊥ D bot_le)
          (fun (_ : Ω) (_ : ℝ) => (0 : ℝ))
      ∧ (∫⁻ _ in Set.Icc (0 : ℝ) 1, ∫⁻ _, ‖(0 : ℝ)‖ₑ ^ 2 ∂P) < ⊤
      ∧ (∫⁻ _, ⨆ t ∈ Set.Icc (0 : ℝ) 1, ‖(fun (_ : ℝ) => (0 : ℝ)) t‖ₑ ^ 2 ∂P) < ⊤
      ∧ ∀ᵐ _ ∂P, ∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) = ∫ _ in Set.Icc (0 : ℝ) t,
          -(1 / 2) * (0 : ℝ) - 3 / 10 * (∫ _, (0 : ℝ) ∂P) + 0 := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P),
      Nonempty (LevyStochCalc.Driver.LevyDriver.{0, 0, 0} P 1 (Measure.dirac (0 : ℝ))) :=
    LevyStochCalc.Driver.LevyDriver.exists 1 ℝ (Measure.dirac (0 : ℝ))
  have hind₀ : Indep (⊥ : MeasurableSpace Ω) (⨆ t, D.filtration t) P := indep_bot_left _
  obtain ⟨⟨X, Y, Z, U, hsol⟩, -⟩ := sec8_inventory_continuous_wellposed ⊥ _ P D bot_le
    hind₀ 1 (1 / 2) (3 / 10) 1 1 (4 / 5) (9 / 10) (7 / 10) (EuclideanSpace.single (0, 0) (1 / 2))
    (Lp.const 2 (Measure.dirac (0 : ℝ)) (EuclideanSpace.single (0 : Fin 1) (1 / 2)))
    (fun _ => WithLp.toLp 2 fun _ => 1) one_pos one_pos one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (memLp_const _) stronglyMeasurable_const
  obtain ⟨γ, hp⟩ := inventory_paperSolutionEnl_of_solution zero_le_one hsol
  exact ⟨Ω, inferInstance, P, inferInstance, D, hind₀, one_pos, one_pos, by norm_num, by norm_num,
    by norm_num, ⟨X, Y, Z, U, γ, solutionS_of_paperSolution hp⟩,
    LevyStochCalc.Probability.progressivelyMeasurable_const _ 0, by simp, by simp,
    Eventually.of_forall fun _ _ _ => by simp⟩

end Dissertation.Acceptance.B
