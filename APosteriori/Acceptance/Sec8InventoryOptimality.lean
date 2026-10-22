/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8InventoryOptimality
import APosteriori.InventoryOptimality
import APosteriori.Acceptance.Sec8Inventory

/-!
# The Pontryagin verification of the inventory benchmark, §6.2.4: proofs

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

* `APosteriori.Acceptance.sec8_inventory_optimality` — the verification, and
  `sec8_inventory_optimality_hypotheses` — its hypotheses can be met.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori MVFBSDEJ.Acceptance APosteriori.Acceptance

open LevyStochCalc

universe u v w

open APosteriori MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.System
    APosteriori.WellPosedness.System

/-- §6.2.4: the continuous Pontryagin verification of the inventory benchmark. -/
theorem sec8_inventory_optimality : APosteriori.PaperSpec.sec8_inventory_optimality.{u, v, w} := by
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
      (LevyStochCalc.Brownian.Ito.progressivelyMeasurable_of_time _ (hδm.const_mul abar))).add hdup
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
        APosteriori.PaperSpec.ContinuousSolution D bot_le hind₀ 1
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

end APosteriori.Acceptance
