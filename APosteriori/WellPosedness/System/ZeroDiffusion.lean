/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Existence.CoeffBorelW2
import MVFBSDEJ.WellPosedness.Existence.OriginBound
import MVFBSDEJ.WellPosedness.System.DiagonalLipschitzH

/-!
# The system without Brownian coordinates of a system with zero diffusion

Coefficients `C` on `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)` restrict to the tuples with `z = 0`. The
restriction `dropZ C`, with zero diffusion, is the family of coefficients of a system driven by the
jumps alone, with `d = 0`. The assumptions of the well-posedness theorem pass from `C` to `dropZ C`,
also over a smaller filtration.

## Main definitions

* `insertZ` — the isometric embedding `(x, y, u) ↦ (x, y, 0, u)`.
* `insertZP2` — the image of a law under `insertZ`.
* `dropZ` — the coefficients at the tuples with `z = 0`.

## Main statements

* `lawP2_insertZ` — the law of `insertZ Θ` is the image of the law of `Θ`.
* `w2H_insertZP2_le` — `insertZP2` does not increase the 2-Wasserstein distance.
* `CoeffBorelW2.dropZ`, `CoeffOrigin.dropZ`, `DiagonalLipschitzH.dropZ`, `DiagonalMonotone.dropZ`,
  `TerminalLipschitz.of_le`, `TerminalMonotone.of_le` — the transfer of the assumptions.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace APosteriori.WellPosedness.System

open MVFBSDEJ.Law MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System
  MVFBSDEJ.WellPosedness.Existence

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {n m d : ℕ}

/-! ### The embedding -/

/-- The embedding `(x, y, u) ↦ (x, y, 0, u)` of the tuples without Brownian coordinates. -/
def insertZ (d : ℕ) (θ : TupleH ν n m 0) : TupleH ν n m d := (θ.1, θ.2.1, 0, θ.2.2.2)

/-- The projection `(x, y, z, u) ↦ (x, y, u)` onto the tuples without Brownian coordinates. -/
def forgetZ (θ : TupleH ν n m d) : TupleH ν n m 0 := (θ.1, θ.2.1, 0, θ.2.2.2)

theorem forgetZ_insertZ (θ : TupleH ν n m 0) : forgetZ (insertZ d θ) = θ :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))

theorem insertZ_sub (θ θ' : TupleH ν n m 0) :
    insertZ d (θ - θ') = insertZ d θ - insertZ d θ' :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext (sub_zero _).symm rfl))

theorem insertZ_zero : insertZ d (0 : TupleH ν n m 0) = 0 := rfl

theorem continuous_insertZ : Continuous (insertZ d : TupleH ν n m 0 → TupleH ν n m d) := by
  unfold insertZ
  fun_prop

theorem continuous_forgetZ : Continuous (forgetZ : TupleH ν n m d → TupleH ν n m 0) := by
  unfold forgetZ
  fun_prop

/-- The embedding is isometric for the maximum norm. -/
theorem norm_insertZ (θ : TupleH ν n m 0) : ‖insertZ d θ‖ = ‖θ‖ := by
  have h : ‖θ.2.2.1‖ = 0 := by rw [Subsingleton.elim θ.2.2.1 0, norm_zero]
  simp only [Prod.norm_def, insertZ, h, norm_zero]

/-- The embedding preserves the sum of the channel norms. -/
theorem tupleNorm_insertZ (θ : TupleH ν n m 0) : tupleNorm (insertZ d θ) = tupleNorm θ := by
  have h : ‖θ.2.2.1‖ = 0 := by rw [Subsingleton.elim θ.2.2.1 0, norm_zero]
  simp only [tupleNorm, insertZ, h, norm_zero]

/-- The embedding is isometric for the Hilbert norm. -/
theorem norm_toL2_insertZ (θ : TupleH ν n m 0) : ‖toL2 (insertZ d θ)‖ = ‖toL2 θ‖ := by
  have h : ‖θ.2.2.1‖ = 0 := by rw [Subsingleton.elim θ.2.2.1 0, norm_zero]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_toL2_sq, norm_toL2_sq]
  simp only [channelSq, insertZ, h, norm_zero]

/-- `insertZ Θ` is square integrable exactly when `Θ` is. -/
theorem memLp_insertZ_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Ω → TupleH ν n m 0} : MemLp (fun ω => insertZ d (Θ ω)) 2 P ↔ MemLp Θ 2 P := by
  constructor
  · intro h
    refine h.of_le ?_ (ae_of_all _ fun ω => (norm_insertZ (d := d) (Θ ω)).ge)
    have h' := (continuous_forgetZ (ν := ν) (n := n) (m := m) (d := d)).comp_aestronglyMeasurable
      h.aestronglyMeasurable
    simpa only [forgetZ_insertZ] using h'
  · intro h
    exact h.of_le (continuous_insertZ.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun ω => (norm_insertZ (Θ ω)).le)

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

theorem measurable_insertZ : Measurable (insertZ d : TupleH ν n m 0 → TupleH ν n m d) :=
  continuous_insertZ.measurable

/-! ### Laws -/

/-- The image of a law under `insertZ`. -/
noncomputable def insertZP2 (d : ℕ) (μ : P2 (TupleH ν n m 0)) : P2 (TupleH ν n m d) :=
  μ.map measurable_insertZ fun θ => (norm_insertZ θ).le

/-- The law of `insertZ Θ` is the image of the law of `Θ`. -/
theorem lawP2_insertZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Θ : Ω → TupleH ν n m 0) :
    lawP2 P (fun ω => insertZ d (Θ ω)) = insertZP2 d (lawP2 P Θ) := by
  by_cases h : MemLp Θ 2 P
  · refine P2.ext_law ?_
    rw [lawP2_law (memLp_insertZ_iff.2 h)]
    change _ = (lawP2 P Θ).law.map (insertZ d)
    rw [lawP2_law h, AEMeasurable.map_map_of_aemeasurable measurable_insertZ.aemeasurable
      h.aestronglyMeasurable.aemeasurable]
    rfl
  · rw [lawP2_of_not_memLp h, lawP2_of_not_memLp (mt memLp_insertZ_iff.1 h)]
    refine P2.ext_law ?_
    change Measure.dirac 0 = (Measure.dirac (0 : TupleH ν n m 0)).map (insertZ d)
    rw [Measure.map_dirac' measurable_insertZ, insertZ_zero]

/-- The image of the Dirac mass at the origin is the Dirac mass at the origin. -/
theorem insertZP2_dirac_zero :
    insertZP2 d (P2.dirac (0 : TupleH ν n m 0)) = P2.dirac 0 := by
  refine P2.ext_law ?_
  change (Measure.dirac (0 : TupleH ν n m 0)).map (insertZ d) = Measure.dirac 0
  rw [Measure.map_dirac' measurable_insertZ, insertZ_zero]

/-- `insertZP2` does not increase the Hilbert-norm 2-Wasserstein distance. -/
theorem w2H_insertZP2_le (μ μ' : P2 (TupleH ν n m 0)) :
    w2H (insertZP2 d μ) (insertZP2 d μ') ≤ w2H μ μ' := by
  have hK : Measurable fun v : TupleL2 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m × Fin 0)) (Lp (EuclideanSpace ℝ (Fin m)) 2 ν) =>
      toL2 (insertZ d (ofL2 v)) :=
    measurable_toL2.comp (measurable_insertZ.comp measurable_ofL2)
  have h := w2_map_le_of_norm_sub_le hK (fun v v' => by
      rw [← toL2_sub, ← insertZ_sub, norm_toL2_insertZ, toL2_sub, toL2_ofL2, toL2_ofL2])
    (μ.law.map toL2) (μ'.law.map toL2) (w2sq_map_toL2_ne_top μ μ')
  rw [Measure.map_map hK measurable_toL2, Measure.map_map hK measurable_toL2] at h
  refine le_of_eq_of_le ?_ h
  change w2 ((μ.law.map (insertZ d)).map toL2) ((μ'.law.map (insertZ d)).map toL2) = _
  rw [Measure.map_map measurable_toL2 measurable_insertZ,
    Measure.map_map measurable_toL2 measurable_insertZ]
  rfl

/-- `insertZP2` is continuous for the Hilbert-norm 2-Wasserstein distances. -/
theorem continuous_insertZP2 :
    Continuous fun μ : TupleP2WH ν n m 0 => (insertZP2 d μ.toP2).toP2WH := by
  refine (LipschitzWith.of_dist_le' (K := 1) fun μ μ' => ?_).continuous
  rw [one_mul]
  exact w2H_insertZP2_le μ.toP2 μ'.toP2

/-! ### The coefficients -/

/-- **The coefficients at the tuples with `z = 0`**, as coefficients of a system without Brownian
coordinates: `ψ₀(t, θ, μ) = ψ(t, (x, y, 0, u), Law(x, y, 0, u))`. -/
noncomputable def dropZ (C : Coeffs ν n m d) : Coeffs ν n m 0 where
  b t θ μ := C.b t (insertZ d θ) (insertZP2 d μ)
  σ _ _ _ := 0
  h t θ μ := C.h t (insertZ d θ) (insertZP2 d μ)
  f t θ μ := C.f t (insertZ d θ) (insertZP2 d μ)
  g := C.g

variable {T L α β₁ β₂ : ℝ} {C : Coeffs ν n m d}

/-- Borel measurability of the coefficients passes to `dropZ`. -/
theorem CoeffBorelW2.dropZ (h : CoeffBorelW2 T C) : CoeffBorelW2 T (dropZ C) := by
  have hc : Continuous fun p : Set.Icc (0 : ℝ) T × TupleH ν n m 0 × TupleP2WH ν n m 0 =>
      ((p.1, insertZ d p.2.1, (insertZP2 d p.2.2.toP2).toP2WH) :
        Set.Icc (0 : ℝ) T × TupleH ν n m d × TupleP2WH ν n m d) :=
    continuous_fst.prodMk ((continuous_insertZ.comp continuous_snd.fst).prodMk
      (continuous_insertZP2.comp continuous_snd.snd))
  have hm := hc.borel_measurable
  exact
    { b_meas := h.b_meas.comp hm
      σ_meas := @measurable_const _ _ (borel _) (borel _) 0
      h_meas := h.h_meas.comp hm
      f_meas := h.f_meas.comp hm }

/-- Square integrability of the origin values passes to `dropZ`. -/
theorem CoeffOrigin.dropZ (h : CoeffOrigin T C) : CoeffOrigin T (dropZ C) where
  b_memLp := by simpa only [System.dropZ, insertZ_zero, insertZP2_dirac_zero] using h.b_memLp
  σ_memLp := MemLp.zero
  h_memLp := by simpa only [System.dropZ, insertZ_zero, insertZP2_dirac_zero] using h.h_memLp
  f_memLp := by simpa only [System.dropZ, insertZ_zero, insertZP2_dirac_zero] using h.f_memLp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ 𝒦 : Filtration ℝ ‹MeasurableSpace Ω›} {G : Matrix (Fin m) (Fin n) ℝ}

/-- The interior Lipschitz condition passes to `dropZ` and to a smaller filtration, with constant
`|L|`. -/
theorem DiagonalLipschitzH.dropZ (hle : ∀ t, 𝒦 t ≤ ℱ t) (h : DiagonalLipschitzH ℱ P T L C) :
    DiagonalLipschitzH 𝒦 P T |L| (dropZ C) := by
  filter_upwards [h] with t ht Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  filter_upwards [ht (fun ω => insertZ d (Θ ω)) (fun ω => insertZ d (Θ' ω))
    (continuous_insertZ.comp_stronglyMeasurable (hΘ.mono (hle t)))
    (continuous_insertZ.comp_stronglyMeasurable (hΘ'.mono (hle t)))
    (memLp_insertZ_iff.2 hΘ2) (memLp_insertZ_iff.2 hΘ2')] with ω hω
  rw [lawP2_insertZ, lawP2_insertZ, ← insertZ_sub, tupleNorm_insertZ] at hω
  have hw : L * (tupleNorm (Θ ω - Θ' ω) + w2H (insertZP2 d (lawP2 P Θ))
        (insertZP2 d (lawP2 P Θ')))
      ≤ |L| * (tupleNorm (Θ ω - Θ' ω) + w2H (lawP2 P Θ) (lawP2 P Θ')) := by
    have h1 := w2H_insertZP2_le (d := d) (lawP2 P Θ) (lawP2 P Θ')
    have h2 := w2H_nonneg (insertZP2 d (lawP2 P Θ)) (insertZP2 d (lawP2 P Θ'))
    have h3 : 0 ≤ tupleNorm (Θ ω - Θ' ω) := by unfold tupleNorm; positivity
    gcongr
    exact le_abs_self L
  have hσ := norm_nonneg (C.σ t (insertZ d (Θ ω)) (insertZP2 d (lawP2 P Θ))
    - C.σ t (insertZ d (Θ' ω)) (insertZP2 d (lawP2 P Θ')))
  simp only [System.dropZ, sub_self, norm_zero, add_zero]
  linarith

/-- **The interior monotonicity condition passes to `dropZ` and to a smaller filtration**: at
tuples with `z = 0` the pairing `⟨δσ, Gᵀ δZ⟩` and the norm `|Gᵀ δZ|` vanish. -/
theorem DiagonalMonotone.dropZ (hle : ∀ t, 𝒦 t ≤ ℱ t)
    (h : DiagonalMonotone ℱ P T G β₁ β₂ C) : DiagonalMonotone 𝒦 P T G β₁ β₂ (dropZ C) := by
  filter_upwards [h] with t ht Θ Θ' hΘ hΘ' hΘ2 hΘ2'
  have h0 := ht (fun ω => insertZ d (Θ ω)) (fun ω => insertZ d (Θ' ω))
    (continuous_insertZ.comp_stronglyMeasurable (hΘ.mono (hle t)))
    (continuous_insertZ.comp_stronglyMeasurable (hΘ'.mono (hle t)))
    (memLp_insertZ_iff.2 hΘ2) (memLp_insertZ_iff.2 hΘ2')
  rw [lawP2_insertZ, lawP2_insertZ] at h0
  have hsub : ∀ θ : EuclideanSpace ℝ (Fin m × Fin 0), θ = 0 := fun θ => Subsingleton.elim _ _
  refine le_of_eq_of_le ?_ (h0.trans_eq ?_) <;>
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [interiorPairing, dissipation, diagDiff, System.dropZ, insertZ, hsub]

/-- The terminal Lipschitz condition passes to a smaller filtration, with constant `|L|`. -/
theorem TerminalLipschitz.of_le (hle : ∀ t, 𝒦 t ≤ ℱ t)
    {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
    (h : TerminalLipschitz ℱ P T L g) : TerminalLipschitz 𝒦 P T |L| g := by
  intro ξ ξ' hξ hξ' hξ2 hξ2'
  filter_upwards [h ξ ξ' (hξ.mono (hle T)) (hξ'.mono (hle T)) hξ2 hξ2'] with ω hω
  exact hω.trans (mul_le_mul_of_nonneg_right (le_abs_self L)
    (add_nonneg (norm_nonneg _) (w2P_nonneg _ _)))

/-- The terminal monotonicity condition passes to a smaller filtration. -/
theorem TerminalMonotone.of_le (hle : ∀ t, 𝒦 t ≤ ℱ t)
    {g : EuclideanSpace ℝ (Fin n) → P2 (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin m)}
    (h : TerminalMonotone ℱ P T G α g) : TerminalMonotone 𝒦 P T G α g :=
  fun ξ ξ' hξ hξ' => h ξ ξ' (hξ.mono (hle T)) (hξ'.mono (hle T))

end APosteriori.WellPosedness.System
