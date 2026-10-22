/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Prop66

/-!
# The true continuous error (Definition 6.1)

For a solution `Θ = (X, Y, Z, U)` of (1.1) and a bare candidate `Θ̂ = (X̂, Ŷ, Ẑ, Û, M̂)` on the
uniform grid `tᵢ = i T / N`, the true continuous error of Definition 6.1 of the a-posteriori
paper is

`Dc = maxᵢ sup_{t ∈ [tᵢ, tᵢ₊₁]} (𝔼|X̂ᵢ − X_t|² + 𝔼|Ŷᵢ − Y_t|²) + 𝔼|X̂_N − X_T|² + 𝔼|Ŷ_N − Y_T|²
  + ∑ᵢ 𝔼 ∫_{tᵢ}^{tᵢ₊₁} (|Ẑᵢ − Z_t|²_F + ‖Ûᵢ − U_t‖²_{L²(ν)}) dt + 𝔼|M̂_N|²`,

valued in `[0, ∞]`, with `(Ẑᵢ, Ûᵢ) ∈ ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ)` the integrand state of the candidate.
Against the grid sampling `Θ̌ = (X̌, Y̌, Ž, Ǔ, 0)`, with `Ďπ = Dπ(Θ̂, Θ̌)` the true discrete error
of Definition 3.10 of `Θ̂` against `Θ̌`,

`Dc ≤ 3 Ďπ + 2 Reg(τ)`   and   `Ďπ ≤ 2 Dc`,

the first by the triangle inequality at the nodes and the Pythagoras identity of the conditional
cell average on the cells, the second by taking `t = tᵢ` in the supremum and the same Pythagoras
identity.

## Main definitions

* `contErr` — the true continuous error `Dc` of Definition 6.1.

## Main statements

* `lintegral_enorm_toLp_sub_sq` — the second moment of a difference of random vectors in
  coordinates.
* `contErr_le` — `Dc ≤ 3 Ďπ + 2 Reg(τ)`.
* `Dpi_le_contErr` — `Ďπ ≤ 2 Dc`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law
    MVFBSDEJ.WellPosedness APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec APosteriori.CoupledFBSDEJ LevyStochCalc
                LevyStochCalc.Driver
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

universe u v w

/-- **The true continuous error** (Definition 6.1) of a bare candidate `Θ̂` against a solution
`(X, Y, Z, U)` on the uniform grid `tᵢ = i T / N`:
`Dc = maxᵢ sup_{t ∈ [tᵢ, tᵢ₊₁]} (𝔼|X̂ᵢ − X_t|² + 𝔼|Ŷᵢ − Y_t|²) + 𝔼|X̂_N − X_T|² + 𝔼|Ŷ_N − Y_T|²
  + ∑ᵢ 𝔼 ∫_{tᵢ}^{tᵢ₊₁} (|Ẑᵢ − Z_t|²_F + ‖Ûᵢ − U_t‖²_{L²(ν)}) dt + 𝔼|M̂_N|²`, in `[0, ∞]`. -/
noncomputable def contErr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*}
    [MeasurableSpace E] {ν : Measure E} {N n m d : ℕ}
    {D' : HGridDrivers P N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))} (T : ℝ)
    (X : Fin n → ℝ → Ω → ℝ) (Y : Fin m → ℝ → Ω → ℝ) (Z : Fin m → ℝ → Ω → Fin d → ℝ)
    (U : Fin m → ℝ → Ω → E → ℝ) (Θ : HVecCand D' n m) : ℝ≥0∞ :=
  (⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      (∫⁻ ω, ‖Θ.toTuple.xAt i.castSucc ω - stateVec X t ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖Θ.toTuple.yAt i.castSucc ω - stateVec Y t ω‖ₑ ^ 2 ∂P))
    + ∫⁻ ω, ‖Θ.toTuple.xAt (Fin.last N) ω - stateVec X T ω‖ₑ ^ 2 ∂P
    + ∫⁻ ω, ‖Θ.toTuple.yAt (Fin.last N) ω - stateVec Y T ω‖ₑ ^ 2 ∂P
    + ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        (‖(Θ.toTuple.zuAt i ω).fst - zMat Z ω t‖ₑ ^ 2
          + ‖(Θ.toTuple.zuAt i ω).snd - uFib ν U ω t‖ₑ ^ 2) ∂volume ∂P
    + ∑ c, ∫⁻ ω, ‖Θ.M c (Fin.last N) ω‖ₑ ^ 2 ∂P

section Coordinates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The second moment of a difference of random vectors in coordinates**: for square-integrable
coordinates, `𝔼|(fₐ)ₐ − (gₐ)ₐ|² = ∑ₐ 𝔼 (fₐ − gₐ)²`. -/
theorem lintegral_enorm_toLp_sub_sq {ι : Type*} [Fintype ι] {f g : ι → Ω → ℝ}
    (hf : ∀ a, MemLp (f a) 2 P) (hg : ∀ a, MemLp (g a) 2 P) :
    ∫⁻ ω, ‖(toLp 2 (fun a => f a ω) : EuclideanSpace ℝ ι) - toLp 2 (fun a => g a ω)‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (∑ a, ∫ ω, (f a ω - g a ω) ^ 2 ∂P) := by
  have e : ∀ ω, ‖(toLp 2 (fun a => f a ω) : EuclideanSpace ℝ ι) - toLp 2 (fun a => g a ω)‖ₑ ^ 2
      = ∑ a, ‖f a ω - g a ω‖ₑ ^ 2 := fun ω => by
    rw [enorm_euclidean_sq]
    rfl
  simp_rw [e]
  have hm : ∀ a ∈ (Finset.univ : Finset ι), AEMeasurable (fun ω => ‖f a ω - g a ω‖ₑ ^ 2) P :=
    fun a _ => ((hf a).sub (hg a)).aestronglyMeasurable.enorm.pow_const 2
  rw [lintegral_finsetSum' _ hm,
    ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _]
  exact Finset.sum_congr rfl fun a _ => lintegral_enorm_sq_eq_ofReal_sq ((hf a).sub (hg a))

/-- `ENNReal.ofReal` of a maximum over a finite nonempty index set is at most any common bound of
the `ENNReal.ofReal` of the values. -/
theorem ofReal_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {g : ι → ℝ} {B : ℝ≥0∞}
    (hg : ∀ i ∈ s, ENNReal.ofReal (g i) ≤ B) : ENNReal.ofReal (s.sup' hs g) ≤ B := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup' hs g
  rw [e]
  exact hg i hi

/-- `𝔼|A − C|² ≤ 2 𝔼|A − B|² + 2 𝔼|C − B|²`, in `[0, ∞]`. -/
theorem lintegral_enorm_sub_sq_le_two {F : Type*} [NormedAddCommGroup F] {A B C : Ω → F}
    (hAB : AEStronglyMeasurable (fun ω => A ω - B ω) P) :
    ∫⁻ ω, ‖A ω - C ω‖ₑ ^ 2 ∂P
      ≤ 2 * ∫⁻ ω, ‖A ω - B ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖C ω - B ω‖ₑ ^ 2 ∂P := by
  calc ∫⁻ ω, ‖A ω - C ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * ‖A ω - B ω‖ₑ ^ 2 + 2 * ‖C ω - B ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [show A ω - C ω = (A ω - B ω) + (B ω - C ω) by abel, enorm_sub_rev (C ω)]
        exact enorm_add_sq_le _ _
    _ = _ := by
        rw [lintegral_add_left' ((hAB.enorm.pow_const 2).const_mul 2),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]

end Coordinates

section Sampled

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d n m : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}
  (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hτ : 0 < T / N)
  (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)

/-- The integrand state of the grid sampling is `(Žᵢ, Ǔᵢ)`. -/
theorem zuAt_sampledCand (i : Fin N) (ω : Ω) :
    (sampledCand h hτ).toTuple.zuAt i ω
      = toLp 2 (zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω, uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω) :=
  LinearIsometryEquiv.symm_apply_apply _ _

/-- The forward node error against the grid sampling:
`𝔼|X̂ₖ − X_{tₖ}|² = ∑ₐ 𝔼 (X̂_{a,k} − X̌_{a,k})²`. -/
theorem lintegral_xAt_sub_sampled (k : Fin (N + 1)) :
    ∫⁻ ω, ‖Θ.toTuple.xAt k ω - stateVec X (gridPt T N k) ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (∑ a, ∫ ω, (Θ.X a k ω - (sampledCand h hτ).X a k ω) ^ 2 ∂P) :=
  lintegral_enorm_toLp_sub_sq (fun a => Θ.memLp_X a k) (fun a => (sampledCand h hτ).memLp_X a k)

/-- The backward node error against the grid sampling:
`𝔼|Ŷₖ − Y_{tₖ}|² = ∑_c 𝔼 (Ŷ_{c,k} − Y̌_{c,k})²`. -/
theorem lintegral_yAt_sub_sampled (k : Fin (N + 1)) :
    ∫⁻ ω, ‖Θ.toTuple.yAt k ω - stateVec Y (gridPt T N k) ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (∑ c, ∫ ω, (Θ.Y c k ω - (sampledCand h hτ).Y c k ω) ^ 2 ∂P) :=
  lintegral_enorm_toLp_sub_sq (fun c => Θ.memLp_Y c k) (fun c => (sampledCand h hτ).memLp_Y c k)

/-- The integrand error against the grid sampling at the step `i`:
`𝔼|Ẑᵢ − Žᵢ|²_F + 𝔼‖Ûᵢ − Ǔᵢ‖²_{L²(ν)} = ∑_c 𝔼‖(Ẑ_{c·,i}, Û_{c,i}) − (Ž_{c·,i}, Ǔ_{c,i})‖²`. -/
theorem lintegral_zuAt_sub_sampled (i : Fin N) :
    ∫⁻ ω, (‖(Θ.toTuple.zuAt i ω).fst - zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω‖ₑ ^ 2
        + ‖(Θ.toTuple.zuAt i ω).snd - uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω‖ₑ ^ 2) ∂P
      = ENNReal.ofReal (∑ c, ∫ ω, ‖Θ.Z c i ω - (sampledCand h hτ).Z c i ω‖ ^ 2 ∂P) := by
  have hZ : ∀ c, MemLp (fun ω => Θ.Z c i ω - (sampledCand h hτ).Z c i ω) 2 P := fun c =>
    (Θ.memLp_Z c i).sub ((sampledCand h hτ).memLp_Z c i)
  have hint : ∀ c, Integrable (fun ω => ‖Θ.Z c i ω - (sampledCand h hτ).Z c i ω‖ ^ 2) P :=
    fun c => (hZ c).integrable_norm_pow two_ne_zero
  have hpt : ∀ ω, ‖(Θ.toTuple.zuAt i ω).fst - zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω‖ₑ ^ 2
        + ‖(Θ.toTuple.zuAt i ω).snd - uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω‖ₑ ^ 2
      = ENNReal.ofReal (∑ c, ‖Θ.Z c i ω - (sampledCand h hτ).Z c i ω‖ ^ 2) := fun ω => by
    have e := Θ.toTuple.norm_zuAt_sub_sq (sampledCand h hτ).toTuple i ω
    rw [zuAt_sampledCand, WithLp.sub_fst, WithLp.sub_snd] at e
    change _ = ENNReal.ofReal (∑ c, ‖(Θ.toTuple.bwd c).Z i ω
      - ((sampledCand h hτ).toTuple.bwd c).Z i ω‖ ^ 2)
    rw [← e, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm]
    rfl
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun c _ => hint c)
    (Eventually.of_forall fun ω => Finset.sum_nonneg fun c _ => sq_nonneg _),
    integral_finsetSum _ fun c _ => hint c]

/-- The terminal martingale error against the zero martingale of the grid sampling. -/
theorem sum_lintegral_M_eq :
    ∑ c, ∫⁻ ω, ‖Θ.M c (Fin.last N) ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (∑ c, ∫ ω, (Θ.M c (Fin.last N) ω
          - (sampledCand h hτ).M c (Fin.last N) ω) ^ 2 ∂P) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_enorm_sq_eq_ofReal_sq (Θ.memLp_M c (Fin.last N))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change _ = (_ - (0 : ℝ)) ^ 2
  rw [sub_zero]

omit [IsProbabilityMeasure P] in
/-- The second moment over a cell of a sum of jointly measurable functions splits. -/
theorem lintegral_lintegral_add_left {f g : Ω → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (S : Set ℝ) :
    ∫⁻ ω, ∫⁻ t in S, (f ω t + g ω t) ∂volume ∂P
      = ∫⁻ ω, ∫⁻ t in S, f ω t ∂volume ∂P + ∫⁻ ω, ∫⁻ t in S, g ω t ∂volume ∂P := by
  have hm : Measurable fun ω => ∫⁻ t in S, f ω t := hf.lintegral_prod_right'
  rw [← lintegral_add_left hm]
  refine lintegral_congr fun ω => ?_
  exact lintegral_add_left (hf.comp measurable_prodMk_left) _

/-- **The integrand part of `Dc` on a cell, by Pythagoras**: against the solution,
`𝔼 ∫_{tᵢ}^{tᵢ₊₁} (|Ẑᵢ − Z_t|²_F + ‖Ûᵢ − U_t‖²) dt
  = τ (𝔼|Ẑᵢ − Žᵢ|²_F + 𝔼‖Ûᵢ − Ǔᵢ‖²) + 𝔼 ∫_{tᵢ}^{tᵢ₊₁} (|Z_t − Žᵢ|²_F + ‖U_t − Ǔᵢ‖²) dt`. -/
theorem lintegral_cell_candidate_eq (i : Fin N) :
    ∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        (‖(Θ.toTuple.zuAt i ω).fst - zMat Z ω t‖ₑ ^ 2
          + ‖(Θ.toTuple.zuAt i ω).snd - uFib ν U ω t‖ₑ ^ 2) ∂volume ∂P
      = ENNReal.ofReal (T / N)
          * ENNReal.ofReal (∑ c, ∫ ω, ‖Θ.Z c i ω - (sampledCand h hτ).Z c i ω‖ ^ 2 ∂P)
        + ∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          (‖zMat Z ω t - zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω‖ₑ ^ 2
            + ‖uFib ν U ω t - uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω‖ₑ ^ 2) ∂volume ∂P := by
  have hT := pos_of_div_pos hτ
  have hw := h.toPaperWeakTuple
  have hzu := Θ.toTuple.stronglyMeasurable_zuAt i
  have hAz : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridPt T N i)]
      fun ω => (Θ.toTuple.zuAt i ω).fst :=
    (WithLp.continuous_fst ..).comp_stronglyMeasurable hzu
  have hAu : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridPt T N i)]
      fun ω => (Θ.toTuple.zuAt i ω).snd :=
    (WithLp.continuous_snd ..).comp_stronglyMeasurable hzu
  have hVz := stronglyMeasurable_zMat_of_tuple hw
  have hVu := stronglyMeasurable_uFib_of_tuple hw
  have ez := lintegral_cell_sq_eq (ℱ := enlJoint 𝒢₀ D h𝒢₀) (a := gridPt T N i)
    (b := gridPt T N (i + 1)) hVz
    ((lintegral_cell_le_horizon hT.le i.isLt _).trans_lt (zMat_energy_lt_top hw))
    hAz.aestronglyMeasurable (Θ.toTuple.memLp_zuAt i).prodLp_fst
  have eu := lintegral_cell_sq_eq (ℱ := enlJoint 𝒢₀ D h𝒢₀) (a := gridPt T N i)
    (b := gridPt T N (i + 1)) hVu
    ((lintegral_cell_le_horizon hT.le i.isLt _).trans_lt (uFib_energy_lt_top hw))
    hAu.aestronglyMeasurable (Θ.toTuple.memLp_zuAt i).prodLp_snd
  have hAz' := hAz.mono ((enlJoint 𝒢₀ D h𝒢₀).le _)
  have hAu' := hAu.mono ((enlJoint 𝒢₀ D h𝒢₀).le _)
  have hcz : StronglyMeasurable (zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i) :=
    stronglyMeasurable_zCell.mono ((enlJoint 𝒢₀ D h𝒢₀).le _)
  have hcu : StronglyMeasurable (uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i) :=
    stronglyMeasurable_uCell.mono ((enlJoint 𝒢₀ D h𝒢₀).le _)
  have hmz : Measurable fun ω => ‖(Θ.toTuple.zuAt i ω).fst
      - zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω‖ₑ ^ 2 := (hAz'.sub hcz).enorm.pow_const 2
  have hsplit : ∫⁻ ω, (‖(Θ.toTuple.zuAt i ω).fst - zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω‖ₑ ^ 2
        + ‖(Θ.toTuple.zuAt i ω).snd - uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω‖ₑ ^ 2) ∂P
      = ∫⁻ ω, ‖(Θ.toTuple.zuAt i ω).fst - zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖(Θ.toTuple.zuAt i ω).snd - uCell (enlJoint 𝒢₀ D h𝒢₀) P ν T N U i ω‖ₑ ^ 2 ∂P :=
    lintegral_add_left hmz _
  have hmz2 : Measurable (Function.uncurry fun ω t =>
      ‖zMat Z ω t - zCell (enlJoint 𝒢₀ D h𝒢₀) P T N Z i ω‖ₑ ^ 2) :=
    (hVz.sub (hcz.comp_measurable measurable_fst)).enorm.pow_const 2
  have hmz1 : Measurable
      (Function.uncurry fun ω t => ‖(Θ.toTuple.zuAt i ω).fst - zMat Z ω t‖ₑ ^ 2) :=
    ((hAz'.comp_measurable measurable_fst).sub hVz).enorm.pow_const 2
  rw [lintegral_lintegral_add_left hmz1, lintegral_lintegral_add_left hmz2,
    ← lintegral_zuAt_sub_sampled h hτ Θ i, hsplit]
  change ∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      ‖(Θ.toTuple.zuAt i ω).fst - zMat Z ω t‖ₑ ^ 2 ∂volume ∂P
    + ∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      ‖(Θ.toTuple.zuAt i ω).snd - uFib ν U ω t‖ₑ ^ 2 ∂volume ∂P = _
  rw [ez, eu, gridPt_succ_sub]
  simp only [enorm_sub_rev (zMat Z _ _), enorm_sub_rev (uFib ν U _ _)]
  change _ = _ * (∫⁻ ω, ‖(Θ.toTuple.zuAt i ω).fst - cellAvg (enlJoint 𝒢₀ D h𝒢₀) P (zMat Z)
      (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂P
    + ∫⁻ ω, ‖(Θ.toTuple.zuAt i ω).snd - cellAvg (enlJoint 𝒢₀ D h𝒢₀) P (uFib ν U)
      (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂P)
    + (∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      ‖cellAvg (enlJoint 𝒢₀ D h𝒢₀) P (zMat Z) (gridPt T N i) (gridPt T N (i + 1)) ω
        - zMat Z ω t‖ₑ ^ 2 ∂volume ∂P
      + ∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      ‖cellAvg (enlJoint 𝒢₀ D h𝒢₀) P (uFib ν U) (gridPt T N i) (gridPt T N (i + 1)) ω
        - uFib ν U ω t‖ₑ ^ 2 ∂volume ∂P)
  ring

/-- The four parts of `ENNReal.ofReal Ďπ` for `Ďπ = Dπ(Θ̂, Θ̌)`. -/
theorem ofReal_Dpi_sampled :
    ENNReal.ofReal (Θ.Dpi (sampledCand h hτ))
      = ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
          (fun k => ∑ a, ∫ ω, (Θ.X a k ω - (sampledCand h hτ).X a k ω) ^ 2 ∂P))
        + ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
          (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - (sampledCand h hτ).Y c k ω) ^ 2 ∂P))
        + ∑ i : Fin N, ENNReal.ofReal (T / N)
          * ENNReal.ofReal (∑ c, ∫ ω, ‖Θ.Z c i ω - (sampledCand h hτ).Z c i ω‖ ^ 2 ∂P)
        + ENNReal.ofReal (∑ c, ∫ ω, (Θ.M c (Fin.last N) ω
          - (sampledCand h hτ).M c (Fin.last N) ω) ^ 2 ∂P) := by
  have hsq : ∀ f : Ω → ℝ, 0 ≤ ∫ ω, f ω ^ 2 ∂P := fun f => integral_nonneg fun ω => sq_nonneg _
  have hn : ∀ f : Ω → (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)),
      0 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := fun f => integral_nonneg fun ω => sq_nonneg _
  have hX : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N + 1) => ∑ a, ∫ ω, (Θ.X a k ω - (sampledCand h hτ).X a k ω) ^ 2 ∂P) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ 0) (Finset.sum_nonneg fun a _ => hsq _)
  have hY : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N + 1) => ∑ c, ∫ ω, (Θ.Y c k ω - (sampledCand h hτ).Y c k ω) ^ 2 ∂P) :=
    Finset.le_sup'_of_le _ (Finset.mem_univ 0) (Finset.sum_nonneg fun c _ => hsq _)
  have hτ0 : 0 ≤ T / N := hτ.le
  have hZ : ∀ i : Fin N,
      0 ≤ ∑ c, ∫ ω, ‖Θ.Z c i ω - (sampledCand h hτ).Z c i ω‖ ^ 2 ∂P := fun i =>
    Finset.sum_nonneg fun c _ => hn _
  have hτeq : (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).τ = T / N := rfl
  unfold HVecCand.Dpi
  rw [hτeq, ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun c _ => hsq _),
    ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg hτ0 (hZ i)),
    ENNReal.ofReal_add hX hY,
    ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hτ0 (hZ i)]
  simp only [ENNReal.ofReal_mul hτ0]

/-- **Definition 6.1 against the grid projection, upper bound**:
`Dc(Θ̂) ≤ 3 Dπ(Θ̂, Θ̌) + 2 Reg(τ)`. -/
theorem contErr_le [NeZero N] :
    contErr T X Y Z U Θ
      ≤ 3 * ENNReal.ofReal (Θ.Dpi (sampledCand h hτ))
        + 2 * reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U := by
  have hT := pos_of_div_pos hτ
  have hN : N ≠ 0 := NeZero.ne N
  set Θc := sampledCand h hτ with hΘc
  set x := ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
    (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θc.X a k ω) ^ 2 ∂P)) with hx
  set y := ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
    (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θc.Y c k ω) ^ 2 ∂P)) with hy
  set z := ∑ i : Fin N, ENNReal.ofReal (T / N)
    * ENNReal.ofReal (∑ c, ∫ ω, ‖Θ.Z c i ω - Θc.Z c i ω‖ ^ 2 ∂P) with hz
  set w := ENNReal.ofReal (∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θc.M c (Fin.last N) ω) ^ 2 ∂P)
    with hwdef
  set rS := regState P T N X Y with hrS
  set rI := regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U with hrI
  have hxk : ∀ k, ∫⁻ ω, ‖Θ.toTuple.xAt k ω - stateVec X (gridPt T N k) ω‖ₑ ^ 2 ∂P ≤ x := fun k => by
    rw [lintegral_xAt_sub_sampled h hτ Θ k]
    exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun k =>
      ∑ a, ∫ ω, (Θ.X a k ω - Θc.X a k ω) ^ 2 ∂P) (Finset.mem_univ k))
  have hyk : ∀ k, ∫⁻ ω, ‖Θ.toTuple.yAt k ω - stateVec Y (gridPt T N k) ω‖ₑ ^ 2 ∂P ≤ y := fun k => by
    rw [lintegral_yAt_sub_sampled h hτ Θ k]
    exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun k =>
      ∑ c, ∫ ω, (Θ.Y c k ω - Θc.Y c k ω) ^ 2 ∂P) (Finset.mem_univ k))
  -- the interior supremum
  have hI : (⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      (∫⁻ ω, ‖Θ.toTuple.xAt i.castSucc ω - stateVec X t ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖Θ.toTuple.yAt i.castSucc ω - stateVec Y t ω‖ₑ ^ 2 ∂P))
      ≤ 2 * (x + y) + 2 * rS := by
    refine iSup_le fun i => iSup₂_le fun t ht => ?_
    have hti := gridPt_mem_Icc_of_le hτ (Nat.le_of_lt_succ i.castSucc.isLt)
    have hmX : AEStronglyMeasurable (fun ω => Θ.toTuple.xAt i.castSucc ω
        - stateVec X (gridPt T N i) ω) P :=
      ((Θ.toTuple.memLp_xAt i.castSucc).sub
        (memLp_stateVec_X h.toPaperWeakSolution hT hti)).aestronglyMeasurable
    have hmY : AEStronglyMeasurable (fun ω => Θ.toTuple.yAt i.castSucc ω
        - stateVec Y (gridPt T N i) ω) P :=
      ((Θ.toTuple.memLp_yAt i.castSucc).sub
        (memLp_stateVec_Y h.toPaperWeakSolution hT hti)).aestronglyMeasurable
    have hreg : ∫⁻ ω, ‖stateVec X t ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P ≤ rS :=
      le_iSup₂_of_le (i : ℕ) (Finset.mem_range.mpr i.isLt) (le_iSup₂_of_le t ht le_rfl)
    calc ∫⁻ ω, ‖Θ.toTuple.xAt i.castSucc ω - stateVec X t ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖Θ.toTuple.yAt i.castSucc ω - stateVec Y t ω‖ₑ ^ 2 ∂P
        ≤ (2 * ∫⁻ ω, ‖Θ.toTuple.xAt i.castSucc ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
            + 2 * ∫⁻ ω, ‖stateVec X t ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P)
          + (2 * ∫⁻ ω, ‖Θ.toTuple.yAt i.castSucc ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P
            + 2 * ∫⁻ ω, ‖stateVec Y t ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P) :=
          add_le_add (lintegral_enorm_sub_sq_le_two hmX) (lintegral_enorm_sub_sq_le_two hmY)
      _ = 2 * (∫⁻ ω, ‖Θ.toTuple.xAt i.castSucc ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
            + ∫⁻ ω, ‖Θ.toTuple.yAt i.castSucc ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P)
          + 2 * (∫⁻ ω, ‖stateVec X t ω - stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
            + ∫⁻ ω, ‖stateVec Y t ω - stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P) := by ring
      _ ≤ 2 * (x + y) + 2 * rS := by
          gcongr
          · exact hxk i.castSucc
          · exact hyk i.castSucc
  -- the terminal node
  have hlast : gridPt T N (Fin.last N : ℕ) = T := by rw [Fin.val_last, gridPt_self T hN]
  have hTX : ∫⁻ ω, ‖Θ.toTuple.xAt (Fin.last N) ω - stateVec X T ω‖ₑ ^ 2 ∂P ≤ x := by
    have := hxk (Fin.last N)
    rwa [hlast] at this
  have hTY : ∫⁻ ω, ‖Θ.toTuple.yAt (Fin.last N) ω - stateVec Y T ω‖ₑ ^ 2 ∂P ≤ y := by
    have := hyk (Fin.last N)
    rwa [hlast] at this
  -- the integrand part
  have hJ : ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        (‖(Θ.toTuple.zuAt i ω).fst - zMat Z ω t‖ₑ ^ 2
          + ‖(Θ.toTuple.zuAt i ω).snd - uFib ν U ω t‖ₑ ^ 2) ∂volume ∂P = z + rI := by
    simp_rw [lintegral_cell_candidate_eq h hτ Θ]
    rw [Finset.sum_add_distrib, hrI, regIntegrand, ← Fin.sum_univ_eq_sum_range]
  have hM : ∑ c, ∫⁻ ω, ‖Θ.M c (Fin.last N) ω‖ₑ ^ 2 ∂P = w := sum_lintegral_M_eq h hτ Θ
  have hreg : reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U = rS + rI := rfl
  rw [ofReal_Dpi_sampled h hτ Θ, hreg]
  unfold contErr
  rw [hJ, hM]
  calc _ ≤ (2 * (x + y) + 2 * rS) + x + y + (z + rI) + w := by gcongr
    _ ≤ 3 * (x + y + z + w) + 2 * (rS + rI) := by
        have e : 3 * (x + y + z + w) + 2 * (rS + rI)
            = ((2 * (x + y) + 2 * rS) + x + y + (z + rI) + w) + (2 * z + 2 * w + rI) := by ring
        rw [e]
        exact le_self_add

/-- **Definition 6.1 against the grid projection, lower bound**: `Dπ(Θ̂, Θ̌) ≤ 2 Dc(Θ̂)`; in
particular `Dπ(Θ̂, Θ̌) ≤ 2 (Dc(Θ̂) + Reg(τ))`, the bound (7.5). -/
theorem Dpi_le_contErr [NeZero N] :
    ENNReal.ofReal (Θ.Dpi (sampledCand h hτ)) ≤ 2 * contErr T X Y Z U Θ := by
  have hN : N ≠ 0 := NeZero.ne N
  set Θc := sampledCand h hτ with hΘc
  set I := ⨆ i : Fin N, ⨆ t ∈ Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      (∫⁻ ω, ‖Θ.toTuple.xAt i.castSucc ω - stateVec X t ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖Θ.toTuple.yAt i.castSucc ω - stateVec Y t ω‖ₑ ^ 2 ∂P) with hIdef
  set TX := ∫⁻ ω, ‖Θ.toTuple.xAt (Fin.last N) ω - stateVec X T ω‖ₑ ^ 2 ∂P with hTX
  set TY := ∫⁻ ω, ‖Θ.toTuple.yAt (Fin.last N) ω - stateVec Y T ω‖ₑ ^ 2 ∂P with hTY
  set J := ∑ i : Fin N, ∫⁻ ω, ∫⁻ t in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      (‖(Θ.toTuple.zuAt i ω).fst - zMat Z ω t‖ₑ ^ 2
        + ‖(Θ.toTuple.zuAt i ω).snd - uFib ν U ω t‖ₑ ^ 2) ∂volume ∂P with hJdef
  set Mt := ∑ c, ∫⁻ ω, ‖Θ.M c (Fin.last N) ω‖ₑ ^ 2 ∂P with hMt
  have hlast : gridPt T N (Fin.last N : ℕ) = T := by rw [Fin.val_last, gridPt_self T hN]
  have hnode : ∀ i : Fin N, gridPt T N (i.castSucc : ℕ) ∈ Set.Icc (gridPt T N i)
      (gridPt T N (i + 1)) := fun i =>
    ⟨le_rfl, gridPt_mono (pos_of_div_pos hτ).le N (Nat.le_succ _)⟩
  have hX : ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θc.X a k ω) ^ 2 ∂P)) ≤ I + TX := by
    refine ofReal_sup'_le _ fun k _ => ?_
    rw [← lintegral_xAt_sub_sampled h hτ Θ k]
    induction k using Fin.lastCases with
    | last => rw [hlast]; exact le_add_self
    | cast i =>
      have h2 : ∫⁻ ω, ‖Θ.toTuple.xAt i.castSucc ω - stateVec X (gridPt T N (i.castSucc : ℕ)) ω‖ₑ
            ^ 2 ∂P + ∫⁻ ω, ‖Θ.toTuple.yAt i.castSucc ω
            - stateVec Y (gridPt T N (i.castSucc : ℕ)) ω‖ₑ ^ 2 ∂P ≤ I :=
        le_iSup_of_le i (le_iSup₂_of_le (gridPt T N (i.castSucc : ℕ)) (hnode i) le_rfl)
      exact (le_self_add.trans h2).trans le_self_add
  have hY : ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θc.Y c k ω) ^ 2 ∂P)) ≤ I + TY := by
    refine ofReal_sup'_le _ fun k _ => ?_
    rw [← lintegral_yAt_sub_sampled h hτ Θ k]
    induction k using Fin.lastCases with
    | last => rw [hlast]; exact le_add_self
    | cast i =>
      have h2 : ∫⁻ ω, ‖Θ.toTuple.xAt i.castSucc ω - stateVec X (gridPt T N (i.castSucc : ℕ)) ω‖ₑ
            ^ 2 ∂P + ∫⁻ ω, ‖Θ.toTuple.yAt i.castSucc ω
            - stateVec Y (gridPt T N (i.castSucc : ℕ)) ω‖ₑ ^ 2 ∂P ≤ I :=
        le_iSup_of_le i (le_iSup₂_of_le (gridPt T N (i.castSucc : ℕ)) (hnode i) le_rfl)
      exact (le_add_self.trans h2).trans le_self_add
  have hZ : ∑ i : Fin N, ENNReal.ofReal (T / N)
      * ENNReal.ofReal (∑ c, ∫ ω, ‖Θ.Z c i ω - Θc.Z c i ω‖ ^ 2 ∂P) ≤ J := by
    rw [hJdef]
    simp_rw [lintegral_cell_candidate_eq h hτ Θ]
    exact Finset.sum_le_sum fun i _ => le_self_add
  have hM := (sum_lintegral_M_eq h hτ Θ).symm
  rw [ofReal_Dpi_sampled h hτ Θ]
  unfold contErr
  rw [← hIdef, ← hTX, ← hTY, ← hJdef, ← hMt, hM]
  calc _ ≤ (I + TX) + (I + TY) + J + Mt := by gcongr
    _ ≤ 2 * (I + TX + TY + J + Mt) := by
        have e : 2 * (I + TX + TY + J + Mt)
            = ((I + TX) + (I + TY) + J + Mt) + (TX + TY + J + Mt) := by
          ring
        rw [e]
        exact le_self_add

end Sampled

end APosteriori
