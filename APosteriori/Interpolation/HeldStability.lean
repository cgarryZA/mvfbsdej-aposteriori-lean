/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Interpolation.HeldTuple

/-!
# The residuals of a held interpolation

A held interpolation with error `e` of nodal tuples on the uniform grid with step `τ` solves the
system up to residuals whose squared size is at most a constant times
`(τ + ω(τ)²)(1 + ∑_i τ 𝔼|θ_i|²_H) + e`, with `ω` the time modulus of the coefficients, and
`∑_i τ 𝔼|θ_i|²_H` is bounded by the size of a tuple and its distance to the interpolation.

## Main statements

* `IsHeldInterp.sum_residual_le` — the size of the residuals of the coefficients.
* `IsHeldInterp.sum_node_le` — the size of the nodal tuples by the distance to a tuple.
-/

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Existence
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.Law MVFBSDEJ.WellPosedness.BrownianPoisson
  LevyStochCalc.BSDEJ.Solves

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {ν : Measure E}
  [SigmaFinite ν] {P : Measure Ω} [IsProbabilityMeasure P] {n m d : ℕ}

section Cells

variable {T : ℝ} {N : ℕ}

/-- **The integral over the horizon from bounds on the cells**: if `f ≤ c_i` at almost every time of
`(t_i, t_{i+1}]` for each `i < N`, then `∫_0^T f ≤ ∑_i τ c_i`. -/
theorem setLIntegral_le_sum_cells (hT : 0 < T) (hN : 0 < N) {f : ℝ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (h : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ i < N,
      s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)) → f s ≤ c i) :
    ∫⁻ s in Set.Icc (0 : ℝ) T, f s ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (T / N) * c i := by
  rw [← sum_setLIntegral_cells hT.le hN.ne']
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (gridPt T N i) (gridPt T N (i + 1)))), f s ≤ c i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans (Icc_gridPt_subset hT.le hi')) h,
      ae_restrict_mem measurableSet_Ioc] with s hs hsI
    exact hs i hi' hsI
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  refine (lintegral_mono_ae hae).trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Ioc, gridPt_succ_sub, mul_comm]

/-- The steps of the grid sum to the horizon. -/
theorem sum_ofReal_step (T : ℝ) (hN : 0 < N) :
    ∑ _i ∈ Finset.range N, ENNReal.ofReal (T / N) = ENNReal.ofReal T := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hN'.le, mul_div_cancel₀ _ hN'.ne']

omit [IsProbabilityMeasure P] in
/-- **The energy of a process held on the cells**: if `V = A_i` on `(t_i, t_{i+1}]`, then
`∑_i τ 𝔼‖A_i‖² ≤ 𝔼 ∫_0^T ‖V_s‖² ds`. -/
theorem sum_step_mul_lintegral_sq_le {H : Type*} [NormedAddCommGroup H] (hT : 0 < T) (hN : 0 < N)
    {V : Ω → ℝ → H} {A : ℕ → Ω → H}
    (hVA : ∀ i < N, ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω, V ω s = A i ω) :
    ∑ i ∈ Finset.range N, ENNReal.ofReal (T / N) * ∫⁻ ω, ‖A i ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P := by
  calc _ = ∑ i ∈ Finset.range N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖V ω s‖ₑ ^ 2 ∂volume ∂P := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω => ?_
        rw [← setLIntegral_congr Ioc_ae_eq_Icc, setLIntegral_congr_fun measurableSet_Ioc
          (g := fun _ => ‖A i ω‖ₑ ^ 2) fun s hs => by
            simp only [hVA i (Finset.mem_range.mp hi) s hs ω],
          setLIntegral_const, Real.volume_Ioc, gridPt_succ_sub, mul_comm]
    _ ≤ ∫⁻ ω, ∑ i ∈ Finset.range N, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖V ω s‖ₑ ^ 2 ∂volume ∂P := le_lintegral_finsetSum _ _
    _ = _ := lintegral_congr fun ω => sum_setLIntegral_cells hT.le hN.ne' _

end Cells

variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T L : ℝ} {N : ℕ}
  [MeasurableSpace.CountablyGenerated E] {C : Coeffs ν n m d}
  {θ : ℕ → Ω → TupleH ν n m d} {e : ℝ≥0∞} {x₀ : Fin n → Ω → ℝ} {b : Fin n → Ω → ℝ → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {σ : Fin n → ℝ → Ω → Fin d → ℝ} {η : Fin n → ℝ → Ω → E → ℝ}
  {y₀ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
  {ξ₀ : Fin n → Ω → ℝ} {X' : Fin n → ℝ → Ω → ℝ} {Y' : Fin m → ℝ → Ω → ℝ}
  {Z' : Fin m → ℝ → Ω → Fin d → ℝ} {U' : Fin m → ℝ → Ω → E → ℝ} {γ' : Fin n → ℝ → Ω → E → ℝ}
  {cG α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}

namespace IsHeldInterp

/-- The equation of `Y` in backward form, with its value at the horizon as terminal value. -/
theorem linearBSDEJ (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U) (hT : 0 < T)
    (c : Fin m) : LinearBSDEJ D ℱ hℱW hℱN T (Y c T) (fun ω s => -φ c ω s) (Y c) (Z c) (U c) :=
  (h.bwd c).linearBSDEJ hT.le

/-- The interpolation is a progressive tuple. -/
theorem progTuple (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U) (hT : 0 < T) :
    ProgTuple ℱ P ν T X Y Z U :=
  ProgTuple.of_legs h.fwd (h.linearBSDEJ hT)

/-- The states of the interpolation have finite energy. -/
theorem energy_ne_top (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    (∀ a, Brownian.Ito.energy P T (fun ω s => X a s ω) ≠ ⊤)
      ∧ ∀ c, Brownian.Ito.energy P T (fun ω s => Y c s ω) ≠ ⊤ :=
  ⟨fun a => (energy_le_of_biSup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (((h.fwd a).linearBSDEJ hT.le).lintegral_biSup_sq_lt_top 𝒲 hℱ0 hnull hT))).ne,
    fun c => (energy_le_of_biSup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((h.linearBSDEJ hT c).lintegral_biSup_sq_lt_top 𝒲 hℱ0 hnull hT))).ne⟩

/-- **The residuals of the coefficients along the interpolation**: the energies of
`b(·, Θ) − b`, `σ(·, Θ) − σ`, `h(·, Θ) − η` and `f(·, Θ) + φ` sum to at most
`∑_i τ [20 L² δ_i + 24 ω(τ)² (1 + 2 𝔼|θ_i|²_H)]`, where `δ_i` is the bound on the distance to the
nodal tuple in the cell. -/
theorem sum_residual_le (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hN : 0 < N) (hC : CoeffBorel T C) (hL : DiagonalLipschitzH ℱ P T L C)
    (hLn : ∀ i < N, APosteriori.DiagonalLipschitzHAt ℱ P (gridPt T N i) L C) {B : ℝ≥0∞}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, originSq C t ≤ B) :
    ∑ a, Brownian.Ito.energy P T (fun ω s => driftProc P T C X Y Z U a ω s - b a ω s)
        + ∑ a, ∑ j, Brownian.Ito.energy P T
          (fun ω s => diffusionProc P T C X Y Z U a s ω j - σ a s ω j)
        + ∑ a, Poisson.Compensated.markedEnergy P ν T
          (fun ω s x => jumpProc T (coeffJump P T C X Y Z U) a s ω x - η a s ω x)
        + ∑ c, Brownian.Ito.energy P T (fun ω s => driverProc P T C X Y Z U c ω s - -φ c ω s)
      ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (T / N) * (ENNReal.ofReal (20 * L ^ 2)
          * (2 * (3 * (ENNReal.ofReal T + d + 1) * ENNReal.ofReal (T / N)
            * ((ENNReal.ofReal (20 * L ^ 2) + 1) * ∫⁻ ω, ENNReal.ofReal (channelSq (θ i ω)) ∂P
              + 2 * B)) + 2 * e)
          + 24 * timeModulus T C (T / N) ^ 2
            * (1 + 2 * ∫⁻ ω, ENNReal.ofReal (channelSq (θ i ω)) ∂P)) := by
  have hΘ := h.progTuple hT
  have hcr := hC.crossEval hΘ
  obtain ⟨hXe, hYe⟩ := h.energy_ne_top 𝒲 hℱ0 hnull hT
  refine (sum_energy_le_of_ae_le (P := P) (ν := ν)
    (x := fun a ω s => driftProc P T C X Y Z U a ω s - b a ω s)
    (z := fun a j ω s => diffusionProc P T C X Y Z U a s ω j - σ a s ω j)
    (u := fun a ω s x => jumpProc T (coeffJump P T C X Y Z U) a s ω x - η a s ω x)
    (y := fun c ω s => driverProc P T C X Y Z U c ω s - -φ c ω s)
    (fun a => (hcr.b_meas a).sub (h.fwd a).b_meas)
    (fun a j => (hcr.σ_meas a j).sub ((h.fwd a).σ_meas j))
    (fun a => (hcr.h_meas a).sub (h.fwd a).γ_meas)
    (fun c => (hcr.f_meas c).sub (h.linearBSDEJ hT c).φ_meas)
    (ae_of_all _ fun s => le_rfl)).trans (setLIntegral_le_sum_cells hT hN ?_)
  filter_upwards [hL, ae_restrict_mem measurableSet_Icc, hΘ.ae_memLp_tupleAt hXe hYe]
    with s hLs hs hm i hi hsi
  have ht : gridPt T N i ∈ Set.Icc (0 : ℝ) T :=
    ⟨gridPt_nonneg hT.le N i, gridPt_le hT.le hi.le⟩
  refine le_trans ?_ ((h.lintegral_freezeSqAt_le hT hi hsi hLs (hΘ.stronglyMeasurable_tupleAt s)
    hm).trans (add_le_add (mul_le_mul_right
      (h.lintegral_channelSq_sub_le hT hi (hLn i hi) (hB _ ht) hsi) _) le_rfl))
  refine lintegral_mono fun ω => ?_
  have eb : toLp 2 (fun a => driftProc P T C X Y Z U a ω s - b a ω s)
      = C.b s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
        - C.b (gridPt T N i) (θ i ω) (lawP2 P (θ i)) := by
    rw [← h.b_eq i hi s hsi ω]
    ext a
    simp [driftProc_of_mem hs]
  have eσ : toLp 2 (fun p : Fin n × Fin d =>
        diffusionProc P T C X Y Z U p.1 s ω p.2 - σ p.1 s ω p.2)
      = C.σ s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
        - C.σ (gridPt T N i) (θ i ω) (lawP2 P (θ i)) := by
    rw [← h.σ_eq i hi s hsi ω]
    ext p
    simp [diffusionProc_of_mem hs]
  have ef : toLp 2 (fun c => driverProc P T C X Y Z U c ω s - -φ c ω s)
      = C.f s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
        - C.f (gridPt T N i) (θ i ω) (lawP2 P (θ i)) := by
    rw [← neg_neg (C.f (gridPt T N i) _ _), ← h.φ_eq i hi s hsi ω]
    ext c
    simp [driverProc_of_mem hs]
  have eh : (fun x => (toLp 2 fun a => jumpProc T (coeffJump P T C X Y Z U) a s ω x - η a s ω x :
        EuclideanSpace ℝ (Fin n)))
      =ᵐ[ν] (C.h s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s))
        - C.h (gridPt T N i) (θ i ω) (lawP2 P (θ i)) : Lp (EuclideanSpace ℝ (Fin n)) 2 ν) := by
    filter_upwards [coeffJump_ae_eq (P := P) (T := T) (C := C) (X := X) (Y := Y) (Z := Z) (U := U)
      hs ω, h.η_eq i hi s hsi ω, Lp.coeFn_sub
      (C.h s (tupleAt ν X Y Z U s ω) (lawP2 P (tupleAt ν X Y Z U s)))
      (C.h (gridPt T N i) (θ i ω) (lawP2 P (θ i)))] with x h1 h2 h3
    rw [h3, Pi.sub_apply, ← h1, ← h2]
    ext a
    simp [jumpProc_of_mem hs]
  unfold freezeSqAt
  rw [esq_eq_enorm_sq, sum_esq_eq_enorm_sq (fun a j => diffusionProc P T C X Y Z U a s ω j
    - σ a s ω j), esq_eq_enorm_sq (fun c => driverProc P T C X Y Z U c ω s - -φ c ω s), eb, eσ, ef]
  rw [add_right_comm (_ + _) (‖C.f _ _ _ - _‖ₑ ^ 2)]
  gcongr
  exact sum_lintegral_le_enorm_sq eh

omit [SigmaFinite ν] [IsProbabilityMeasure P] [MeasurableSpace.CountablyGenerated E] in
/-- The expected squared norm of a tuple is the sum of those of its channels. -/
theorem _root_.APosteriori.lintegral_ofReal_channelSq {Θ : Ω → TupleH ν n m d}
    (hΘ : AEStronglyMeasurable Θ P) :
    ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω)) ∂P
      = ∫⁻ ω, ‖(Θ ω).1‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖(Θ ω).2.1‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖(Θ ω).2.2.1‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖(Θ ω).2.2.2‖ₑ ^ 2 ∂P := by
  have m1 : AEMeasurable (fun ω => ‖(Θ ω).1‖ₑ ^ 2) P := hΘ.fst.enorm.pow_const 2
  have m2 : AEMeasurable (fun ω => ‖(Θ ω).2.1‖ₑ ^ 2) P := hΘ.snd.fst.enorm.pow_const 2
  have m3 : AEMeasurable (fun ω => ‖(Θ ω).2.2.1‖ₑ ^ 2) P := hΘ.snd.snd.fst.enorm.pow_const 2
  have m12 : AEMeasurable (fun ω => ‖(Θ ω).1‖ₑ ^ 2 + ‖(Θ ω).2.1‖ₑ ^ 2) P := m1.add m2
  have m123 : AEMeasurable (fun ω => ‖(Θ ω).1‖ₑ ^ 2 + ‖(Θ ω).2.1‖ₑ ^ 2 + ‖(Θ ω).2.2.1‖ₑ ^ 2) P :=
    m12.add m3
  rw [lintegral_congr fun ω => ofReal_channelSq (Θ ω), lintegral_add_left' m123,
    lintegral_add_left' m12, lintegral_add_left' m1]

omit [SigmaFinite ν] [IsProbabilityMeasure P] [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] in
/-- `𝔼|V_t|² ≤ 2 𝔼 sup_s |V'_s|² + 2 𝔼 sup_s |V'_s − V_s|²`. -/
theorem _root_.APosteriori.lintegral_stateVec_sq_le {k : ℕ} {V V' : Fin k → ℝ → Ω → ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hm : ∀ i, Measurable (V' i t)) :
    ∫⁻ ω, ‖stateVec V t ω‖ₑ ^ 2 ∂P
      ≤ 2 * ∫⁻ ω, (⨆ s ∈ Set.Icc (0 : ℝ) T, esq (fun i => V' i s ω)) ∂P
        + 2 * ∫⁻ ω, (⨆ s ∈ Set.Icc (0 : ℝ) T, esq (fun i => V' i s ω - V i s ω)) ∂P := by
  have hmv : Measurable (stateVec V' t) := measurable_toLp_of_forall hm
  calc _ ≤ ∫⁻ ω, (2 * ‖stateVec V' t ω‖ₑ ^ 2 + 2 * ‖stateVec V' t ω - stateVec V t ω‖ₑ ^ 2) ∂P :=
        lintegral_mono fun ω => by
          simpa using enorm_sub_sq_le_two_mul_add (0 : EuclideanSpace ℝ (Fin k))
            (stateVec V' t ω) (stateVec V t ω)
    _ = 2 * ∫⁻ ω, esq (fun i => V' i t ω) ∂P + 2 * ∫⁻ ω, esq (fun i => V' i t ω - V i t ω) ∂P := by
        rw [lintegral_add_left ((hmv.enorm.pow_const 2).const_mul 2),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
        congr 2
        · exact lintegral_congr fun ω => (esq_eq_enorm_sq _).symm
        · exact lintegral_congr fun ω => (esq_eq_enorm_sq fun i => V' i t ω - V i t ω).symm
    _ ≤ _ := by
        exact add_le_add (mul_le_mul_right (lintegral_esq_le_lintegral_biSup_esq V' ht) 2)
          (mul_le_mul_right (lintegral_esq_le_lintegral_biSup_esq
            (fun i t ω => V' i t ω - V i t ω) ht) 2)

/-- **The size of a nodal tuple** by a bound `R` on the state of the interpolation at the node:
`𝔼|θ_i|²_H ≤ 2 R + 2 e + 𝔼|z_i|² + 𝔼‖u_i‖²`. -/
theorem lintegral_node_sq_le (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U)
    {i : ℕ} (hi : i < N) {R : ℝ≥0∞} (hR : ∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
      + ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P ≤ R) :
    ∫⁻ ω, ENNReal.ofReal (channelSq (θ i ω)) ∂P
      ≤ 2 * R + 2 * e
        + (∫⁻ ω, ‖(θ i ω).2.2.1‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖(θ i ω).2.2.2‖ₑ ^ 2 ∂P) := by
  have hmY : ∀ r, Measurable (stateVec Y r) := fun r => measurable_toLp_of_forall fun a =>
    ((h.bwd a).X_adapted r).mono (ℱ.le r) le_rfl
  have hθm := (h.node_memLp i hi).aestronglyMeasurable
  have hy : ∫⁻ ω, ‖(θ i ω).2.1‖ₑ ^ 2 ∂P
      ≤ 2 * ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P + 2 * e := by
    calc _ ≤ ∫⁻ ω, (2 * ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2
          + 2 * ‖stateVec Y (gridPt T N i) ω - (θ i ω).2.1‖ₑ ^ 2) ∂P :=
          lintegral_mono fun ω => by
            simpa using enorm_sub_sq_le_two_mul_add (0 : EuclideanSpace ℝ (Fin m))
              (stateVec Y (gridPt T N i) ω) (θ i ω).2.1
      _ = 2 * ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P
          + 2 * ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω - (θ i ω).2.1‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left (((hmY _).enorm.pow_const 2).const_mul 2),
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ _ := by
          gcongr
          exact h.Y_node i hi
  have hx : ∫⁻ ω, ‖(θ i ω).1‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P :=
    lintegral_congr_ae ((h.X_node i hi).mono fun ω hω => by
      have hω' : stateVec X (gridPt T N i) ω = (θ i ω).1 := hω
      simp only [hω'])
  calc _ = ∫⁻ ω, ‖(θ i ω).1‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖(θ i ω).2.1‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖(θ i ω).2.2.1‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖(θ i ω).2.2.2‖ₑ ^ 2 ∂P := by
        exact lintegral_ofReal_channelSq hθm
    _ ≤ 2 * ∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
        + (2 * ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P + 2 * e)
        + ∫⁻ ω, ‖(θ i ω).2.2.1‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖(θ i ω).2.2.2‖ₑ ^ 2 ∂P := by
        rw [hx]
        gcongr
        rw [two_mul]
        exact le_self_add
    _ = 2 * (∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P) + 2 * e
        + (∫⁻ ω, ‖(θ i ω).2.2.1‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖(θ i ω).2.2.2‖ₑ ^ 2 ∂P) := by ring
    _ ≤ _ := by
        gcongr

/-- **The size of the nodal tuples**: for a progressive tuple `Θ'` with size `M` and distance `S`
to the interpolation, `∑_i τ 𝔼|θ_i|²_H ≤ (2 T + 1)(2 M + 2 S) + 2 T e`. -/
theorem sum_node_le (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U)
    (hT : 0 < T) (hN : 0 < N) (hΘ' : ProgTuple ℱ P ν T X' Y' Z' U') :
    ∑ i ∈ Finset.range N,
        ENNReal.ofReal (T / N) * ∫⁻ ω, ENNReal.ofReal (channelSq (θ i ω)) ∂P
      ≤ (2 * ENNReal.ofReal T + 1) * (2 * supSize P ν T X' Y' Z' U'
          + 2 * supSize P ν T (fun a t ω => X' a t ω - X a t ω) (fun c t ω => Y' c t ω - Y c t ω)
            (fun c t ω j => Z' c t ω j - Z c t ω j) (fun c t ω x => U' c t ω x - U c t ω x))
        + 2 * ENNReal.ofReal T * e := by
  have hΘ := h.progTuple hT
  have hUm : ∀ c, Measurable fun p : Ω × ℝ × E => U c p.2.1 p.1 p.2.2 := hΘ.U_meas
  set τ := ENNReal.ofReal (T / N)
  set R := 2 * supSize P ν T X' Y' Z' U'
    + 2 * supSize P ν T (fun a t ω => X' a t ω - X a t ω) (fun c t ω => Y' c t ω - Y c t ω)
      (fun c t ω j => Z' c t ω j - Z c t ω j) (fun c t ω x => U' c t ω x - U c t ω x) with hR
  have hs1 : ∀ a b z u : ℝ≥0∞, a + b ≤ a + b + z + u := fun a b z u =>
    le_self_add.trans le_self_add
  have hs2 : ∀ a b z u : ℝ≥0∞, z + u ≤ a + b + z + u := fun a b z u => by
    rw [add_assoc (a + b)]
    exact le_add_self
  -- the states
  have hst : ∀ i < N, ∫⁻ ω, ‖stateVec X (gridPt T N i) ω‖ₑ ^ 2 ∂P
      + ∫⁻ ω, ‖stateVec Y (gridPt T N i) ω‖ₑ ^ 2 ∂P ≤ R := by
    intro i hi
    have ht : gridPt T N i ∈ Set.Icc (0 : ℝ) T :=
      ⟨gridPt_nonneg hT.le N i, gridPt_le hT.le hi.le⟩
    refine (add_le_add (lintegral_stateVec_sq_le (V' := X') ht fun a =>
      (hΘ'.X_adapted a _).mono (ℱ.le _) le_rfl) (lintegral_stateVec_sq_le (V' := Y') ht fun a =>
      (hΘ'.Y_adapted a _).mono (ℱ.le _) le_rfl)).trans ?_
    rw [add_add_add_comm, ← mul_add, ← mul_add, hR]
    exact add_le_add (mul_le_mul_right (hs1 _ _ _ _) 2) (mul_le_mul_right (hs1 _ _ _ _) 2)
  -- the integrands
  have hen : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P
      + ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P ≤ R := by
    have hz : ∀ c j, Brownian.Ito.energy P T (fun ω s => Z c s ω j)
        ≤ 2 * Brownian.Ito.energy P T (fun ω s => Z' c s ω j)
          + 2 * Brownian.Ito.energy P T (fun ω s => Z' c s ω j - Z c s ω j) := fun c j => by
      have h1 := energy_add_le (P := P) (T := T) (hΘ'.Z_meas c j)
        (fun ω s => Z c s ω j - Z' c s ω j)
      rw [energy_sub_comm] at h1
      simpa only [add_sub_cancel] using h1
    have hu : ∀ c, Poisson.Compensated.markedEnergy P ν T (fun ω s x => U c s ω x)
        ≤ 2 * Poisson.Compensated.markedEnergy P ν T (fun ω s x => U' c s ω x)
          + 2 * Poisson.Compensated.markedEnergy P ν T (fun ω s x => U' c s ω x - U c s ω x) :=
      fun c => by
        have h1 := markedEnergy_add_le (P := P) (T := T) (ν := ν)
          (φ₁ := fun ω s x => U' c s ω x) (hΘ'.U_meas c)
          (fun ω s x => U c s ω x - U' c s ω x)
        rw [markedEnergy_sub_comm] at h1
        simpa only [add_sub_cancel] using h1
    calc _ ≤ ∑ c, ∑ j, Brownian.Ito.energy P T (fun ω s => Z c s ω j)
          + ∑ c, Poisson.Compensated.markedEnergy P ν T (fun ω s x => U c s ω x) :=
          add_le_add (lintegral_zMat_sq hΘ.Z_meas _).le (lintegral_uFib_sq_le hUm _)
      _ ≤ ∑ c, ∑ j, (2 * Brownian.Ito.energy P T (fun ω s => Z' c s ω j)
            + 2 * Brownian.Ito.energy P T (fun ω s => Z' c s ω j - Z c s ω j))
          + ∑ c, (2 * Poisson.Compensated.markedEnergy P ν T (fun ω s x => U' c s ω x)
            + 2 * Poisson.Compensated.markedEnergy P ν T
              (fun ω s x => U' c s ω x - U c s ω x)) :=
          add_le_add (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => hz c j)
            (Finset.sum_le_sum fun c _ => hu c)
      _ ≤ R := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [add_add_add_comm, ← mul_add, ← mul_add, hR]
          exact add_le_add (mul_le_mul_right (hs2 _ _ _ _) 2) (mul_le_mul_right (hs2 _ _ _ _) 2)
  -- the integrand channels of the nodal tuples as cell energies
  have hcell : ∑ i ∈ Finset.range N, (τ * ∫⁻ ω, ‖(θ i ω).2.2.1‖ₑ ^ 2 ∂P
      + τ * ∫⁻ ω, ‖(θ i ω).2.2.2‖ₑ ^ 2 ∂P) ≤ R := by
    rw [Finset.sum_add_distrib]
    have hz := sum_step_mul_lintegral_sq_le (P := P) hT hN (V := zMat Z)
      (A := fun i ω => (θ i ω).2.2.1) h.Z_eq
    have hu := sum_step_mul_lintegral_sq_le (P := P) hT hN (V := uFib ν U)
      (A := fun i ω => (θ i ω).2.2.2) fun i hi s hs ω => h.uLift_eq hi hs ω
    exact (add_le_add hz hu).trans hen
  clear_value R
  calc _ ≤ ∑ i ∈ Finset.range N, (τ * (2 * R + 2 * e) + (τ * ∫⁻ ω, ‖(θ i ω).2.2.1‖ₑ ^ 2 ∂P
          + τ * ∫⁻ ω, ‖(θ i ω).2.2.2‖ₑ ^ 2 ∂P)) :=
        Finset.sum_le_sum fun i hi => by
          refine (mul_le_mul_right (h.lintegral_node_sq_le (Finset.mem_range.mp hi)
            (hst i (Finset.mem_range.mp hi))) _).trans (le_of_eq ?_)
          ring
    _ ≤ ENNReal.ofReal T * (2 * R + 2 * e) + R := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_ofReal_step T hN]
        exact add_le_add le_rfl hcell
    _ = _ := by ring

end IsHeldInterp

end APosteriori
