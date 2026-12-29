/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecEnlTheorems
import APosteriori.Interpolation.Scheme
import APosteriori.Prop66

/-!
# The path-regularity modulus and the orthogonal martingale of the scheme

Let `(X, Y, Z, U)` solve the system under Assumptions 2.2–2.5 and 5.4, and let `Θπ` be the exact
solution of the discrete scheme on the uniform grid with step `τ`, with the same initial value and
with terminal value `Mπ_N` of its orthogonal martingale. With `ω` the time modulus of the
coefficients, `Reg(τ) ≤ K (τ + ω(τ)² + 𝔼|Mπ_N|²)` on every grid, and
`𝔼|Mπ_N|² ≤ K (ω(τ)² + Reg(τ))` on fine grids, for every σ-finite mark measure.

## Main statements

* `regIntegrand_le_sum_energy` — the integrand part by the distance to a held interpolation.
* `SolutionSEnl.exists_regIntegrand_le_martingale`, `SolutionSEnl.exists_reg_le_martingale` — the
  upper bounds for the modulus.
* `SolutionSEnl.exists_martingale_le_reg` — the converse bound.
* `SolutionSEnl.exists_scheme_reg_two_sided` — both bounds along solutions of the scheme.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp
open scoped ENNReal NNReal

namespace APosteriori
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ
  MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.Existence MVFBSDEJ.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.Stability MVFBSDEJ.WellPosedness.System
  APosteriori.WellPosedness.System APosteriori.WellPosedness.Spec
  MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.Law

universe u v w

/-- The cells `(t_i, t_{i+1}]` of a uniform grid cover `(0, T]`. -/
theorem exists_mem_Ioc_gridPt {T s : ℝ} {N : ℕ} (hN : 0 < N) (hs : 0 < s)
    (hsT : s ≤ T) : ∃ i < N, s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)) := by
  have hex : ∃ k : ℕ, s ≤ gridPt T N k := ⟨N, by rwa [gridPt_self T hN.ne']⟩
  classical
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have h1 := Nat.find_spec hex
    rw [h, gridPt_zero] at h1
    exact h1.not_gt hs
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h2 : Nat.find hex ≤ N := Nat.find_min' hex (by rwa [gridPt_self T hN.ne'])
  refine ⟨i, by omega, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  have h3 := Nat.find_spec hex
  rwa [hi] at h3

section Fibre

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {k : ℕ}

/-- The distance in `L²(ν; ℝᵏ)` of two vectors, the second square integrable, is at most the sum
of the `L²(ν)` distances of their coordinates. -/
theorem enorm_uLift_sub_sq_le {f g : E → Fin k → ℝ} (hf : ∀ i, Measurable fun e => f e i)
    (hg : ∀ i, Measurable fun e => g e i)
    (hg2 : MemLp (fun e => (toLp 2 (g e) : EuclideanSpace ℝ (Fin k))) 2 ν) :
    ‖uLift ν f - uLift ν g‖ₑ ^ 2 ≤ ∑ i, ∫⁻ e, ‖f e i - g e i‖ₑ ^ 2 ∂ν := by
  by_cases hR : ∑ i, ∫⁻ e, ‖f e i - g e i‖ₑ ^ 2 ∂ν = ⊤
  · rw [hR]
    exact le_top
  have hs : ∑ i, ∫⁻ e, ‖f e i - g e i‖ₑ ^ 2 ∂ν
      = ∫⁻ e, ‖(toLp 2 (f e) - toLp 2 (g e) : EuclideanSpace ℝ (Fin k))‖ₑ ^ 2 ∂ν := by
    refine (lintegral_finsetSum' _ fun i _ =>
      ((hf i).sub (hg i)).enorm.aemeasurable.pow_const 2).symm.trans (lintegral_congr fun e => ?_)
    rw [← WithLp.toLp_sub, enorm_toLp_sq]
    rfl
  have hfm : AEStronglyMeasurable (fun e => (toLp 2 (f e) : EuclideanSpace ℝ (Fin k))) ν :=
    (measurable_toLp_of_forall hf).aestronglyMeasurable
  have hd : MemLp (fun e => (toLp 2 (f e) - toLp 2 (g e) : EuclideanSpace ℝ (Fin k))) 2 ν := by
    refine ⟨hfm.sub hg2.1, ?_⟩
    have h1 : eLpNorm (fun e => (toLp 2 (f e) - toLp 2 (g e) : EuclideanSpace ℝ (Fin k))) 2 ν ^ 2
        ≠ ⊤ := by
      rw [eLpNorm_two_sq, ← hs]
      exact hR
    exact lt_top_iff_ne_top.mpr fun h => h1 (by rw [h]; rfl)
  have hf2 : MemLp (fun e => (toLp 2 (f e) : EuclideanSpace ℝ (Fin k))) 2 ν := by
    have h1 := hd.add hg2
    refine (memLp_congr_ae (ae_of_all _ fun e => ?_)).mp h1
    simp
  rw [uLift_of_memLp hf2, uLift_of_memLp hg2, ← MemLp.toLp_sub, Lp.enorm_toLp, eLpNorm_two_sq, hs]
  exact le_rfl

end Fibre

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
  {n m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyDriver.{u, v, w} P d ν}

section Integrand

variable {ℱ : Filtration ℝ mΩ}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ} {N : ℕ} {C : Coeffs ν n m d}
  {θ : ℕ → Ω → TupleH ν n m d} {e : ℝ≥0∞} {x₀ : Fin n → Ω → ℝ} {b : Fin n → Ω → ℝ → ℝ}
  {X : Fin n → ℝ → Ω → ℝ} {σ : Fin n → ℝ → Ω → Fin d → ℝ} {η : Fin n → ℝ → Ω → E → ℝ}
  {y₀ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ}
  {X' : Fin n → ℝ → Ω → ℝ} {Y' : Fin m → ℝ → Ω → ℝ} {Z' : Fin m → ℝ → Ω → Fin d → ℝ}
  {U' : Fin m → ℝ → Ω → E → ℝ}

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [MeasurableSpace E]
  [IsProbabilityMeasure P] in
/-- **The cell defect by the distance to a held process**: if `W = A_i` on `(t_i, t_{i+1}]` with
`A_i ∈ L²` measurable at `t_i`, then the cell defect of `V` is at most `𝔼 ∫_0^T ‖V_s − W_s‖² ds`. -/
theorem cellDefect_le_of_held [IsFiniteMeasure P] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hT : 0 < T) (hN : 0 < N) {V W : Ω → ℝ → H}
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {A : ℕ → Ω → H}
    (hA : ∀ i < N, StronglyMeasurable[ℱ (gridPt T N i)] (A i)) (hA2 : ∀ i < N, MemLp (A i) 2 P)
    (hWA : ∀ i < N, ∀ s ∈ Set.Ioc (gridPt T N i) (gridPt T N (i + 1)), ∀ ω, W ω s = A i ω) :
    cellDefect ℱ P T N V ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s - W ω s‖ₑ ^ 2 ∂volume ∂P := by
  calc _ ≤ ∑ i ∈ Finset.range N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖V ω s - W ω s‖ₑ ^ 2 ∂volume ∂P := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        refine (lintegral_cell_sq_le (ℱ := ℱ) hV
          ((lintegral_cell_le_horizon hT.le hi' V).trans_lt hq)
          (hA i hi').aestronglyMeasurable (hA2 i hi')).trans (le_of_eq ?_)
        refine lintegral_congr fun ω => ?_
        rw [← setLIntegral_congr Ioc_ae_eq_Icc, ← setLIntegral_congr Ioc_ae_eq_Icc]
        exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => by
          simp only [hWA i hi' s hs ω]
    _ ≤ ∫⁻ ω, ∑ i ∈ Finset.range N, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖V ω s - W ω s‖ₑ ^ 2 ∂volume ∂P := le_lintegral_finsetSum _ _
    _ = _ := lintegral_congr fun ω => sum_setLIntegral_cells hT.le hN.ne' _

/-- **The integrand part of the path-regularity modulus by the distance to a held interpolation**:
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} (|Z'_s − Ž'_i|² + ‖U'_s − Ǔ'_i‖²) ds ≤ 𝔼 ∫_0^T (|Z' − Z|² + ‖U' − U‖²) ds`
when `Z` and `U` are held on the cells. -/
theorem regIntegrand_le_sum_energy
    (h : IsHeldInterp D ℱ hℱW hℱN T N C θ e x₀ b X σ η y₀ φ Y Z U) (hT : 0 < T) (hN : 0 < N)
    (ht : PaperWeakTuple ℱ P ν T X' Y' Z' U') :
    regIntegrand ℱ P ν T N Z' U'
      ≤ ∑ c, ∑ j, Brownian.Ito.energy P T (fun ω s => Z' c s ω j - Z c s ω j)
        + ∑ c, Poisson.Compensated.markedEnergy P ν T (fun ω s x => U' c s ω x - U c s ω x) := by
  have hΘ := h.progTuple hT
  have hZm := measurable_Z_of_tuple ht
  have hUm := measurable_U_of_tuple ht
  have hUm' : ∀ c, Measurable fun p : Ω × ℝ × E => U c p.2.1 p.1 p.2.2 := hΘ.U_meas
  rw [regIntegrand_eq ht]
  refine add_le_add ?_ ?_
  · refine (cellDefect_le_of_held (W := zMat Z) (A := fun i ω => (θ i ω).2.2.1) hT hN
      (stronglyMeasurable_zMat_of_tuple ht) (zMat_energy_lt_top ht)
      (fun i hi => (h.node_meas i hi).snd.snd.fst) (fun i hi => (h.node_memLp i hi).snd.snd.fst)
      h.Z_eq).trans (le_of_eq ?_)
    exact lintegral_zMat_sq (P := P) (Z := fun c s ω j => Z' c s ω j - Z c s ω j)
      (fun c j => (hZm c j).sub (hΘ.Z_meas c j)) (Set.Icc 0 T)
  · refine (cellDefect_le_of_held (W := uFib ν U) (A := fun i ω => (θ i ω).2.2.2) hT hN
      (stronglyMeasurable_uFib_of_tuple ht) (uFib_energy_lt_top ht)
      (fun i hi => (h.node_meas i hi).snd.snd.snd) (fun i hi => (h.node_memLp i hi).snd.snd.snd)
      fun i hi s hs ω => h.uLift_eq hi hs ω).trans ?_
    have hdm : ∀ c, Measurable fun p : Ω × ℝ × E =>
        ‖U' c p.2.1 p.1 p.2.2 - U c p.2.1 p.1 p.2.2‖ₑ ^ 2 :=
      fun c => ((hUm c).sub (hUm' c)).enorm.pow_const 2
    have hin : ∀ c, Measurable fun p : Ω × ℝ => ∫⁻ x, ‖U' c p.2 p.1 x - U c p.2 p.1 x‖ₑ ^ 2 ∂ν :=
      fun c => ((hdm c).comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
    calc _ ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ∑ c,
            ∫⁻ x, ‖U' c s ω x - U c s ω x‖ₑ ^ 2 ∂ν ∂volume ∂P := by
          refine lintegral_mono fun ω => ?_
          have hae : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
              s ∈ Set.Icc (0 : ℝ) T ∧ s ≠ 0 :=
            (ae_restrict_mem measurableSet_Icc).and
              (ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ)))
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with s hs
          obtain ⟨i, hi, hsi⟩ := exists_mem_Ioc_gridPt hN (lt_of_le_of_ne hs.1.1 hs.2.symm) hs.1.2
          have hU2 : MemLp (fun x => (toLp 2 fun c => U c s ω x : EuclideanSpace ℝ (Fin m))) 2 ν :=
            (memLp_congr_ae (h.U_eq i hi s hsi ω)).mpr (Lp.memLp _)
          have hi : Measurable fun x : E => (ω, s, x) :=
            measurable_const.prodMk (measurable_const.prodMk measurable_id)
          exact enorm_uLift_sub_sq_le (fun c => (hUm c).comp hi) (fun c => (hUm' c).comp hi) hU2
      _ = _ := by
          have h1 : ∀ ω, ∫⁻ s in Set.Icc 0 T, ∑ c, ∫⁻ x, ‖U' c s ω x - U c s ω x‖ₑ ^ 2 ∂ν
              = ∑ c, ∫⁻ s in Set.Icc 0 T, ∫⁻ x, ‖U' c s ω x - U c s ω x‖ₑ ^ 2 ∂ν := fun ω =>
            lintegral_finsetSum' _ fun c _ =>
              ((hin c).comp measurable_prodMk_left).aemeasurable
          simp_rw [h1]
          exact lintegral_finsetSum' _ fun c _ => (hin c).lintegral_prod_right'.aemeasurable

end Integrand

variable {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T L α β₁ β₂ : ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
  {C : Coeffs ν n m d} {ξ₀ : Fin n → Ω → ℝ} {X : Fin n → ℝ → Ω → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
  {Z : Fin m → ℝ → Ω → Fin d → ℝ} {U : Fin m → ℝ → Ω → E → ℝ} {γ : Fin n → ℝ → Ω → E → ℝ}

/-- **The integrand part of the path-regularity modulus by the orthogonal martingale of the
scheme**: under Assumptions 2.2–2.5 and 5.4 there is `K < ∞` such that, on every uniform grid and
for every exact solution `Θπ` of the scheme following `C` with the initial value of the solution,
the integrand part is at most `K (τ + ω(τ)² + 𝔼|Mπ_N|²)`. -/
theorem SolutionSEnl.exists_regIntegrand_le_martingale
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hT : 0 < T) (hJ : JointBorel T C)
    (horig : OriginValues T C) (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (hG : G.rank = min m n) (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (hreg : CoeffTimeRegular T C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (N : ℕ) (hτ : 0 < T / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m), Θπ.IsScheme →
      Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
      regIntegrand (enlJoint 𝒢₀ D h𝒢₀) P ν T N Z U
        ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
          + ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P) := by
  have ht := h.toPaperWeakTuple
  have hLH := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  have hLT := lipTerminal_iff_terminalLipschitz.mp h23.terminal
  obtain ⟨X₁, Y₁, -, -, h₁⟩ := h.toPaperWeakSolution.exists_solves hT
  obtain ⟨K, hK, τ₀, hτ₀, hle⟩ := exists_supSize_sub_held_le h₁ (crossWitnessEnl D h𝒢₀ hind₀)
    (hF0_enlJoint D h𝒢₀) (fun _ hs h0 => measurableSet_enlJoint_of_null D h𝒢₀ hs h0) hT
    (jointBorel_iff.mp hJ).1.toCoeffBorel hJ.measurable_g_section
    (originValues_iff_coeffOrigin.mp horig) hLH
    (fun N => (nodeHyps_of_coeffTimeRegular hT (jointBorel_iff.mp hJ).1 hreg hLH hLT
      h25.diagonalMonotone h25.terminalMonotone N).lipschitz) hreg hLT
    (inv_nonneg.mpr (sq_nonneg (sMin G))) (gCoerciveForward_of_rank hG)
    (gCoerciveBackward_of_rank hG) h25.constants h25.diagonalMonotone h25.terminalMonotone
  set Q := ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖zMat Z ω s‖ₑ ^ 2 ∂volume ∂P
    + ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖uFib ν U ω s‖ₑ ^ 2 ∂volume ∂P with hQ
  have hQt : Q ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(zMat_energy_lt_top ht).ne, (uFib_energy_lt_top ht).ne⟩
  have hτ₀' : ENNReal.ofReal τ₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hτ₀).ne'
  refine ⟨K + Q / ENNReal.ofReal τ₀, ENNReal.add_ne_top.mpr ⟨hK, ENNReal.div_ne_top hQt hτ₀'⟩, ?_⟩
  intro N hτ Θπ hs hf hξ
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hτ
  rcases lt_or_ge (T / N) τ₀ with hNτ | hNτ
  · obtain ⟨θ, b, X₂, σ, η, φ, Y₂, Z₂, U₂, -, hI⟩ := HVecTuple.exists_isHeldInterp hT hN hs hf
    have h0 : ∫⁻ ω, esq (fun a => ξ₀ a ω - (Θπ.fwd a).X 0 ω) ∂P
        ≤ ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P := by
      refine le_trans (le_of_eq ?_) zero_le
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_all_iff.mpr hξ] with ω hω
      simp [esq, hω]
    refine (regIntegrand_le_sum_energy hI hT hN ht).trans (le_trans ?_
      ((hle N hN hNτ _ _ _ _ _ _ _ _ _ _ _ _ hI h0).trans (mul_le_mul_left le_self_add _)))
    unfold supSize
    rw [add_assoc (_ + _) (∑ _, ∑ _, _)]
    exact le_add_self
  · calc _ ≤ Q := by
          rw [regIntegrand_eq ht, hQ]
          exact add_le_add
            (cellDefect_le hT.le (stronglyMeasurable_zMat_of_tuple ht) (zMat_energy_lt_top ht))
            (cellDefect_le hT.le (stronglyMeasurable_uFib_of_tuple ht) (uFib_energy_lt_top ht))
      _ = Q / ENNReal.ofReal τ₀ * ENNReal.ofReal τ₀ :=
          (ENNReal.div_mul_cancel hτ₀' ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by
          refine mul_le_mul' le_add_self ((ENNReal.ofReal_le_ofReal hNτ).trans ?_)
          rw [add_assoc]
          exact le_self_add

/-- **The path-regularity modulus by the orthogonal martingale of the scheme**: under Assumptions
2.2–2.5 and 5.4 there is `K < ∞` such that, on every uniform grid and for every exact solution `Θπ`
of the scheme following `C` with the initial value of the solution,
`Reg(τ) ≤ K (τ + ω(τ)² + 𝔼|Mπ_N|²)`. -/
theorem SolutionSEnl.exists_reg_le_martingale
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (N : ℕ) (hτ : 0 < T / N)
      (Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m), Θπ.IsScheme →
      Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
      reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
        ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
          + ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P) := by
  obtain ⟨K₁, hK₁, h₁⟩ := h.exists_regState_le hn hm hd hT hJ horig h23 hG h25 hreg
  obtain ⟨K₂, hK₂, h₂⟩ := h.exists_regIntegrand_le_martingale hT hJ horig h23 hG h25 hreg
  refine ⟨K₁ + K₂, ENNReal.add_ne_top.mpr ⟨hK₁, hK₂⟩, fun N hτ Θπ hs hf hξ => ?_⟩
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hτ
  rw [reg, add_mul]
  refine add_le_add ((h₁ N hN).trans (mul_le_mul_right ?_ _)) (h₂ N hτ Θπ hs hf hξ)
  rw [add_assoc]
  exact le_self_add

/-- **The orthogonal martingale of the scheme by the path-regularity modulus**: under Assumptions
2.2–2.5 and 5.4 there is `K < ∞` such that, on every uniform grid with step at most the stability
threshold and for every exact solution `Θπ` of the scheme following `C` with the initial value of
the solution, `𝔼|Mπ_N|² ≤ K (ω(τ)² + Reg(τ))`. -/
theorem SolutionSEnl.exists_martingale_le_reg
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m)
    (hT : 0 < T) (hJ : JointBorel T C) (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C)
    (hG : G.rank = min m n) (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C)
    (hreg : CoeffTimeRegular T C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (N : ℕ) (hτ : 0 < T / N),
      T / N ≤ meshOfRank G (10 * L ^ 2) T α β₁ β₂ →
      ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
      Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
      ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P
        ≤ K * (timeModulus T C (T / N) ^ 2 + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) := by
  have hLH := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  refine ⟨prop66Const G L T α β₁ β₂ (freezeMoment P ν T X Y Z U),
    (prop66Const_lt_top G L T α β₁ β₂ (freezeMoment_lt_top h)).ne,
    fun N hτ hτs Θπ hs hf hξ => ?_⟩
  have hN : N ≠ 0 := fun h0 => by simp [h0] at hτ
  haveI : NeZero N := ⟨hN⟩
  refine le_trans ?_ (discErr_le h hτ hG hm.ne' hn.ne' h25.constants
    (nodeHyps_of_coeffTimeRegular hT (jointBorel_iff.mp hJ).1 hreg hLH
      (lipTerminal_iff_terminalLipschitz.mp h23.terminal) h25.diagonalMonotone
      h25.terminalMonotone N) hJ hLH hτs hs hf hξ)
  have hM : ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (∑ c, ∫ ω, (Θπ.bwd c).M (Fin.last N) ω ^ 2 ∂P) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((Θπ.bwd c).memLp_M _).integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [hM]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold discErr
  refine le_add_of_nonneg_left (add_nonneg ?_ ?_)
  · exact le_trans (add_nonneg (Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _)
      (Finset.sum_nonneg fun c _ => integral_nonneg fun ω => sq_nonneg _))
      (Finset.le_sup' (fun k : Fin (N + 1) =>
        ∑ a, ∫ ω, (X a (gridPt T N k) ω - (Θπ.fwd a).X k ω) ^ 2 ∂P
          + ∑ c, ∫ ω, (Y c (gridPt T N k) ω - (Θπ.bwd c).Y k ω) ^ 2 ∂P) (Finset.mem_univ 0))
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (HGridDrivers.τ_nonneg _)
      (add_nonneg (integral_nonneg fun ω => sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))

/-- **The path-regularity modulus is equivalent to the energy of the orthogonal martingale**, up to
the step and the time modulus: under Assumptions 2.2–2.5 and 5.4 there are `K < ∞` and `τ₀ > 0` such
that on every uniform grid with step `τ ≤ τ₀` the scheme has an exact solution `Θπ` following `C`
with the initial value of the solution, and every such solution satisfies
`Reg(τ) ≤ K (τ + ω(τ)² + 𝔼|Mπ_N|²)` and `𝔼|Mπ_N|² ≤ K (ω(τ)² + Reg(τ))`. -/
theorem SolutionSEnl.exists_scheme_reg_two_sided
    (h : SolutionSEnl D h𝒢₀ hind₀ T C ξ₀ X Y Z U γ) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hT : 0 < T) (hJ : JointBorel T C) (horig : OriginValues T C)
    (h23 : Assumption23 (enlJoint 𝒢₀ D h𝒢₀) P T L C) (hG : G.rank = min m n)
    (h25 : Assumption25 (enlJoint 𝒢₀ D h𝒢₀) P T G α β₁ β₂ C) (hreg : CoeffTimeRegular T C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (N : ℕ) (hτ : 0 < T / N), T / N ≤ τ₀ →
      (∃ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
        Θπ.IsScheme ∧ Θπ.Follows C T ∧ ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a)
      ∧ ∀ Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m, Θπ.IsScheme →
        Θπ.Follows C T → (∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) →
        reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U
            ≤ K * (ENNReal.ofReal (T / N) + timeModulus T C (T / N) ^ 2
              + ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P)
          ∧ ∑ c, ∫⁻ ω, ‖(Θπ.bwd c).M (Fin.last N) ω‖ₑ ^ 2 ∂P
            ≤ K * (timeModulus T C (T / N) ^ 2
              + reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U) := by
  obtain ⟨K₁, hK₁, h₁⟩ := h.exists_reg_le_martingale hn hm hd hT hJ horig h23 hG h25 hreg
  obtain ⟨K₂, hK₂, h₂⟩ := h.exists_martingale_le_reg hn hm hT hJ h23 hG h25 hreg
  have hLH := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  obtain ⟨X₁, Y₁, -, -, hs₁⟩ := h.toPaperWeakSolution.exists_solves hT
  have hX₁ : ∀ a, X₁ a 0 =ᵐ[P] ξ₀ a := fun a => (hs₁.linearFSDEJ a).initial_ae_eq hT.le
  refine ⟨K₁ + K₂, ENNReal.add_ne_top.mpr ⟨hK₁, hK₂⟩,
    min (meshOfRank G (10 * L ^ 2) T α β₁ β₂) (wpMesh G L T α β₁ β₂),
    lt_min (meshOfRank_pos hG hm.ne' hn.ne' (by positivity) hT.le h25.constants.α_nonneg
      h25.constants.β₂_nonneg) (wpMesh_pos hG hm.ne' hn.ne' hT.le h25.constants),
    fun N hτ hτ₀ => ⟨?_, fun Θπ hs hf hξ => ⟨?_, ?_⟩⟩⟩
  · have : NeZero N := ⟨fun h0 => by simp [h0] at hτ⟩
    obtain ⟨Θπ, hs, hf, h0⟩ := HVecTuple.exists_isScheme_follows_levyL2GridDriversEnl 𝒢₀ D h𝒢₀
      hind₀ hτ hG hm.ne' hn.ne' h25.constants
      (nodeHyps_of_coeffTimeRegular hT (jointBorel_iff.mp hJ).1 hreg hLH
        (lipTerminal_iff_terminalLipschitz.mp h23.terminal) h25.diagonalMonotone
        h25.terminalMonotone N) hJ (hτ₀.trans (min_le_right _ _))
      (fun a => (hs₁.linearFSDEJ a).memLp ⟨le_rfl, hT.le⟩)
      (fun a => ((hs₁.linearFSDEJ a).X_adapted 0).stronglyMeasurable)
    exact ⟨Θπ, hs, hf, fun a => (h0 a).eventuallyEq.trans (hX₁ a)⟩
  · exact (h₁ N hτ Θπ hs hf hξ).trans (mul_le_mul_left le_self_add _)
  · exact (h₂ N hτ (hτ₀.trans (min_le_left _ _)) Θπ hs hf hξ).trans (mul_le_mul_left le_add_self _)

end APosteriori
