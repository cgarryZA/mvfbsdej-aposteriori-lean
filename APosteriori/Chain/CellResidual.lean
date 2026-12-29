/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.CellIncrement
import APosteriori.OneStep.LevyIncrement
import LevyStochCalc.BSDEJ.CellOrthogonalMartingale
import MVFBSDEJ.WellPosedness.Enlarged.CrossWitness
import MVFBSDEJ.WellPosedness.Enlarged.Representation

/-!
# The residual of the one-step projection on a cell of a Lévy driver

Let `U = x₀ + N_X(σ, a)` be the state after one step with deterministic coefficients and `v` a
differentiable Lipschitz field. For a finite mark measure the residual of the projection of `v(U)`
on the constants and the noise of the cell satisfies

`E|ΔM|² ≤ τ ∑_j E|∇v(U) σ_j − z_j|² + τ m (2K)² ν(E) E|U − x|²`

for all vectors `z_j` and every point `x`: the projection is optimal, and the noise coefficient
`(z, e ↦ v(x + a(e)) − v(x))` attains the bound.

## Main statements

* `CellNoise.IsProj.norm_resid_le` — the projection minimises the residual.
* `norm_resid_levyCell_sq_le` — the bound above.
-/

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.OneStep
open MVFBSDEJ APosteriori

open LevyStochCalc LevyStochCalc.Driver LevyStochCalc.Poisson.Compensated
  APosteriori.CoupledFBSDEJ MVFBSDEJ.WellPosedness.Enlarged MVFBSDEJ.WellPosedness.System
  LevyStochCalc.BSDEJ.HilbertCell StepConst

/-! ### The optimality of the projection -/

section Optimality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {G : X →L[ℝ] Y} {τ : ℝ} {N : CellNoise P G A B τ}

/-- The residual of the projection is orthogonal to the noise. -/
theorem CellNoise.IsProj.inner_NY_resid {V : Lp Y 2 P} {y : Y} {k : B} (h : N.IsProj V y k)
    (κ : B) : inner ℝ (N.NY κ) (N.resid V y k) = 0 := by
  rw [CellNoise.resid, inner_sub_right, inner_sub_right, h.noise, N.inner_NY,
    real_inner_comm (Lp.const 2 P y), N.inner_const_NY]
  ring

/-- The projection minimises the residual over the noise coefficients. -/
theorem CellNoise.IsProj.norm_resid_le {V : Lp Y 2 P} {y : Y} {k : B} (h : N.IsProj V y k)
    (κ : B) : ‖N.resid V y k‖ ^ 2 ≤ ‖N.resid V y κ‖ ^ 2 := by
  have e : N.resid V y κ = N.resid V y k + N.NY (k - κ) := by
    simp only [CellNoise.resid, map_sub]; abel
  rw [e, norm_add_sq_real, real_inner_comm, h.inner_NY_resid]
  nlinarith [sq_nonneg ‖N.NY (k - κ)‖]

omit [IsProbabilityMeasure P] in
/-- `‖f‖² = ∑_c ∫ f_c²` in `L²(P; ℝ^ι)`. -/
theorem norm_sq_eq_sum_integral {ι : Type*} [Fintype ι] (f : Lp (EuclideanSpace ℝ ι) 2 P) :
    ‖f‖ ^ 2 = ∑ c, ∫ ω, f ω c ^ 2 ∂P := by
  have hc : ∀ c, Integrable (fun ω => f ω c ^ 2) P := fun c =>
    ((EuclideanSpace.proj c : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' (Lp.memLp f)).integrable_sq
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_finsetSum _ fun c _ => hc c]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]

end Optimality

/-! ### The residual on a cell -/

section Levy

variable {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E] {d : ℕ}
  (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (i : Fin N) {n m : ℕ}

/-- The bound for one coordinate `F` of the field, with the noise coefficient `(z, F(x + a) − F(x))`
and the mean `∫ F(U)`. -/
theorem integral_coord_resid_sq_le (hd : 0 < d) {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hFd : Differentiable ℝ F) (x₀ x : EuclideanSpace ℝ (Fin n))
    (s : WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    {U : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : ∀ᵐ ω ∂P, ∀ a, U ω a = x₀ a
      + ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr
        (integrandCoordEquiv ν (Fin n) (Fin d) s a) ω)
    (κ : LevyL2Integrand d ν) (hκ : ⇑κ.snd =ᵐ[ν] fun e => F (x + s.snd e) - F x) :
    ∫ ω, (F (U ω) - ∫ ω', F (U ω') ∂P
        - ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i).constIncr κ ω) ^ 2 ∂P
      ≤ τ * ∑ j, ∫ ω, (fderiv ℝ F (U ω) (sigmaCol s j) - κ.fst j) ^ 2 ∂P
        + τ * ((2 * K) ^ 2 * ν.real Set.univ * ∫ ω, ‖U ω - x‖ ^ 2 ∂P) := by
  set S := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i
  set p := gridNode τ i
  set q := gridNode τ (i + 1)
  have hp : 0 ≤ p := gridNode_nonneg hτ.le i
  have hpq : p < q := gridNode_lt_succ hτ i
  have hq : 0 < q := hp.trans_lt hpq
  have hδ : q - p = τ := gridNode_succ_sub τ i
  set 𝔽 := enlJoint 𝒢₀ D h𝒢₀
  have hW := isBrownianFiltration_enlJoint D h𝒢₀ hind₀
  have hN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀
  have ham : Measurable (s.snd : E → EuclideanSpace ℝ (Fin n)) :=
    (Lp.stronglyMeasurable s.snd).measurable
  have ha := Lp.memLp s.snd
  obtain ⟨J, hJ⟩ := exists_windowKernel (T := q) P 𝔽 hp le_rfl ham ha
  have hum : Measurable fun e => F (x + s.snd e) - F x :=
    (hF.continuous.measurable.comp (measurable_const.add ham)).sub_const _
  have hu : MemLp (fun e => F (x + s.snd e) - F x) 2 ν :=
    (memLp_congr_ae hκ).1 (Lp.memLp κ.snd)
  obtain ⟨H, hH⟩ := exists_windowKernel_real (T := q) P 𝔽 hp le_rfl hum hu
  have hUL : ∀ a, (fun ω => U ω a) =ᵐ[P] fun ω => (x₀ + ∑ j, ((D.W.W j).W q ω - (D.W.W j).W p ω)
      • sigmaCol s j) a + (J a).integral D.N hN ω := fun a => by
    have h1 : ⇑(integrandCoordEquiv ν (Fin n) (Fin d) s a).snd =ᵐ[ν] fun e => s.snd e a :=
      coeFn_lpCoord a s.snd
    filter_upwards [hU, coeFn_constIncr_eq_integral 𝒢₀ D h𝒢₀ hind₀ hτ (N := N) i
      (integrandCoordEquiv ν (Fin n) (Fin d) s a)
      ((PiLp.continuous_apply 2 _ a).measurable.comp ham)
      h1 (J a) (hJ a)] with ω h2 h3
    rw [h2 a, h3, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, ← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hUm : AEStronglyMeasurable[𝔽 q] U P :=
    aestronglyMeasurable_frozen hW hN hp hpq le_rfl hJ
      (aestronglyMeasurable_const (b := x₀)) hUL
  have hU2 : MemLp U 2 P := memLp_piLp_iff.2 fun a => by
    refine ((memLp_const (x₀ a)).add (Lp.memLp (S.constIncr
      (integrandCoordEquiv ν (Fin n) (Fin d) s a)))).ae_eq ?_
    filter_upwards [hU] with ω h
    rw [h a]; rfl
  have hFUm : AEStronglyMeasurable[𝔽 q] (fun ω => F (U ω)) P :=
    hF.continuous.comp_aestronglyMeasurable hUm
  have hFU : MemLp (fun ω => F (U ω)) 2 P := by
    have h := memLp_comp_of_lipschitz hF (hU2.toLp U)
    refine h.ae_eq ?_
    filter_upwards [hU2.coeFn_toLp] with ω h1
    rw [h1]
  obtain ⟨Z, R, hrep⟩ := exists_jointIntegral_enlJoint D h𝒢₀ hind₀ hd hq hFU hFUm
  have hcond : P[fun ω => F (U ω) | 𝔽 p] =ᵐ[P] fun _ => ∫ ω, F (U ω) ∂P := by
    set ψ : (Fin n → ℝ) → ℝ := fun g => F (x₀ + toLp 2 g)
    have hψ : Measurable ψ := (hF.continuous.comp
      (continuous_const.add (PiLp.continuous_toLp 2 _))).measurable
    have he : (fun ω => F (U ω)) =ᵐ[P] fun ω => ψ fun a => S.constIncr
        (integrandCoordEquiv ν (Fin n) (Fin d) s a) ω := by
      filter_upwards [hU] with ω h
      simp only [ψ]
      congr 1
      ext a
      rw [h a, PiLp.add_apply]
    have h1 := condExp_comp_constIncr 𝒢₀ D h𝒢₀ hind₀ hτ i
      (fun a => integrandCoordEquiv ν (Fin n) (Fin d) s a) hψ
      ((hFU.integrable one_le_two).congr he)
    rw [integral_congr_ae he]
    exact (condExp_congr_ae he).trans h1
  have key := integral_cell_orthogonal_sq_le hW hN (crossWitnessEnl D h𝒢₀ hind₀) hp hpq le_rfl ham
    ha hJ (aestronglyMeasurable_const (b := x₀)) (memLp_const x₀) hUL hF
    (ae_of_all _ fun ω => hFd _)
    ((stronglyMeasurable_condExp.mono (𝔽.mono hp)).aestronglyMeasurable)
    (hFU.condExp one_le_two) hrep (fun j => κ.fst j) x hH
  rw [hδ] at key
  refine le_of_eq_of_le (integral_congr_ae ?_) key
  filter_upwards [hcond, coeFn_constIncr_eq_integral 𝒢₀ D h𝒢₀ hind₀ hτ (N := N) i κ hum hκ H hH]
    with ω h1 h2
  rw [h1, h2]
  ring

/-- **The residual of the one-step projection on a cell**, for a finite mark measure and a
differentiable Lipschitz field. -/
theorem norm_resid_levyCell_sq_le (hd : 0 < d) (G : Matrix (Fin m) (Fin n) ℝ)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvd : Differentiable ℝ v) (x₀ x : EuclideanSpace ℝ (Fin n))
    (s : WithLp 2 (EuclideanSpace ℝ (Fin n × Fin d) × Lp (EuclideanSpace ℝ (Fin n)) 2 ν))
    {U : Lp (EuclideanSpace ℝ (Fin n)) 2 P}
    (hU : U = Lp.const 2 P x₀ + (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).NX s)
    {y : EuclideanSpace ℝ (Fin m)}
    {k : WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν)}
    (h : (levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).IsProj (fieldLp hv U) y k)
    (z : Fin d → EuclideanSpace ℝ (Fin m)) :
    ‖(levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i).resid (fieldLp hv U) y k‖ ^ 2
      ≤ τ * ∑ j, ∫ ω, ‖fderiv ℝ v (U ω) (sigmaCol s j) - z j‖ ^ 2 ∂P
        + τ * (m * ((2 * K) ^ 2 * ν.real Set.univ * ∫ ω, ‖U ω - x‖ ^ 2 ∂P)) := by
  set S := (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step i
  set M := levyCellNoise 𝒢₀ D h𝒢₀ hind₀ hτ N G i
  have hUa : ∀ᵐ ω ∂P, ∀ a, U ω a = x₀ a
      + S.constIncr (integrandCoordEquiv ν (Fin n) (Fin d) s a) ω := by
    have e1 : M.NX s = vecIncr (Fin n) S.constIncr s := rfl
    rw [hU, e1]
    filter_upwards [Lp.coeFn_add (Lp.const 2 P x₀) (vecIncr (Fin n) S.constIncr s),
      Lp.coeFn_const (p := 2) (μ := P) x₀, coeFn_vecIncr S.constIncr s] with ω h1 h2 h3 a
    rw [h1, Pi.add_apply, PiLp.add_apply, h2, h3]; rfl
  have hw : MemLp (fun e => v (x + s.snd e) - v x) 2 ν := by
    refine (Lp.memLp s.snd).of_le_mul (c := K) ((hv.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable s.snd))).sub
      aestronglyMeasurable_const) (ae_of_all _ fun e => ?_)
    simpa using hv.norm_sub_le (x + s.snd e) x
  set κ : WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) × Lp (EuclideanSpace ℝ (Fin m)) 2 ν) :=
    toLp 2 (toLp 2 fun cj => z cj.2 cj.1, hw.toLp _) with hκ
  refine (h.norm_resid_le κ).trans ?_
  have hFc : ∀ c, LipschitzWith K fun x => v x c := fun c => by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    refine le_trans ?_ (hv.dist_le_mul a b)
    rw [dist_eq_norm, dist_eq_norm, ← PiLp.sub_apply]
    exact PiLp.norm_apply_le _ c
  have hdc : ∀ c a w, fderiv ℝ (fun x => v x c) a w = fderiv ℝ v a w c := fun c a w => by
    have := ((EuclideanSpace.proj c : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp a
      (hvd a).hasFDerivAt).fderiv
    change fderiv ℝ (fun x => v x c) a = _ at this
    rw [this]; rfl
  have hmean : ∀ c, ∫ ω, v (U ω) c ∂P = y c := fun c => by
    have h1 := h.mean
    rw [integral_congr_ae (coeFn_fieldLp hv U)] at h1
    rw [← h1]
    exact (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm
      ((memLp_comp_of_lipschitz hv U).integrable one_le_two)
  have hres : ∀ᵐ ω ∂P, ∀ c, M.resid (fieldLp hv U) y κ ω c = v (U ω) c - y c
      - S.constIncr (integrandCoordEquiv ν (Fin m) (Fin d) κ c) ω := by
    have e1 : M.resid (fieldLp hv U) y κ = fieldLp hv U - Lp.const 2 P y
        - vecIncr (Fin m) S.constIncr κ := rfl
    rw [e1]
    filter_upwards [Lp.coeFn_sub (fieldLp hv U - Lp.const 2 P y) (vecIncr (Fin m) S.constIncr κ),
      Lp.coeFn_sub (fieldLp hv U) (Lp.const 2 P y), coeFn_fieldLp hv U,
      Lp.coeFn_const (p := 2) (μ := P) y, coeFn_vecIncr S.constIncr κ] with ω h1 h2 h3 h4 h5 c
    rw [h1, Pi.sub_apply, PiLp.sub_apply, h2, Pi.sub_apply, PiLp.sub_apply, h3, h4, h5]; rfl
  have hUm : AEStronglyMeasurable (fun ω => U ω) P := Lp.aestronglyMeasurable U
  have hb : ∀ (j : Fin d) (c : Fin m),
      Integrable (fun ω => (fderiv ℝ v (U ω) (sigmaCol s j) c - z j c) ^ 2) P := fun j c => by
    have h1 : AEStronglyMeasurable (fun ω => fderiv ℝ (fun x => v x c) (U ω) (sigmaCol s j)) P :=
      ((measurable_fderiv_apply_const ℝ (fun x => v x c) (sigmaCol s j)).comp_aemeasurable
        hUm.aemeasurable).aestronglyMeasurable
    refine (MemLp.of_bound (h1.sub aestronglyMeasurable_const)
      (K * ‖sigmaCol s j‖ + ‖z j c‖) (ae_of_all _ fun ω => ?_)).integrable_sq.congr
      (ae_of_all _ fun ω => ?_) (f := fun ω =>
        (fderiv ℝ (fun x => v x c) (U ω) (sigmaCol s j) - z j c) ^ 2)
    · refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hFc c)) (norm_nonneg _))
    · simp only [hdc]
  rw [norm_sq_eq_sum_integral]
  have hc : ∀ c, ∫ ω, M.resid (fieldLp hv U) y κ ω c ^ 2 ∂P
      ≤ τ * ∑ j, ∫ ω, (fderiv ℝ v (U ω) (sigmaCol s j) c - z j c) ^ 2 ∂P
        + τ * ((2 * K) ^ 2 * ν.real Set.univ * ∫ ω, ‖U ω - x‖ ^ 2 ∂P) := fun c => by
    have h1 := integral_coord_resid_sq_le 𝒢₀ D h𝒢₀ hind₀ hτ i hd (hFc c)
      (fun a => (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).differentiableAt.comp a
        (hvd a)) x₀ x s hUa (integrandCoordEquiv ν (Fin m) (Fin d) κ c) (by
        refine (coeFn_lpCoord c κ.snd).trans ?_
        filter_upwards [hw.coeFn_toLp] with e he
        change (hw.toLp _) e c = _
        rw [he, PiLp.sub_apply])
    simp only [hmean, hdc] at h1
    refine le_of_eq_of_le (integral_congr_ae ?_) h1
    filter_upwards [hres] with ω h2
    rw [h2]
  refine (Finset.sum_le_sum fun c _ => hc c).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_comm]
  have e2 : ∀ j, ∑ c, ∫ ω, (fderiv ℝ v (U ω) (sigmaCol s j) c - z j c) ^ 2 ∂P
      = ∫ ω, ‖fderiv ℝ v (U ω) (sigmaCol s j) - z j‖ ^ 2 ∂P := fun j => by
    rw [← integral_finsetSum _ fun c _ => hb j c]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  simp only [e2]
  ring

end Levy

end APosteriori.OneStep
