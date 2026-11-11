/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecContinuation
import APosteriori.HVecDpiTuple

/-!
# The source norm of the source read from coefficients

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)` and let `C'` be
coefficients on the tuple space `H = ℝⁿ × ℝᵐ × ℝ^{m×d} × L²(ν; ℝᵐ)` with the Lipschitz constant
`L'` at the nodes and in the terminal bound of Assumption 2.3. The source read from `C'` along a
tuple (`HVecTuple.sourceOf`) has the coordinates of `b'`, `(σ', h')`, `−f'` and `g'` evaluated at
the nodes along the node states and their laws. The data `E|δζ|² + P(δs)` of the difference of the
sources along two tuples `Θ, Θ'` is the source norm

`∑ᵢ τ E[|δbᵢ|² + |δσᵢ|²_F + ‖δhᵢ‖²_{L²(ν)} + |δfᵢ|²] + E|δg|²`

of the differences of the evaluated coefficients, and it is at most
`L'² (10 max(1, T) + 4) Dπ(Θ, Θ')` on a grid of horizon `N τ ≤ T`.

## Main statements

* `norm_neg_one_smul_add_sub`, `norm_neg_one_smul_add_sub'` — the differences of `−x + y`.
* `HVecTuple.pnode_sourceOf_sub_eq`, `HVecTuple.pζ_sourceOf_sub_eq` — the node and terminal
  energies of the source difference.
* `norm_neg_smul_add_sub_sq`, `norm_neg_smul_add_sub_sq'` — the differences of `−κ x + κ y`.
* `HVecTuple.data_sourceOf_sub_le_Dpi` — the data of the source difference through `Dπ`.
* `HVecTuple.Dpi_cand_stateTuple_le` — `Dπ` of the tuples of two states through their distance.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-- The difference of `−x + y` at two points is the difference of `y − x`. -/
theorem norm_neg_one_smul_add_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y x' y' : V) :
    ‖((-1 : ℝ) • x + (1 : ℝ) • y) - ((-1 : ℝ) • x' + (1 : ℝ) • y')‖ = ‖(y - x) - (y' - x')‖ := by
  congr 1
  module

/-- The difference of `−x + y` at two points has the norm of the difference of `x − y`. -/
theorem norm_neg_one_smul_add_sub' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y x' y' : V) :
    ‖((-1 : ℝ) • x + (1 : ℝ) • y) - ((-1 : ℝ) • x' + (1 : ℝ) • y')‖ = ‖(x - y) - (x' - y')‖ := by
  rw [← norm_neg]
  congr 1
  module

/-- The difference of `−κ x + κ y` at two points has `κ²` times the squared norm of the
difference of `y − x`. -/
theorem norm_neg_smul_add_sub_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (κ : ℝ)
    (x y x' y' : V) :
    ‖((-κ) • x + κ • y) - ((-κ) • x' + κ • y')‖ ^ 2 = κ ^ 2 * ‖(y - x) - (y' - x')‖ ^ 2 := by
  have h : ((-κ) • x + κ • y) - ((-κ) • x' + κ • y') = κ • ((y - x) - (y' - x')) := by module
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The difference of `−κ x + κ y` at two points has `κ²` times the squared norm of the
difference of `x − y`. -/
theorem norm_neg_smul_add_sub_sq' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (κ : ℝ)
    (x y x' y' : V) :
    ‖((-κ) • x + κ • y) - ((-κ) • x' + κ • y')‖ ^ 2 = κ ^ 2 * ‖(x - y) - (x' - y')‖ ^ 2 := by
  have h : ((-κ) • x + κ • y) - ((-κ) • x' + κ • y') = (-κ) • ((x - y) - (x' - y')) := by module
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))} {T L : ℝ}
  {ℱ : Filtration ℝ mΩ} (hT : 0 ≤ T) (hD : D.LeFiltration ℱ T) {C' : Coeffs ν n m d}
  (hC' : NodeLipschitz ℱ μ T N L C') (Θ Θ' : HVecTuple D n m)

/-- **The node energy of the source difference**: at the node `i`,
`E|δχᵢ|² + ∑ₐ E‖δγ_{a,i}‖² + E|δφᵢ|² = E[|δb|² + |δσ|²_F + ‖δh‖²_{L²(ν)} + |δf|²]`, the
differences of `C'` evaluated at `tᵢ` along the node states of `Θ, Θ'` and their laws. -/
theorem pnode_sourceOf_sub_eq (i : Fin N) :
    (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pnode i
      = ∫ ω, (‖C'.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
            - C'.b (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖ ^ 2
          + ‖C'.σ (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
            - C'.σ (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖ ^ 2
          + ‖C'.h (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
            - C'.h (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖ ^ 2
          + ‖C'.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i))
            - C'.f (gridPt T N i) (Θ'.nodeState i ω) (lawP2 μ (Θ'.nodeState i))‖ ^ 2) ∂μ := by
  have hJ := hC'.jointBorel
  have hL := hC'.lipschitz
  have ib : ∀ a, Integrable (fun ω => (Θ.evalB C' T i a ω - Θ'.evalB C' T i a ω) ^ 2) μ :=
    fun a => ((memLp_evalB hT hJ hD hL i a).sub (memLp_evalB hT hJ hD hL i a)).integrable_sq
  have is : ∀ a, Integrable (fun ω => ‖Θ.evalS C' T i a ω - Θ'.evalS C' T i a ω‖ ^ 2) μ :=
    fun a => integrable_norm_sq_of_memLp
      ((memLp_evalS hT hJ hD hL i a).sub (memLp_evalS hT hJ hD hL i a))
  have iff : ∀ c, Integrable (fun ω => (Θ.evalF C' T i c ω - Θ'.evalF C' T i c ω) ^ 2) μ :=
    fun c => ((memLp_evalF hT hJ hD hL i c).sub (memLp_evalF hT hJ hD hL i c)).integrable_sq
  have hχ : (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pχ i
      = ∫ ω, ∑ a, (Θ.evalB C' T i a ω - Θ'.evalB C' T i a ω) ^ 2 ∂μ := by
    unfold HVecPert.pχ
    rw [integral_finsetSum _ fun a _ => ib a]
    exact Finset.sum_congr rfl fun a _ => norm_toLp_sq _
  have hγ : (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pγ i
      = ∫ ω, ∑ a, ‖Θ.evalS C' T i a ω - Θ'.evalS C' T i a ω‖ ^ 2 ∂μ := by
    unfold HVecPert.pγ
    rw [integral_finsetSum _ fun a _ => is a]
    rfl
  have hφ : (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pφ i
      = ∫ ω, ∑ c, (Θ.evalF C' T i c ω - Θ'.evalF C' T i c ω) ^ 2 ∂μ := by
    unfold HVecPert.pφ
    rw [integral_finsetSum _ fun c _ => iff c]
    refine Finset.sum_congr rfl fun c _ => (norm_toLp_sq _).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change (-Θ.evalF C' T i c ω - -Θ'.evalF C' T i c ω) ^ 2 = _
    ring
  have hB := integrable_finsetSum Finset.univ fun a _ => ib a
  have hS := integrable_finsetSum Finset.univ fun a _ => is a
  have hF := integrable_finsetSum Finset.univ fun c _ => iff c
  have hBS : Integrable (fun ω => ∑ a, (Θ.evalB C' T i a ω - Θ'.evalB C' T i a ω) ^ 2
      + ∑ a, ‖Θ.evalS C' T i a ω - Θ'.evalS C' T i a ω‖ ^ 2) μ := hB.add hS
  unfold HVecPert.pnode
  rw [hχ, hγ, hφ, ← integral_add hB hS, ← integral_add hBS hF]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [Θ.sum_sq_evalB_sub Θ', Θ.sum_norm_sq_evalS_sub Θ', Θ.sum_sq_evalF_sub Θ']
  ring

/-- **The terminal energy of the source difference**:
`E|δζ|² = E|g'(X_N, Law X_N) − g'(X'_N, Law X'_N)|²`. -/
theorem pζ_sourceOf_sub_eq :
    (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pζ
      = ∫ ω, ‖C'.g (Θ.xAt (Fin.last N) ω) (lawP2 μ (Θ.xAt (Fin.last N)))
          - C'.g (Θ'.xAt (Fin.last N) ω) (lawP2 μ (Θ'.xAt (Fin.last N)))‖ ^ 2 ∂μ := by
  have ig : ∀ c, Integrable (fun ω => (Θ.evalG C' c ω - Θ'.evalG C' c ω) ^ 2) μ :=
    fun c => ((memLp_evalG hT hC'.jointBorel hD hC'.terminalLipschitz c).sub
      (memLp_evalG hT hC'.jointBorel hD hC'.terminalLipschitz c)).integrable_sq
  have hζ : ∀ c, ‖((sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').bwdPert c).ζv‖ ^ 2
      = ∫ ω, (Θ.evalG C' c ω - Θ'.evalG C' c ω) ^ 2 ∂μ := fun c => norm_toLp_sq _
  unfold HVecPert.pζ
  rw [Finset.sum_congr rfl fun c _ => hζ c, ← integral_finsetSum _ fun c _ => ig c]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [← Θ.sum_sq_evalG_sub Θ']

/-- **The data of the source difference through `Dπ`**: on a grid of horizon `N τ ≤ T`,
`E|δζ|² + P(δs) ≤ L'² (10 max(1, T) + 4) Dπ(Θ, Θ')` for the sources read from `C'` along two
tuples. -/
theorem data_sourceOf_sub_le_Dpi (hNT : (N : ℝ) * D.τ ≤ T) :
    (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').pζ
        + (sourceOf hT hD hC' Θ - sourceOf hT hD hC' Θ').normSq
      ≤ L ^ 2 * (10 * max 1 T + 4) * Θ.cand.Dpi Θ'.cand := by
  have hS : ∑ i, D.τ * Θ.errNode Θ' i ≤ T * (Θ.Xmax Θ' + Θ.Ymax Θ') + Θ.SZU Θ' := by
    have h := Θ.errSum_eq Θ'
    unfold errSum at h
    rw [h]
    have hX := Θ.SX_le Θ'
    have hY := Θ.SY_le Θ'
    have hX0 := Θ.Xmax_nonneg Θ'
    have hY0 := Θ.Ymax_nonneg Θ'
    nlinarith [mul_le_mul_of_nonneg_right hNT hX0, mul_le_mul_of_nonneg_right hNT hY0]
  have h := le_homLip_mul_of_le (data_sourceOf_sub_le hT hD hC' Θ Θ') (Θ.le_Xmax Θ' (Fin.last N))
    hS (Θ.Xmax_nonneg Θ') (Θ.Ymax_nonneg Θ') (Θ.SZU_nonneg Θ')
  have hc : 0 ≤ L ^ 2 * (10 * max 1 T + 4) := by
    have := le_max_left 1 T
    positivity
  rw [cand_Dpi_cand_eq]
  nlinarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Θ.eMN_nonneg Θ')
    : Θ.Xmax Θ' + Θ.Ymax Θ' + Θ.SZU Θ' ≤ _) hc]

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- **`Dπ` of the tuples read from two states is at most their squared distance.** -/
theorem Dpi_cand_stateTuple_le (σ σ' : HVecStateSpace D n m) :
    (stateTuple D σ).cand.Dpi (stateTuple D σ').cand ≤ dist σ σ' ^ 2 := by
  have hM : (stateTuple D σ).eMN (stateTuple D σ') = 0 :=
    Finset.sum_eq_zero fun c _ => by
      rw [show ((stateTuple D σ).bwdTuple c).dM ((stateTuple D σ').bwdTuple c) (Fin.last N) = 0
        from sub_self _]
      simp
  have hX : (stateTuple D σ).Xmax (stateTuple D σ') ≤ ‖(σ - σ').fst‖ ^ 2 :=
    Finset.sup'_le _ _ fun k _ => eX_stateTuple_le σ σ' k
  have hY : (stateTuple D σ).Ymax (stateTuple D σ') ≤ ‖(σ - σ').snd.fst‖ ^ 2 :=
    Finset.sup'_le _ _ fun k _ => eY_stateTuple_le σ σ' k
  rw [cand_Dpi_cand_eq, dist_sq_eq, SZU_stateTuple, hM]
  linarith

end HVecTuple

end APosteriori.CoupledFBSDEJ
