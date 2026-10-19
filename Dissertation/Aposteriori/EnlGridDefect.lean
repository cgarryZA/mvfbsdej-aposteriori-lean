/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Dissertation.Aposteriori.EnlGridIdent
import Dissertation.Aposteriori.GridDefect
import Dissertation.Aposteriori.JumpCellIdentRep
import Dissertation.Aposteriori.HGridResidualPaths
import Dissertation.CoupledFBSDEJ.GridEfficiency

/-!
# The martingale defect of the grid increments over the enlarged filtration

At the grid drivers `levyL2GridDriversEnl` with step `τ`, the increment of an integrand
`v = (z, a) ∈ ℝᵈ ⊕₂ L²(ν)` measurable at the node `tⱼ = jτ` is, almost surely,

`Iⱼ v = z · (W_{tⱼ₊₁} − W_{tⱼ}) + ∫_{tⱼ}^{tⱼ₊₁} ∫_E u(e) Ñ(dr, de)`,

for any representative `u` of `a` measurable for `ℱ_{tⱼ} ⊗ 𝓔`. For integrands `H` of the
Brownian integral and `φ` of the compensated integral over the enlarged filtration, the
cumulative sum of the grid increments up to the node `k` therefore differs from the continuous
integrals up to `t_k` by the integrals of `H` and `φ` minus the grid-constant integrands, and

`𝔼|∫_0^{t_k} H · dW + ∫_0^{t_k} ∫_E φ dÑ − ∑_{j < k} Iⱼ vⱼ|²
  ≤ 2 ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} (|H_s − zⱼ|² + ‖φ_s − aⱼ‖²_{L²(ν)}) ds`.

## Main statements

* `levyL2GridDriversEnl_incr_ae_eq` — the grid increment as the frozen Brownian increment plus
  the compensated integral over the cell.
* `lintegral_sq_integrals_sub_cum_incr_le` — the cumulative martingale defect.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Dissertation.Aposteriori

open LevyStochCalc LevyStochCalc.Driver LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
  Dissertation.CoupledFBSDEJ Dissertation.OneStep Dissertation.WellPosedness.Enlarged

universe u v w

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d : ℕ} (D : LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
  (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}

/-- **The grid increment over the enlarged filtration.** For a square-integrable integrand
`v = (z, a)` measurable at `tⱼ = jτ` and a cell mark `u` for `ℱ_{tⱼ}` representing `a`, the
increment of `v` at the node `j` is `∑ₗ zₗ (Wˡ_{tⱼ₊₁} − Wˡ_{tⱼ}) + ∫_{tⱼ}^{tⱼ₊₁} ∫_E u dÑ` almost
surely. -/
theorem levyL2GridDriversEnl_incr_ae_eq (j : Fin N) {v : Ω → LevyL2Integrand d ν}
    (hv : MemLp v 2 P) (hvm : StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ j)] v)
    {u : Ω → E → ℝ} (hu : IsCellMark (enlJoint 𝒢₀ D h𝒢₀ (gridNode τ j)) P ν u)
    (hau : ∀ᵐ ω ∂P, ⇑(v ω).snd =ᵐ[ν] u ω) :
    (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j v
      =ᵐ[P] fun ω => ∑ l, (v ω).fst l * ((D.W.W l).W (gridNode τ (j + 1)) ω
          - (D.W.W l).W (gridNode τ j) ω)
        + cellComp D.N (enlJoint 𝒢₀ D h𝒢₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
          (gridNode τ j) (gridNode τ (j + 1)) u hu (gridNode τ (j + 1)) ω := by
  set 𝔽 := enlJoint 𝒢₀ D h𝒢₀ with h𝔽
  set s := gridNode τ j with hs
  set t := gridNode τ (j + 1) with ht
  have hs0 : 0 ≤ s := gridNode_nonneg hτ.le j
  have hst : s < t := gridNode_lt_succ hτ j
  have hz : MemLp (fun ω => (v ω).fst) 2 P :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).comp_memLp' hv
  have hzm : StronglyMeasurable[𝔽 s] fun ω => (v ω).fst :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).continuous.comp_stronglyMeasurable
      hvm
  have ha : MemLp (fun ω => (v ω).snd) 2 P :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).comp_memLp' hv
  have ham : StronglyMeasurable[𝔽 s] fun ω => (v ω).snd :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).continuous.comp_stronglyMeasurable
      hvm
  have hzj : ∀ l, MemLp (fun ω => (v ω).fst l) 2 P := fun l =>
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hz
  have hzja : ∀ l, StronglyMeasurable[𝔽 s] fun ω => (v ω).fst l := fun l =>
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      hzm
  have hmW : ∀ l, Measurable (Function.uncurry fun ω r =>
      frozenCellVec s t (fun ω l => (v ω).fst l) r ω l) := fun l =>
    measurable_frozenCellVec s t (fun l => (hzja l).measurable.mono (𝔽.le s) le_rfl) l
  have hpW : ∀ l, Probability.ProgressivelyMeasurable 𝔽 fun ω r =>
      frozenCellVec s t (fun ω l => (v ω).fst l) r ω l := fun l =>
    progressivelyMeasurable_frozenCellVec (fun l => (hzja l).measurable) l
  have hqW := frozenCellVec_sq_int (P := P) s t (z := fun ω l => (v ω).fst l) hzj
  have hmN := measurable_frozenMark s t (hu.measurable (𝔽.le s))
  have hpN := markedProgressivelyMeasurable_frozenMark s t hu
  have hqN := frozenMark_sq_int s t hu
  have hstep := levyL2GridDriversEnl_step_I_ae_eq_increment D h𝒢₀ hind₀ hτ (n := N) j hz hzm
    hu.1 ha ham hau hv hvm hmW hpW hqW hmN hpN hqN
  have hW := multidimStochasticIntegral_frozenCell_sub D.W 𝔽
    (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) hs0 hst hzj hzja hmW hpW hqW
  have h0 := cellComp_start D.N 𝔽 (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) (t := t) hs0 hu
  have hincr : (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j v
      = ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step j).incrFun (toLpMeas _ hv hvm) :=
    HGridDrivers.incr_eq _ j hv hvm
  rw [hincr]
  filter_upwards [((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).step j).coeFn_I_ae_eq_incrFun
      (toLpMeas _ hv hvm), hstep, hW, h0] with ω h1 h2 h3 h4
  refine (h1.symm.trans h2).trans ?_
  rw [h3]
  change _ + (cellComp D.N 𝔽 (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) s t u hu t ω
    - cellComp D.N 𝔽 (isPoissonFiltration_enlJoint D h𝒢₀ hind₀) s t u hu s ω) = _
  rw [h4, Pi.zero_apply, sub_zero]

omit [mE : MeasurableSpace E] [SigmaFinite ν] in
/-- The cumulative sums of a family indexed by the steps are the sums over `range k` of any
extension of the family to `ℕ`. -/
theorem cum_eq_sum_range {V : Type*} [AddCommGroup V] {F : Fin N → V} {G : ℕ → V}
    (hFG : ∀ j : Fin N, F j = G j) (k : Fin (N + 1)) : cum F k = ∑ i ∈ Finset.range k, G i := by
  unfold cum
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => hFG _

/-- **The cumulative martingale defect of the grid increments.** Over the enlarged filtration,
for admissible integrands `H` of the multidimensional Itô integral and `φ` of the compensated
integral, square-integrable integrands `vⱼ = (zⱼ, aⱼ)` measurable at the nodes `tⱼ = jτ` and every
node `k`,
`𝔼|∫_0^{t_k} H · dW + ∫_0^{t_k} ∫_E φ dÑ − ∑_{j < k} Iⱼ vⱼ|²
  ≤ 2 ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} |H_s − zⱼ|² ds + 2 ∑_j 𝔼 ∫_{tⱼ}^{tⱼ₊₁} ‖φ_s − aⱼ‖²_{L²(ν)} ds`. -/
theorem lintegral_sq_integrals_sub_cum_incr_le (H : ℝ → Ω → Fin d → ℝ)
    (hm : ∀ l, Measurable (Function.uncurry fun ω s => H s ω l))
    (hp : ∀ l, Probability.ProgressivelyMeasurable (enlJoint 𝒢₀ D h𝒢₀) fun ω s => H s ω l)
    (hq : ∀ l, ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H s ω l‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (φ : Ω → ℝ → E → ℝ) (hφm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hφp : Probability.MarkedProgressivelyMeasurable (enlJoint 𝒢₀ D h𝒢₀) φ)
    (hφq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (v : Fin N → Ω → LevyL2Integrand d ν) (hv : ∀ j, MemLp (v j) 2 P)
    (hvm : ∀ j : Fin N, StronglyMeasurable[enlJoint 𝒢₀ D h𝒢₀ (gridNode τ j)] (v j))
    (k : Fin (N + 1)) :
    ∫⁻ ω, ‖(Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W
          (enlJoint 𝒢₀ D h𝒢₀) (isBrownianFiltration_enlJoint D h𝒢₀ hind₀) H hm hp hq
          (gridNode τ k) ω
        + stochasticIntegral D.N (enlJoint 𝒢₀ D h𝒢₀) (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
          φ hφm hφp hφq (gridNode τ k) ω)
        - cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (v j) ω) k‖ₑ ^ 2 ∂P
      ≤ 2 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridNode τ j) (gridNode τ (j + 1)),
          ∑ l, ‖H s ω l - (v j ω).fst l‖ₑ ^ 2 ∂volume ∂P
        + 2 * ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridNode τ j) (gridNode τ (j + 1)), ∫⁻ e,
          ‖φ ω s e - (v j ω).snd e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
  classical
  set 𝔽 := enlJoint 𝒢₀ D h𝒢₀ with h𝔽
  -- the integrands extended by zero to all natural indices
  set vN : ℕ → Ω → LevyL2Integrand d ν := fun i => if h : i < N then v ⟨i, h⟩ else 0 with hvNdef
  have hvN_eq : ∀ j : Fin N, vN j = v j := fun j => by
    simp only [hvNdef, dif_pos j.isLt, Fin.eta]
  have hvN : ∀ i, MemLp (vN i) 2 P := fun i => by
    simp only [hvNdef]
    split_ifs with h
    · exact hv _
    · exact MemLp.zero
  have hvNm : ∀ i, StronglyMeasurable[𝔽 (gridNode τ i)] (vN i) := fun i => by
    simp only [hvNdef]
    split_ifs with h
    · exact hvm ⟨i, h⟩
    · exact stronglyMeasurable_const
  set z : ℕ → Ω → Fin d → ℝ := fun i ω l => (vN i ω).fst l with hzdef
  have hz : ∀ i l, MemLp (fun ω => z i ω l) 2 P := fun i l =>
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).comp_memLp' (hvN i))
  have hza : ∀ i l, StronglyMeasurable[𝔽 (gridNode τ i)] fun ω => z i ω l := fun i l =>
    (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).continuous.comp_stronglyMeasurable
        (hvNm i))
  have ha : ∀ i, MemLp (fun ω => (vN i ω).snd) 2 P := fun i =>
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).comp_memLp' (hvN i)
  have ham : ∀ i, StronglyMeasurable[𝔽 (gridNode τ i)] fun ω => (vN i ω).snd := fun i =>
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (Lp ℝ 2 ν)).continuous.comp_stronglyMeasurable
      (hvNm i)
  set u : ℕ → Ω → E → ℝ := fun i => lpRep (ham i) with hudef
  have hu : ∀ i, IsCellMark (𝔽 (gridNode τ i)) P ν (u i) := fun i => isCellMark_lpRep (ha i) (ham i)
  have hau : ∀ i ω, u i ω =ᵐ[ν] (vN i ω).snd := fun i ω => lpRep_ae_eq (ham i) ω
  -- each grid increment is a frozen Brownian increment plus a compensated cell integral
  have hstep : ∀ j : Fin N, (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (v j)
      =ᵐ[P] fun ω => ∑ l, z j ω l * ((D.W.W l).W (gridNode τ (j + 1)) ω
          - (D.W.W l).W (gridNode τ j) ω)
        + cellComp D.N 𝔽 (isPoissonFiltration_enlJoint D h𝒢₀ hind₀)
          (gridNode τ j) (gridNode τ (j + 1)) (u j) (hu j) (gridNode τ (j + 1)) ω := fun j => by
    rw [← hvN_eq j]
    exact levyL2GridDriversEnl_incr_ae_eq D h𝒢₀ hind₀ hτ j (hvN j) (hvNm j) (hu j)
      (ae_of_all _ fun ω => (hau j ω).symm)
  set hW := isBrownianFiltration_enlJoint D h𝒢₀ hind₀ with hWdef
  set hN := isPoissonFiltration_enlJoint D h𝒢₀ hind₀ with hNdef
  set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range k, ∑ l, z i ω l * ((D.W.W l).W (gridNode τ (i + 1)) ω
    - (D.W.W l).W (gridNode τ i) ω) with hSdef
  set K : Ω → ℝ := fun ω => ∑ i ∈ Finset.range k, cellComp D.N 𝔽 hN (gridNode τ i)
    (gridNode τ (i + 1)) (u i) (hu i) (gridNode τ (i + 1)) ω with hKdef
  set A : Ω → ℝ := fun ω => Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W 𝔽 hW
    H hm hp hq (gridNode τ k) ω - S ω with hAdef
  set B : Ω → ℝ := fun ω => stochasticIntegral D.N 𝔽 hN φ hφm hφp hφq (gridNode τ k) ω - K ω
    with hBdef
  have hsplit : ∀ᵐ ω ∂P, (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W 𝔽 hW
        H hm hp hq (gridNode τ k) ω + stochasticIntegral D.N 𝔽 hN φ hφm hφp hφq (gridNode τ k) ω)
        - cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (v j) ω) k
      = A ω + B ω := by
    filter_upwards [ae_all_iff.2 hstep] with ω hω
    rw [cum_eq_sum_range (G := fun i => ∑ l, z i ω l * ((D.W.W l).W (gridNode τ (i + 1)) ω
        - (D.W.W l).W (gridNode τ i) ω) + cellComp D.N 𝔽 hN (gridNode τ i) (gridNode τ (i + 1))
          (u i) (hu i) (gridNode τ (i + 1)) ω) (fun j => hω j) k, Finset.sum_add_distrib]
    simp only [hAdef, hBdef, hSdef, hKdef]
    ring
  have hzm : ∀ i l, Measurable fun ω => z i ω l := fun i l =>
    (hza i l).measurable.mono (𝔽.le _) le_rfl
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
    (hzm i l).mul (((D.W.W l).measurable_eval _).sub ((D.W.W l).measurable_eval _))
  have hAm : AEMeasurable (fun ω => ‖A ω‖ₑ ^ 2) P :=
    (((memLp_finsetSum Finset.univ fun l _ => Brownian.Ito.stochasticIntegralBrownian_memLp
      (D.W.W l) 𝔽 (hW l) (fun ω s => H s ω l) (hm l) (hp l) (hq l)
        (gridNode τ k)).aestronglyMeasurable.sub
      hSm.aestronglyMeasurable).enorm).pow_const 2
  -- the Brownian and the compensated defects
  have htt := strictMono_gridNode hτ
  have htt0 : gridNode τ 0 = 0 := by simp [gridNode]
  have hA := lintegral_sq_multidim_sub_gridCell D.W 𝔽 hW H hm hp hq htt htt0 hz hza k
  have hB := lintegral_sq_compensated_sub_gridMark D.N 𝔽 hN φ hφm hφp hφq htt htt0 hu k
  have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  have hAle : ∫⁻ ω, ‖A ω‖ₑ ^ 2 ∂P ≤ ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridNode τ j)
      (gridNode τ (j + 1)), ∑ l, ‖H s ω l - (v j ω).fst l‖ₑ ^ 2 ∂volume ∂P := by
    change ∫⁻ ω, ‖Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W 𝔽 hW
      H hm hp hq (gridNode τ k) ω - S ω‖ₑ ^ 2 ∂P ≤ _
    rw [hA]
    calc ∑ i ∈ Finset.range k, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridNode τ i) (gridNode τ (i + 1)),
          ∑ l, ‖H s ω l - z i ω l‖ₑ ^ 2 ∂volume ∂P
        ≤ ∑ i ∈ Finset.range N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridNode τ i) (gridNode τ (i + 1)),
          ∑ l, ‖H s ω l - z i ω l‖ₑ ^ 2 ∂volume ∂P :=
          (Finset.sum_le_sum fun i _ => lintegral_mono fun ω =>
            lintegral_mono_set Set.Ioc_subset_Icc_self).trans
          (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk))
      _ = _ := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hzdef, hvN_eq j]
  have hBle : ∫⁻ ω, ‖B ω‖ₑ ^ 2 ∂P ≤ ∑ j : Fin N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridNode τ j)
      (gridNode τ (j + 1)), ∫⁻ e, ‖φ ω s e - (v j ω).snd e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
    change ∫⁻ ω, ‖stochasticIntegral D.N 𝔽 hN φ hφm hφp hφq (gridNode τ k) ω - K ω‖ₑ ^ 2 ∂P ≤ _
    rw [hB]
    calc ∑ i ∈ Finset.range k, ∫⁻ ω, ∫⁻ s in Set.Ioc (gridNode τ i) (gridNode τ (i + 1)),
          ∫⁻ e, ‖φ ω s e - u i ω e‖ₑ ^ 2 ∂ν ∂volume ∂P
        ≤ ∑ i ∈ Finset.range N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridNode τ i) (gridNode τ (i + 1)),
          ∫⁻ e, ‖φ ω s e - u i ω e‖ₑ ^ 2 ∂ν ∂volume ∂P :=
          (Finset.sum_le_sum fun i _ => lintegral_mono fun ω =>
            lintegral_mono_set Set.Ioc_subset_Icc_self).trans
          (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk))
      _ = _ := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine lintegral_congr fun ω => lintegral_congr fun s => ?_
          refine lintegral_congr_ae ?_
          filter_upwards [hau j ω] with e he
          rw [he, hvN_eq j]
  calc ∫⁻ ω, ‖(Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W 𝔽 hW
          H hm hp hq (gridNode τ k) ω
        + stochasticIntegral D.N 𝔽 hN φ hφm hφp hφq (gridNode τ k) ω)
        - cum (fun j => (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).incr j (v j) ω) k‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * ‖A ω‖ₑ ^ 2 + 2 * ‖B ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsplit] with ω hω
        rw [hω]
        exact enorm_add_sq_le _ _
    _ = 2 * ∫⁻ ω, ‖A ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖B ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left' (hAm.const_mul 2), lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _ := by gcongr

end Dissertation.Aposteriori
