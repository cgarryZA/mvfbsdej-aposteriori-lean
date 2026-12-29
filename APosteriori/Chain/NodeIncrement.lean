/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.HGridCoefficients
import APosteriori.CoupledFBSDEJ.HGridVectorStabilityMixing
import APosteriori.HVecNodeState

/-!
# The increments of an exact discrete solution over one cell

For an exact solution `Θ` of the discrete scheme, a node `i` and a field `v : ℝⁿ → ℝᵐ` which is
Lipschitz with constant `C_v` and satisfies `⟪G δx, δv⟫ ≥ κ |δx|²`, let `Δ = X_{i+1} − X_i`,
`w = E|Y_{i+1} − v(X_i)|²` and `r = E|Y_{i+1} − v(X_{i+1})|²`. Then

* `E|Δ|² = τ² E|b_i|² + τ E‖s_i‖²`,
* `τ E‖Z_i‖² ≤ w ≤ 2 r + 2 C_v² E|Δ|²`,
* `κ E|Δ|² ≤ τ E⟪G b_i, Y_{i+1} − v(X_i)⟫ + τ E⟪G s_i, Z_i⟫ − E⟪G Δ, Y_{i+1} − v(X_{i+1})⟫`.

## Main statements

* `HGridTuple.inner_increment`, `HGridTuple.norm_increment_sq`, `HGridTuple.integrand_le` — the
  scalar identities.
* `HVecTuple.node_increment` — the inequalities above, with the monotone combination of `Θ` and a
  tuple with the same state and vanishing integrand at the node `i`.
-/

open MeasureTheory WithLp APosteriori.OneStep MVFBSDEJ.WellPosedness
  MVFBSDEJ.WellPosedness.System

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-- The Cauchy–Schwarz inequality for finite sums of inner products. -/
theorem sum_inner_le_sqrt_mul_sqrt {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x y : ι → V) :
    ∑ c, inner ℝ (x c) (y c) ≤ √(∑ c, ‖x c‖ ^ 2) * √(∑ c, ‖y c‖ ^ 2) :=
  (Finset.sum_le_sum fun _ _ => real_inner_le_norm _ _).trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace HGridTuple

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
  {D : HGridDrivers μ N H} {Θ : HGridTuple D} (hs : Θ.IsScheme) (i : Fin N)
include hs

omit [IsProbabilityMeasure μ] in
/-- `E|X_{i+1} − X_i|² = τ² E|b_i|² + τ E‖s_i‖²`. -/
theorem norm_increment_sq :
    ‖Θ.Xv i.succ - Θ.Xv i.castSucc‖ ^ 2
      = D.τ ^ 2 * ‖Θ.bv i‖ ^ 2 + D.τ * ∫ ω, ‖Θ.s i ω‖ ^ 2 ∂μ := by
  have e : Θ.Xv i.succ - Θ.Xv i.castSucc = D.τ • Θ.bv i + Θ.sIncr i := by
    rw [hs.Xv_succ]; abel
  have h0 : inner ℝ (D.τ • Θ.bv i) (Θ.sIncr i) = 0 := ((Θ.isPast_bv i).smul D.τ).inner_I _
  rw [e, norm_add_sq_real, h0, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sIncr, sv,
    (D.step i).norm_I_toLpMeas_sq]
  ring

omit [IsProbabilityMeasure μ] in
/-- `E[(X_{i+1} − X_i)(Y_{i+1} − V)] = τ E[b_i (Y_{i+1} − V)] + τ E⟪s_i, Z_i⟫` for `V` in the
past. -/
theorem inner_increment {V : Lp ℝ 2 μ} (hV : D.IsPast i V) :
    inner ℝ (Θ.Xv i.succ - Θ.Xv i.castSucc) (Θ.Yv i.succ - V)
      = D.τ * inner ℝ (Θ.bv i) (Θ.Yv i.succ - V)
        + D.τ * ∫ ω, inner ℝ (Θ.s i ω) (Θ.Z i ω) ∂μ := by
  have e : Θ.Xv i.succ - Θ.Xv i.castSucc = D.τ • Θ.bv i + Θ.sIncr i := by
    rw [hs.Xv_succ]; abel
  have e2 : Θ.Yv i.succ - V = (Θ.Yv i.castSucc - D.τ • Θ.fv i - V) + Θ.zIncr i + Θ.dMv i := by
    rw [hs.Yv_succ]; abel
  have h1 : inner ℝ (Θ.sIncr i) (Θ.Yv i.castSucc - D.τ • Θ.fv i - V) = 0 := by
    rw [real_inner_comm]
    exact (((Θ.isPast_Yv i).sub ((Θ.isPast_fv i).smul D.τ)).sub hV).inner_I _
  have h2 : inner ℝ (Θ.sIncr i) (Θ.dMv i) = 0 := Θ.inner_I_dMv i _
  have h3 : inner ℝ (Θ.sIncr i) (Θ.zIncr i) = D.τ * ∫ ω, inner ℝ (Θ.s i ω) (Θ.Z i ω) ∂μ :=
    (D.step i).inner_I_toLpMeas _ _ _ _
  rw [e, inner_add_left, real_inner_smul_left]
  congr 1
  rw [e2, inner_add_right, inner_add_right, h1, h2, h3]
  ring

omit [IsProbabilityMeasure μ] in
/-- `τ E‖Z_i‖² ≤ E|Y_{i+1} − V|²` for `V` in the past. -/
theorem integrand_le {V : Lp ℝ 2 μ} (hV : D.IsPast i V) :
    D.τ * ∫ ω, ‖Θ.Z i ω‖ ^ 2 ∂μ ≤ ‖Θ.Yv i.succ - V‖ ^ 2 := by
  set A := Θ.Yv i.castSucc - D.τ • Θ.fv i - V
  have e2 : Θ.Yv i.succ - V = Θ.zIncr i + (A + Θ.dMv i) := by
    rw [hs.Yv_succ]; simp only [A]; abel
  have h1 : inner ℝ (Θ.zIncr i) A = 0 := by
    rw [real_inner_comm]
    exact (((Θ.isPast_Yv i).sub ((Θ.isPast_fv i).smul D.τ)).sub hV).inner_I _
  have h2 : inner ℝ (Θ.zIncr i) (Θ.dMv i) = 0 := Θ.inner_I_dMv i _
  have h3 : ‖Θ.zIncr i‖ ^ 2 = D.τ * ∫ ω, ‖Θ.Z i ω‖ ^ 2 ∂μ := (D.step i).norm_I_toLpMeas_sq _ _
  rw [e2, norm_add_sq_real, inner_add_right, h1, h2, h3]
  linarith [sq_nonneg ‖A + Θ.dMv i‖]

end HGridTuple

namespace HVecTuple

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {Θ Θ₀ : HVecTuple D n m} {G : Matrix (Fin m) (Fin n) ℝ}

omit [IsProbabilityMeasure μ] in
/-- The monotone combination with a tuple having the same state and vanishing integrand at the node
`i` is `E⟪G (s_i − s⁰_i), Z_i⟫`. -/
theorem Bmono_eq_of_state_eq (i : Fin N)
    (hX : ∀ a, (Θ₀.fwd a).X i.castSucc = (Θ.fwd a).X i.castSucc)
    (hY : ∀ c, (Θ₀.bwd c).Y i.castSucc = (Θ.bwd c).Y i.castSucc)
    (hZ : ∀ c, (Θ₀.bwd c).Z i = 0) :
    Θ.Bmono Θ₀ G i = ∑ c, ∫ ω, inner ℝ ((Θ.mixTuple G c).s i ω) ((Θ.bwd c).Z i ω) ∂μ
      - ∑ c, ∫ ω, inner ℝ ((Θ₀.mixTuple G c).s i ω) ((Θ.bwd c).Z i ω) ∂μ := by
  unfold Bmono
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [HGridTuple.Bmono_eq, ← integral_sub
    (integrable_inner_of_memLp ((Θ.mixTuple G c).memLp_s i) ((Θ.bwd c).memLp_Z i))
    (integrable_inner_of_memLp ((Θ₀.mixTuple G c).memLp_s i) ((Θ.bwd c).memLp_Z i))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h1 : (Θ₀.mixTuple G c).X i.castSucc ω = (Θ.mixTuple G c).X i.castSucc ω := by
    change ∑ a, G c a * (Θ₀.fwd a).X i.castSucc ω = ∑ a, G c a * (Θ.fwd a).X i.castSucc ω
    simp only [hX]
  have h2 : (Θ₀.mixTuple G c).Y i.castSucc ω = (Θ.mixTuple G c).Y i.castSucc ω :=
    congrFun (hY c) ω
  have h3 : (Θ₀.mixTuple G c).Z i ω = 0 := congrFun (hZ c) ω
  dsimp only
  rw [h1, h2, h3, sub_self, sub_self, mul_zero, mul_zero, sub_zero, sub_zero, zero_add,
    inner_sub_left]
  rfl

omit [IsProbabilityMeasure μ] in
/-- `E⟪F, F'⟫` is an inner product of `L²`. -/
theorem integral_inner_eq_inner_toLp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F F' : Ω → V} (hF : MemLp F 2 μ) (hF' : MemLp F' 2 μ) :
    ∫ ω, inner ℝ (F ω) (F' ω) ∂μ = inner ℝ (hF.toLp F) (hF'.toLp F') := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, hF'.coeFn_toLp] with ω a1 a2
  rw [a1, a2]

omit [IsProbabilityMeasure μ] in
/-- `∑_c E⟪(G s⁰_i)_c, Z_{c,i}⟫ ≤ ‖G‖ (E‖s⁰_i‖²)^{1/2} (E‖Z_i‖²)^{1/2}`. -/
theorem sum_integral_inner_mix_le (i : Fin N) :
    ∑ c, ∫ ω, inner ℝ ((Θ₀.mixTuple G c).s i ω) ((Θ.bwd c).Z i ω) ∂μ
      ≤ ‖GX G‖ * √(∑ a, ∫ ω, ‖(Θ₀.fwd a).s i ω‖ ^ 2 ∂μ)
        * √(∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ) := by
  have hn : ∀ {F : Ω → WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)} (hF : MemLp F 2 μ),
      ‖hF.toLp F‖ ^ 2 = ∫ ω, ‖F ω‖ ^ 2 ∂μ := fun {F} hF => by
    rw [← real_inner_self_eq_norm_sq, ← integral_inner_eq_inner_toLp hF hF]
    simp only [real_inner_self_eq_norm_sq]
  have h5 : ∀ c, ∫ ω, inner ℝ ((Θ₀.mixTuple G c).s i ω) ((Θ.bwd c).Z i ω) ∂μ
      = inner ℝ (((Θ₀.mixTuple G c).memLp_s i).toLp _) (((Θ.bwd c).memLp_Z i).toLp _) :=
    fun c => integral_inner_eq_inner_toLp _ _
  simp only [h5]
  refine (sum_inner_le_sqrt_mul_sqrt _ _).trans ?_
  simp only [hn]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg (GX G)), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  change ∑ c, ∫ ω, ‖∑ a, G c a • (Θ₀.fwd a).s i ω‖ ^ 2 ∂μ ≤ _
  exact sum_integral_norm_sq_le_of_pointwise
    (F := fun c ω => ∑ a, G c a • (Θ₀.fwd a).s i ω) (F' := fun a => (Θ₀.fwd a).s i)
    (fun c => memLp_finsetSum Finset.univ fun a _ => ((Θ₀.fwd a).memLp_s i).const_smul (G c a))
    (fun a => (Θ₀.fwd a).memLp_s i)
    fun ω => sum_norm_sum_smul_sq_le_of_opNorm_le le_rfl _

/-- **The increments over one cell**: with `eΔ = E|X_{i+1} − X_i|²`, `w ≥ 0` a bound of the size of
`Y_{i+1} − v(X_i)`, `r = E|Y_{i+1} − v(X_{i+1})|²`, `b₂ = E|b_i|²`, `s₂ = E‖s_i‖²`,
`s₀ = E‖s⁰_i‖²` and `q = E‖Z_i‖²`. -/
theorem node_increment (hs : Θ.IsScheme) (i : Fin N)
    (hX : ∀ a, (Θ₀.fwd a).X i.castSucc = (Θ.fwd a).X i.castSucc)
    (hY : ∀ c, (Θ₀.bwd c).Y i.castSucc = (Θ.bwd c).Y i.castSucc)
    (hZ : ∀ c, (Θ₀.bwd c).Z i = 0)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {κ Cv : ℝ} (hCv : 0 ≤ Cv)
    (hvm : ∀ x x', κ * ‖x - x'‖ ^ 2 ≤ inner ℝ (GX G (x - x')) (v x - v x'))
    (hvl : ∀ x x', ‖v x - v x'‖ ≤ Cv * ‖x - x'‖) :
    ∃ eΔ w : ℝ, 0 ≤ eΔ ∧ 0 ≤ w
      ∧ eΔ = D.τ ^ 2 * ∑ a, ‖(Θ.fwdTuple a).bv i‖ ^ 2 + D.τ * ∑ a, ∫ ω, ‖(Θ.fwd a).s i ω‖ ^ 2 ∂μ
      ∧ D.τ * ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ ≤ w
      ∧ w ≤ 2 * ∫ ω, ‖Θ.yAt i.succ ω - v (Θ.xAt i.succ ω)‖ ^ 2 ∂μ + 2 * Cv ^ 2 * eΔ
      ∧ κ * eΔ ≤ D.τ * (‖GX G‖ * √(∑ a, ‖(Θ.fwdTuple a).bv i‖ ^ 2) * √w)
        + ‖GX G‖ * √eΔ * √(∫ ω, ‖Θ.yAt i.succ ω - v (Θ.xAt i.succ ω)‖ ^ 2 ∂μ)
        + D.τ * (Θ.Bmono Θ₀ G i + ‖GX G‖ * √(∑ a, ∫ ω, ‖(Θ₀.fwd a).s i ω‖ ^ 2 ∂μ)
          * √(∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ)) := by
  have hvc : Continuous v := (LipschitzWith.of_dist_le_mul (K := Cv.toNNReal) fun x x' => by
    rw [Real.coe_toNNReal _ hCv, dist_eq_norm, dist_eq_norm]; exact hvl x x').continuous
  have hvM : ∀ k, MemLp (fun ω => v (Θ.xAt k ω)) 2 μ := fun k => by
    have h1 : MemLp (fun ω => v (Θ.xAt k ω) - v 0) 2 μ :=
      (Θ.memLp_xAt k).of_le_mul (c := Cv)
        ((hvc.comp_aestronglyMeasurable (Θ.memLp_xAt k).1).sub aestronglyMeasurable_const)
        (ae_of_all _ fun ω => by simpa using hvl (Θ.xAt k ω) 0)
    exact (h1.add (memLp_const (v 0))).ae_eq (ae_of_all _ fun ω => sub_add_cancel _ _)
  have hvM' := fun k => memLp_piLp_iff.1 (hvM k)
  set V : Fin m → Lp ℝ 2 μ := fun c => (hvM' i.castSucc c).toLp _ with hVdef
  set V' : Fin m → Lp ℝ 2 μ := fun c => (hvM' i.succ c).toLp _ with hV'def
  have hVp : ∀ c, D.IsPast i (V c) := fun c => ⟨_, hvM' i.castSucc c,
    (PiLp.continuous_apply 2 _ c).comp_stronglyMeasurable
      (hvc.comp_stronglyMeasurable (Θ.stronglyMeasurable_xAt i.castSucc)), rfl⟩
  set B : Fin m → HGridTuple D := fun c => Θ.mixTuple G c with hBdef
  have hB : ∀ c, (B c).IsScheme := hs.mixTuple G
  set Δ : Fin m → Lp ℝ 2 μ := fun c => (B c).Xv i.succ - (B c).Xv i.castSucc with hΔdef
  set δ : Fin n → Lp ℝ 2 μ := fun a => (Θ.fwdTuple a).Xv i.succ - (Θ.fwdTuple a).Xv i.castSucc
    with hδdef
  set eΔ := ∑ a, ‖δ a‖ ^ 2 with heΔ
  set w := ∑ c, ‖(B c).Yv i.succ - V c‖ ^ 2 with hw
  set r := ∫ ω, ‖Θ.yAt i.succ ω - v (Θ.xAt i.succ ω)‖ ^ 2 ∂μ with hr
  have hδΔ : ∀ c, Δ c = ∑ a, G c a • δ a := fun c => by
    simp only [hΔdef, hδdef, hBdef, mixTuple_Xv, smul_sub, Finset.sum_sub_distrib]
  have hΔn : ∑ c, ‖Δ c‖ ^ 2 ≤ ‖GX G‖ ^ 2 * eΔ := by
    simp only [hδΔ]
    exact sum_norm_sum_smul_sq_le_of_opNorm_le le_rfl _
  have mX : MemLp (fun ω => Θ.xAt i.succ ω - Θ.xAt i.castSucc ω) 2 μ :=
    (Θ.memLp_xAt _).sub (Θ.memLp_xAt _)
  have mV : MemLp (fun ω => v (Θ.xAt i.succ ω) - v (Θ.xAt i.castSucc ω)) 2 μ :=
    (hvM _).sub (hvM _)
  have mR : MemLp (fun ω => Θ.yAt i.succ ω - v (Θ.xAt i.succ ω)) 2 μ :=
    (Θ.memLp_yAt _).sub (hvM _)
  -- energies of coordinates
  have hcoord : ∀ {q : ℕ} {F : Ω → EuclideanSpace ℝ (Fin q)}, MemLp F 2 μ →
      ∫ ω, ‖F ω‖ ^ 2 ∂μ = ∑ a, ∫ ω, F ω a ^ 2 ∂μ := fun {q F} hF => by
    rw [← integral_finsetSum _ fun a _ => (memLp_piLp_iff.1 hF a).integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun ω => EuclideanSpace.real_norm_sq_eq _)
  have hns : ∀ {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂μ := fun hf hg => by
    rw [← MemLp.toLp_sub hf hg, norm_toLp_sq]; rfl
  have e1 : eΔ = ∫ ω, ‖Θ.xAt i.succ ω - Θ.xAt i.castSucc ω‖ ^ 2 ∂μ := by
    rw [hcoord mX]
    exact Finset.sum_congr rfl fun a _ => hns _ _
  have e2 : ∑ c, ‖(B c).Yv i.succ - V' c‖ ^ 2 = r := by
    rw [hr, hcoord mR]
    exact Finset.sum_congr rfl fun a _ => hns _ _
  have e3 : ∑ c, ‖V' c - V c‖ ^ 2 ≤ Cv ^ 2 * eΔ := by
    have h1 : ∑ c, ‖V' c - V c‖ ^ 2
        = ∫ ω, ‖v (Θ.xAt i.succ ω) - v (Θ.xAt i.castSucc ω)‖ ^ 2 ∂μ := by
      rw [hcoord mV]
      exact Finset.sum_congr rfl fun a _ => hns _ _
    rw [h1, e1, ← integral_const_mul]
    refine integral_mono (integrable_norm_sq_of_memLp mV)
      ((integrable_norm_sq_of_memLp mX).const_mul _) fun ω => ?_
    change _ ≤ Cv ^ 2 * _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvl _ _) 2
  have hq : ∀ c, D.τ * ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ ≤ ‖(B c).Yv i.succ - V c‖ ^ 2 :=
    fun c => HGridTuple.integrand_le (hB c) i (hVp c)
  have hmono : κ * eΔ ≤ ∑ c, inner ℝ (Δ c) (V' c - V c) := by
    have h1 : ∑ c, inner ℝ (Δ c) (V' c - V c)
        = ∫ ω, inner ℝ (GX G (Θ.xAt i.succ ω - Θ.xAt i.castSucc ω))
          (v (Θ.xAt i.succ ω) - v (Θ.xAt i.castSucc ω)) ∂μ := by
      have mG : MemLp (fun ω => GX G (Θ.xAt i.succ ω - Θ.xAt i.castSucc ω)) 2 μ :=
        (GX G).comp_memLp' mX
      have h2 : ∀ c, Integrable (fun ω => (GX G (Θ.xAt i.succ ω - Θ.xAt i.castSucc ω)) c
          * (v (Θ.xAt i.succ ω) - v (Θ.xAt i.castSucc ω)) c) μ := fun c =>
        (memLp_piLp_iff.1 mG c).integrable_mul (memLp_piLp_iff.1 mV c)
      have h3 : ∀ c, inner ℝ (Δ c) (V' c - V c)
          = ∫ ω, (GX G (Θ.xAt i.succ ω - Θ.xAt i.castSucc ω)) c
          * (v (Θ.xAt i.succ ω) - v (Θ.xAt i.castSucc ω)) c ∂μ := fun c => by
        change inner ℝ (((B c).memLp_X i.succ).toLp _ - ((B c).memLp_X i.castSucc).toLp _)
          ((hvM' i.succ c).toLp _ - (hvM' i.castSucc c).toLp _) = _
        rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, inner_toLp_toLp]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        change (∑ a, G c a * (Θ.fwd a).X i.succ ω - ∑ a, G c a * (Θ.fwd a).X i.castSucc ω) * _
          = (∑ a, G c a * ((Θ.fwd a).X i.succ ω - (Θ.fwd a).X i.castSucc ω)) * _
        simp only [mul_sub, Finset.sum_sub_distrib]
        rfl
      simp only [h3]
      rw [← integral_finsetSum _ fun c _ => h2 c]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun c _ => by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have mG : MemLp (fun ω => GX G (Θ.xAt i.succ ω - Θ.xAt i.castSucc ω)) 2 μ :=
      (GX G).comp_memLp' mX
    rw [h1, e1, ← integral_const_mul]
    exact integral_mono ((integrable_norm_sq_of_memLp mX).const_mul _)
      (integrable_inner_of_memLp mG mV) fun ω => hvm _ _
  refine ⟨eΔ, w, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [heΔ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => HGridTuple.norm_increment_sq (hs.fwdTuple a) i
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hq c
  · have h1 : ∀ c, ‖(B c).Yv i.succ - V c‖ ^ 2
        ≤ 2 * ‖(B c).Yv i.succ - V' c‖ ^ 2 + 2 * ‖V' c - V c‖ ^ 2 := fun c => by
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le_norm_sub_add_norm_sub ((B c).Yv i.succ) (V' c) (V c)) 2
      nlinarith [sq_nonneg (‖(B c).Yv i.succ - V' c‖ - ‖V' c - V c‖)]
    have h2 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h1 c
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e2] at h2
    linarith
  · have h1 : ∑ c, inner ℝ (Δ c) (V' c - V c)
        = D.τ * ∑ c, inner ℝ ((B c).bv i) ((B c).Yv i.succ - V c)
          + D.τ * ∑ c, ∫ ω, inner ℝ ((B c).s i ω) ((Θ.bwd c).Z i ω) ∂μ
          + ∑ c, inner ℝ (Δ c) (V' c - (B c).Yv i.succ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h2 := HGridTuple.inner_increment (hB c) i (hVp c)
      have h3 : V' c - V c = ((B c).Yv i.succ - V c) + (V' c - (B c).Yv i.succ) := by abel
      rw [h3, inner_add_right, h2]
      rfl
    have hGs : ∀ x : ℝ, 0 ≤ x → √(‖GX G‖ ^ 2 * x) = ‖GX G‖ * √x := fun x _ => by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have h2 : ∑ c, inner ℝ ((B c).bv i) ((B c).Yv i.succ - V c)
        ≤ ‖GX G‖ * √(∑ a, ‖(Θ.fwdTuple a).bv i‖ ^ 2) * √w := by
      refine (sum_inner_le_sqrt_mul_sqrt _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      rw [← hGs _ (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      simp only [hBdef, mixTuple_bv]
      exact sum_norm_sum_smul_sq_le_of_opNorm_le le_rfl _
    have h3 : ∑ c, inner ℝ (Δ c) (V' c - (B c).Yv i.succ) ≤ ‖GX G‖ * √eΔ * √r := by
      refine (sum_inner_le_sqrt_mul_sqrt _ _).trans ?_
      simp only [norm_sub_rev (V' _), e2]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [← hGs _ (by positivity)]
      exact Real.sqrt_le_sqrt hΔn
    have h4 := sum_integral_inner_mix_le (Θ := Θ) (Θ₀ := Θ₀) (G := G) i
    have h6 := Bmono_eq_of_state_eq (G := G) i hX hY hZ
    have h7 : ∑ c, ∫ ω, inner ℝ ((B c).s i ω) ((Θ.bwd c).Z i ω) ∂μ
        ≤ Θ.Bmono Θ₀ G i + ‖GX G‖ * √(∑ a, ∫ ω, ‖(Θ₀.fwd a).s i ω‖ ^ 2 ∂μ)
          * √(∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ) := by
      rw [h6]
      linarith
    have a1 := mul_le_mul_of_nonneg_left h2 D.τ_nonneg
    have a2 := mul_le_mul_of_nonneg_left h7 D.τ_nonneg
    linarith

end HVecTuple

end APosteriori.CoupledFBSDEJ
