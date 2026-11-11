/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecPlugInBridgeMemLp

/-!
# The statistic plug-in estimator

Let the drivers of the discrete scheme carry integrands in `ℝᵈ ⊕₂ L²(ν)` on a grid of horizon
`N τ ≤ T`, and let `C = (b, σ, h, f, g)` be coefficients that read the law only through statistics:
maps `Sᵢ : P₂(H) → V` for `i < N` and `S_N : P₂(ℝⁿ) → W` into normed spaces, and maps `b̃, f̃, g̃`
with

`b(tᵢ, θ, μ) = b̃(tᵢ, θ, Sᵢ(μ))`,   `f(tᵢ, θ, μ) = f̃(tᵢ, θ, Sᵢ(μ))`,   `g(x, ρ) = g̃(x, S_N(ρ))`.

For a candidate `Θ` and a deterministic statistic path `s = ((sᵢ)_{i<N}, s_N)`, the statistic
plug-in estimator `Eπ^plug(s)` is the estimator of Definition 3.6 with `b̃, f̃` evaluated at `sᵢ`
and `g̃` at `s_N`, the forward integrand `(σ, h)` being read along the candidate as in Definition
3.6:

`Eπ^plug(s) = E|X₀ − ξ₀|² + E|Y_N − g̃(X_N, s_N)|² + maxᵢ E|Cˣᵢ(s)|² + maxᵢ E|Cʸᵢ(s)|²`,

`Cˣᵢ(s) = X_{i+1} − X₀ − ∑_{j ≤ i} (b̃(t_j, Θ_j, s_j) τ + I_j (σ, h)(t_j, Θ_j, Law Θ_j))`,

`Cʸᵢ(s) = Y_{i+1} − Y₀ + ∑_{j ≤ i} (f̃(t_j, Θ_j, s_j) τ − I_j (Z_j, U_j)) − M_{i+1}`.

At the own statistic path `sᵢ = Sᵢ(Law Θᵢ)`, `s_N = S_N(Law X_N)` it is `Eπ`. If `b̃, f̃, g̃` are
Lipschitz in the statistic with constants `K_b, K_f, K_g` and measurable in the state, and the
coefficients are square integrable along the candidate at its own laws, then with
`ε_stat(s) = max(maxᵢ ‖sᵢ − Sᵢ(Law Θᵢ)‖, ‖s_N − S_N(Law X_N)‖)` (Corollary C.2)

`|√Eπ^plug(s) − √Eπ| ≤ (T² K_b² + T² K_f² + K_g²)^{1/2} ε_stat(s)`:

the two estimators are those of two vector tuples with the state of the candidate, whose drift,
driver and terminal values differ at every point by at most `|K_b| ε`, `|K_f| ε` and `|K_g| ε`,
and whose forward integrands agree; the square root of the estimator is the Euclidean length of a
vector with four components, of which three move by at most `N τ |K_b| ε`, `N τ |K_f| ε` and
`|K_g| ε`.

## Main definitions

* `HVecCand.resXStat`, `HVecCand.resYStat`, `HVecCand.EpiStat` — the cumulative residual paths
  and the estimator at a statistic path.
* `HVecCand.statGap` — the statistic discrepancy `ε_stat(s)`.
* `HVecTuple.statAlongOfMemLp` — the coefficient values at a statistic path, as coefficient
  values of a vector tuple.

## Main statements

* `abs_sqrt_add_sq_sub_le_sqrt`, `HVecTuple.abs_sqrt_EpiWith_withCoeff_sub_le_sqrt` — the
  Euclidean form of the comparison of two vector estimators.
* `HVecCand.EpiStat_own` — at the own statistic path the statistic plug-in estimator is `Eπ`.
* `HVecCand.EpiPlug_eq_EpiStat` — at a law flow, for coefficients reading the law through
  statistics, the plug-in estimator is the statistic plug-in estimator at the statistics of the
  flow.
* `HVecCand.abs_sqrt_EpiStat_sub_le` — the bound of Corollary C.2.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness
    APosteriori.WellPosedness MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
        MVFBSDEJ.WellPosedness.Spec APosteriori APosteriori.Spec APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### The Euclidean form of the four-component bound -/

/-- The Euclidean length of `(√r, b, c, e)` moves by at most the Euclidean length of the moves of
the last three components: `|√(r + b'² + c'² + e'²) − √(r + b² + c² + e²)| ≤ √(β² + γ² + δ²)`
whenever `|b' − b| ≤ β`, `|c' − c| ≤ γ` and `|e' − e| ≤ δ`. -/
theorem abs_sqrt_add_sq_sub_le_sqrt {r b c e b' c' e' β γ δ : ℝ} (hr : 0 ≤ r)
    (hbb : |b' - b| ≤ β) (hcc : |c' - c| ≤ γ) (hee : |e' - e| ≤ δ) :
    |Real.sqrt (r + b' ^ 2 + c' ^ 2 + e' ^ 2) - Real.sqrt (r + b ^ 2 + c ^ 2 + e ^ 2)|
      ≤ Real.sqrt (β ^ 2 + γ ^ 2 + δ ^ 2) := by
  have key := abs_sqrt_sum_norm_sq_sub_le (V := ℝ) ![Real.sqrt r, b', c', e']
    ![Real.sqrt r, b, c, e]
  have hsq : ∀ x : ℝ, ‖x‖ ^ 2 = x ^ 2 := fun x => by rw [Real.norm_eq_abs, sq_abs]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsq, Real.sq_sqrt hr, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at key
  refine key.trans (Real.sqrt_le_sqrt ?_)
  have e1 : (b' - b) ^ 2 ≤ β ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbb 2
  have e2 : (c' - c) ^ 2 ≤ γ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcc 2
  have e3 : (e' - e) ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hee 2
  linarith

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {E : Type*} [MeasurableSpace E]
  {ν : Measure E} {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {Θ : HVecTuple D n m} {cd : HVecCoeffData D n m}

/-- **The vector estimator under a change of the coefficient values, Euclidean form**: if at
every node `∑ₐ E|δb_{a,j}|² ≤ A_b²`, `∑ₐ E‖δs_{a,j}‖² ≤ A_s²`, `∑_c E|δf_{c,j}|² ≤ A_f²` and
`∑_c E|δg_c|² ≤ A_g²`, then for every `r ≥ 0`
`|√E(r)(new values) − √E(r)| ≤ √(A_g² + (N τ A_b + √(N τ) A_s)² + (N τ A_f)²)`. -/
theorem abs_sqrt_EpiWith_withCoeff_sub_le_sqrt [NeZero N] {r Ab As Af Ag : ℝ} (hr : 0 ≤ r)
    (hAb : 0 ≤ Ab) (hAs : 0 ≤ As) (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hb : ∀ j, ∑ a, ‖(Θ.fwdTuple a).db ((Θ.withCoeff cd).fwdTuple a) j‖ ^ 2 ≤ Ab ^ 2)
    (hs : ∀ j, ∑ a, (Θ.fwdTuple a).eδs ((Θ.withCoeff cd).fwdTuple a) j ≤ As ^ 2)
    (hf : ∀ j, ∑ c, ‖((Θ.withCoeff cd).bwdTuple c).df (Θ.bwdTuple c) j‖ ^ 2 ≤ Af ^ 2)
    (hg : ∑ c, ‖(Θ.bwdTuple c).dg ((Θ.withCoeff cd).bwdTuple c)‖ ^ 2 ≤ Ag ^ 2) :
    |Real.sqrt ((Θ.withCoeff cd).EpiWith r) - Real.sqrt (Θ.EpiWith r)|
      ≤ Real.sqrt (Ag ^ 2 + ((N : ℝ) * D.τ * Ab + Real.sqrt ((N : ℝ) * D.τ) * As) ^ 2
        + ((N : ℝ) * D.τ * Af) ^ 2) := by
  have hsum : ∀ (ι : Type) [Fintype ι] (F : ι → ℝ), (∀ i, 0 ≤ F i) →
      Real.sqrt (∑ i, F i) ^ 2 = ∑ i, F i := fun ι _ F hF =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hF i)
  have hsup : ∀ F : Fin N → ℝ, (∀ i, 0 ≤ F i) →
      Finset.univ.sup' Finset.univ_nonempty F
        = (Finset.univ.sup' Finset.univ_nonempty fun i => Real.sqrt (F i)) ^ 2 := by
    intro F hF
    rw [← sqrt_sup'_eq, Real.sq_sqrt]
    exact Finset.le_sup'_of_le F (Finset.mem_univ ⟨0, NeZero.pos N⟩) (hF _)
  have hE : ∀ Ψ : HVecTuple D n m, Ψ.EpiWith r
      = r + Real.sqrt (∑ c, ‖(Ψ.bwdTuple c).rYT‖ ^ 2) ^ 2
        + (Finset.univ.sup' Finset.univ_nonempty
            fun i => Real.sqrt (∑ a, ‖(Ψ.fwdTuple a).CX i‖ ^ 2)) ^ 2
        + (Finset.univ.sup' Finset.univ_nonempty
            fun i => Real.sqrt (∑ c, ‖(Ψ.bwdTuple c).CY i‖ ^ 2)) ^ 2 := by
    intro Ψ
    rw [EpiWith, hsum _ _ fun c => sq_nonneg _,
      ← hsup _ fun i => Finset.sum_nonneg fun a _ => sq_nonneg _,
      ← hsup _ fun i => Finset.sum_nonneg fun c _ => sq_nonneg _]
  rw [hE, hE]
  exact abs_sqrt_add_sq_sub_le_sqrt hr (abs_sqrt_sum_rYT_withCoeff_sub_le hAg hg)
    (abs_sup'_sub_sup'_le_of_abs_sub_le _ _ fun i =>
      abs_sqrt_sum_CX_withCoeff_sub_le hAb hAs hb hs i)
    (abs_sup'_sub_sup'_le_of_abs_sub_le _ _ fun i => abs_sqrt_sum_CY_withCoeff_sub_le hAf hf i)

end HVecTuple

/-! ### The estimator at a statistic path -/

namespace HVecCand
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecCand D n m) (C : Coeffs ν n m d) (T : ℝ)
  {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
  (bt : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin n))
  (ft : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin m))
  (gt : EuclideanSpace ℝ (Fin n) → W → EuclideanSpace ℝ (Fin m))
  (s : Fin N → V) (sN : W)

/-- **The cumulative forward residual path at a statistic path** on the forward coordinate `a`:
`Cˣᵢ(s) = X_{i+1} − X₀ − ∑_{j ≤ i} (b̃(t_j, Θ_j, s_j) τ + I_j (σ, h)(t_j, Θ_j, Law Θ_j))`. -/
noncomputable def resXStat (i : Fin N) (a : Fin n) (ω : Ω) : ℝ :=
  Θ.X a i.succ ω - Θ.X a 0 ω
    - cum (fun j => D.τ * bt (gridPt T N j) (Θ.toTuple.nodeState j ω) (s j) a
      + D.incr j (Θ.toTuple.evalS C T j a) ω) i.succ

/-- **The cumulative backward residual path at a statistic path** on the backward coordinate `c`:
`Cʸᵢ(s) = Y_{i+1} − Y₀ + ∑_{j ≤ i} (f̃(t_j, Θ_j, s_j) τ − I_j (Z_j, U_j)) − M_{i+1}`. -/
noncomputable def resYStat (i : Fin N) (c : Fin m) (ω : Ω) : ℝ :=
  Θ.Y c i.succ ω - Θ.Y c 0 ω
    + cum (fun j => D.τ * ft (gridPt T N j) (Θ.toTuple.nodeState j ω) (s j) c
      - D.incr j (Θ.Z c j) ω) i.succ
    - Θ.M c i.succ ω

/-- **The statistic plug-in estimator** `Eπ^plug(s)`: the estimator of Definition 3.6 with `b̃, f̃`
evaluated at the statistics `sᵢ` and `g̃` at `s_N`,
`Eπ^plug(s) = E|X₀ − ξ₀|² + E|Y_N − g̃(X_N, s_N)|² + maxᵢ E|Cˣᵢ(s)|² + maxᵢ E|Cʸᵢ(s)|²`. -/
noncomputable def EpiStat [NeZero N] (ξ₀ : Fin n → Ω → ℝ) : ℝ :=
  ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ
    + ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - gt (Θ.toTuple.xAt (Fin.last N) ω) sN c) ^ 2 ∂μ
    + Finset.univ.sup' Finset.univ_nonempty
        (fun i => ∑ a, ∫ ω, Θ.resXStat C T bt s i a ω ^ 2 ∂μ)
    + Finset.univ.sup' Finset.univ_nonempty
        (fun i => ∑ c, ∫ ω, Θ.resYStat T ft s i c ω ^ 2 ∂μ)

/-- **The statistic discrepancy** of a statistic path against the statistics of the candidate:
`ε_stat(s) = max(maxᵢ ‖sᵢ − Sᵢ(Law Θᵢ)‖, ‖s_N − S_N(Law X_N)‖)`. -/
noncomputable def statGap [NeZero N] (S : Fin N → P2 (TupleH ν n m d) → V)
    (SN : P2 (EuclideanSpace ℝ (Fin n)) → W) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun i => ‖s i - S i (Θ.toTuple.lawFlow i)‖)
    ‖sN - SN Θ.toTuple.lawTerm‖

variable {C T bt ft gt}
variable {S : Fin N → P2 (TupleH ν n m d) → V} {SN : P2 (EuclideanSpace ℝ (Fin n)) → W}

theorem statGap_nonneg [NeZero N] : 0 ≤ Θ.statGap s sN S SN :=
  (norm_nonneg _).trans (le_max_right _ _)

theorem norm_sub_le_statGap [NeZero N] (i : Fin N) :
    ‖S i (Θ.toTuple.lawFlow i) - s i‖ ≤ Θ.statGap s sN S SN := by
  rw [norm_sub_rev]
  exact (Finset.le_sup' (fun i => ‖s i - S i (Θ.toTuple.lawFlow i)‖) (Finset.mem_univ i)).trans
    (le_max_left _ _)

theorem norm_sub_le_statGap_last [NeZero N] :
    ‖SN Θ.toTuple.lawTerm - sN‖ ≤ Θ.statGap s sN S SN := by
  rw [norm_sub_rev]
  exact le_max_right _ _

omit [NormedAddCommGroup V] [NormedAddCommGroup W] in
/-- **At the own statistic path the statistic plug-in estimator is the estimator**: if
`b(tᵢ, θ, μ) = b̃(tᵢ, θ, Sᵢ(μ))`, `f(tᵢ, θ, μ) = f̃(tᵢ, θ, Sᵢ(μ))` and `g(x, ρ) = g̃(x, S_N(ρ))`,
then `Eπ^plug(s) = Eπ` at `sᵢ = Sᵢ(Law Θᵢ)`, `s_N = S_N(Law X_N)`. -/
theorem EpiStat_own [NeZero N]
    (hb : ∀ (i : Fin N) θ μ', C.b (gridPt T N i) θ μ' = bt (gridPt T N i) θ (S i μ'))
    (hf : ∀ (i : Fin N) θ μ', C.f (gridPt T N i) θ μ' = ft (gridPt T N i) θ (S i μ'))
    (hg : ∀ x ρ, C.g x ρ = gt x (SN ρ)) (ξ₀ : Fin n → Ω → ℝ) :
    Θ.EpiStat C T bt ft gt (fun i => S i (Θ.toTuple.lawFlow i)) (SN Θ.toTuple.lawTerm) ξ₀
      = Θ.Epi C T ξ₀ := by
  simp only [EpiStat, Epi, resXStat, resYStat, resX, resY, HVecTuple.evalB, HVecTuple.evalF,
    HVecTuple.evalG, hb, hf, hg]
  rfl

omit [NormedAddCommGroup V] [NormedAddCommGroup W] in
/-- **At a law flow the plug-in estimator is the statistic plug-in estimator at its statistics**:
if `b(tᵢ, θ, μ) = b̃(tᵢ, θ, Sᵢ(μ))`, `f(tᵢ, θ, μ) = f̃(tᵢ, θ, Sᵢ(μ))`, `g(x, ρ) = g̃(x, S_N(ρ))` and
`σ`, `h` do not depend on the law at the nodes, then `Eπ^plug(ϱ) = Eπ^plug(s)` at
`sᵢ = Sᵢ(ϱᵢ)`, `s_N = S_N(ρ)`. -/
theorem EpiPlug_eq_EpiStat [NeZero N]
    (hb : ∀ (i : Fin N) θ μ', C.b (gridPt T N i) θ μ' = bt (gridPt T N i) θ (S i μ'))
    (hf : ∀ (i : Fin N) θ μ', C.f (gridPt T N i) θ μ' = ft (gridPt T N i) θ (S i μ'))
    (hg : ∀ x ρ, C.g x ρ = gt x (SN ρ))
    (hσ : ∀ (i : Fin N) θ μ' μ'', C.σ (gridPt T N i) θ μ' = C.σ (gridPt T N i) θ μ'')
    (hh : ∀ (i : Fin N) θ μ' μ'', C.h (gridPt T N i) θ μ' = C.h (gridPt T N i) θ μ'')
    (ξ₀ : Fin n → Ω → ℝ) (ϱ : Fin N → P2 (TupleH ν n m d)) (ρ : P2 (EuclideanSpace ℝ (Fin n))) :
    Θ.EpiPlug C T ξ₀ ϱ ρ = Θ.EpiStat C T bt ft gt (fun i => S i (ϱ i)) (SN ρ) ξ₀ := by
  have hs : ∀ j a, Θ.toTuple.evalAtS C T ϱ j a = Θ.toTuple.evalS C T j a := by
    intro j a
    funext ω
    simp only [HVecTuple.evalAtS, HVecTuple.evalS]
    rw [hσ j _ (ϱ j) (lawP2 μ (Θ.toTuple.nodeState j)),
      hh j _ (ϱ j) (lawP2 μ (Θ.toTuple.nodeState j))]
  simp only [EpiPlug, EpiStat, resXAt, resYAt, resXStat, resYStat, hs, HVecTuple.evalAtB,
    HVecTuple.evalAtF, HVecTuple.evalAtG, hb, hf, hg]

end HVecCand

/-! ### Coefficients reading the law through statistics -/

section StatFactor

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {n m d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- **Coefficients reading the law at the nodes through statistics**: on the grid
`tᵢ = i T / N`, `b(tᵢ, θ, μ) = b̃(tᵢ, θ, Sᵢ(μ))`, `f(tᵢ, θ, μ) = f̃(tᵢ, θ, Sᵢ(μ))` and
`g(x, ρ) = g̃(x, S_N(ρ))`, with `b̃, f̃, g̃` Lipschitz in the statistic with constants
`K_b, K_f, K_g` and measurable in the state. -/
structure StatFactor (C : Coeffs ν n m d) (T : ℝ) (N : ℕ) (S : Fin N → P2 (TupleH ν n m d) → V)
    (SN : P2 (EuclideanSpace ℝ (Fin n)) → W)
    (bt : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin n))
    (ft : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin m))
    (gt : EuclideanSpace ℝ (Fin n) → W → EuclideanSpace ℝ (Fin m)) (Kb Kf Kg : ℝ) : Prop where
  b_eq : ∀ (i : Fin N) θ μ, C.b (gridPt T N i) θ μ = bt (gridPt T N i) θ (S i μ)
  f_eq : ∀ (i : Fin N) θ μ, C.f (gridPt T N i) θ μ = ft (gridPt T N i) θ (S i μ)
  g_eq : ∀ x ρ, C.g x ρ = gt x (SN ρ)
  b_lip : ∀ (i : Fin N) θ (x y : V),
    ‖bt (gridPt T N i) θ x - bt (gridPt T N i) θ y‖ ≤ Kb * ‖x - y‖
  f_lip : ∀ (i : Fin N) θ (x y : V),
    ‖ft (gridPt T N i) θ x - ft (gridPt T N i) θ y‖ ≤ Kf * ‖x - y‖
  g_lip : ∀ x (y z : W), ‖gt x y - gt x z‖ ≤ Kg * ‖y - z‖
  b_meas : ∀ (i : Fin N) (x : V), Measurable fun θ => bt (gridPt T N i) θ x
  f_meas : ∀ (i : Fin N) (x : V), Measurable fun θ => ft (gridPt T N i) θ x
  g_meas : ∀ y : W, Measurable fun x => gt x y

end StatFactor

namespace HVecCand
open MVFBSDEJ APosteriori

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  (Θ : HVecCand D n m) {C : Coeffs ν n m d} {T : ℝ}
  {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
  {bt : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin n)}
  {ft : ℝ → TupleH ν n m d → V → EuclideanSpace ℝ (Fin m)}
  {gt : EuclideanSpace ℝ (Fin n) → W → EuclideanSpace ℝ (Fin m)}
  {S : Fin N → P2 (TupleH ν n m d) → V} {SN : P2 (EuclideanSpace ℝ (Fin n)) → W}
  {Kb Kf Kg : ℝ} (hS : StatFactor C T N S SN bt ft gt Kb Kf Kg) (s : Fin N → V) (sN : W)

/-! ### The coefficient differences at a statistic path -/

include hS in
/-- The drift differences at a statistic path:
`∑ₐ (b(tᵢ, Θᵢ, Law Θᵢ)_a − b̃(tᵢ, Θᵢ, sᵢ)_a)² ≤ (K_b ‖Sᵢ(Law Θᵢ) − sᵢ‖)²` at every point. -/
theorem sum_evalB_sub_statB_sq_le (i : Fin N) (ω : Ω) :
    ∑ a, (Θ.toTuple.evalB C T i a ω - bt (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) a) ^ 2
      ≤ (Kb * ‖S i (Θ.toTuple.lawFlow i) - s i‖) ^ 2 := by
  have e : ∑ a, (Θ.toTuple.evalB C T i a ω
        - bt (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) a) ^ 2
      = ‖bt (gridPt T N i) (Θ.toTuple.nodeState i ω) (S i (Θ.toTuple.lawFlow i))
          - bt (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, HVecTuple.evalB, hS.b_eq]
    rfl
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) (hS.b_lip _ _ _ _) 2

include hS in
/-- The driver differences at a statistic path:
`∑_c (f(tᵢ, Θᵢ, Law Θᵢ)_c − f̃(tᵢ, Θᵢ, sᵢ)_c)² ≤ (K_f ‖Sᵢ(Law Θᵢ) − sᵢ‖)²` at every point. -/
theorem sum_evalF_sub_statF_sq_le (i : Fin N) (ω : Ω) :
    ∑ c, (Θ.toTuple.evalF C T i c ω - ft (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) c) ^ 2
      ≤ (Kf * ‖S i (Θ.toTuple.lawFlow i) - s i‖) ^ 2 := by
  have e : ∑ c, (Θ.toTuple.evalF C T i c ω
        - ft (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) c) ^ 2
      = ‖ft (gridPt T N i) (Θ.toTuple.nodeState i ω) (S i (Θ.toTuple.lawFlow i))
          - ft (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, HVecTuple.evalF, hS.f_eq]
    rfl
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) (hS.f_lip _ _ _ _) 2

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
include hS in
/-- The terminal differences at a statistic:
`∑_c (g(X_N, Law X_N)_c − g̃(X_N, s_N)_c)² ≤ (K_g ‖S_N(Law X_N) − s_N‖)²` at every point. -/
theorem sum_evalG_sub_statG_sq_le (ω : Ω) :
    ∑ c, (Θ.toTuple.evalG C c ω - gt (Θ.toTuple.xAt (Fin.last N) ω) sN c) ^ 2
      ≤ (Kg * ‖SN Θ.toTuple.lawTerm - sN‖) ^ 2 := by
  have e : ∑ c, (Θ.toTuple.evalG C c ω - gt (Θ.toTuple.xAt (Fin.last N) ω) sN c) ^ 2
      = ‖gt (Θ.toTuple.xAt (Fin.last N) ω) (SN Θ.toTuple.lawTerm)
          - gt (Θ.toTuple.xAt (Fin.last N) ω) sN‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, HVecTuple.evalG, hS.g_eq]
    rfl
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) (hS.g_lip _ _ _) 2

/-- A coordinate of a family whose squares sum to at most `A²` is at most `|A|` in absolute
value. -/
theorem norm_le_abs_of_sum_sq_le {ι : Type*} [Fintype ι] {F : ι → ℝ} {A : ℝ}
    (h : ∑ a, F a ^ 2 ≤ A ^ 2) (a : ι) : ‖F a‖ ≤ |A| := by
  have h1 : F a ^ 2 ≤ ∑ a, F a ^ 2 :=
    Finset.single_le_sum (f := fun a => F a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp (h1.trans h)

/-! ### Square integrability and adaptedness at a statistic path -/

variable {Θ s sN}

omit [IsProbabilityMeasure μ] in
include hS in
theorem adapted_statB (i : Fin N) (a : Fin n) :
    StronglyMeasurable[D.ℱ i.castSucc]
      (fun ω => bt (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) a) :=
  (PiLp.continuous_apply 2 _ a).comp_stronglyMeasurable
    (HVecTuple.stronglyMeasurable_comp_nodeState (Θ := Θ.toTuple) (hS.b_meas i (s i)) i)

omit [IsProbabilityMeasure μ] in
include hS in
theorem adapted_statF (i : Fin N) (c : Fin m) :
    StronglyMeasurable[D.ℱ i.castSucc]
      (fun ω => ft (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) c) :=
  (PiLp.continuous_apply 2 _ c).comp_stronglyMeasurable
    (HVecTuple.stronglyMeasurable_comp_nodeState (Θ := Θ.toTuple) (hS.f_meas i (s i)) i)

omit [IsProbabilityMeasure μ] [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
include hS in
theorem adapted_statG (c : Fin m) :
    StronglyMeasurable[D.ℱ (Fin.last N)] (fun ω => gt (Θ.toTuple.xAt (Fin.last N) ω) sN c) :=
  (PiLp.continuous_apply 2 _ c).comp_stronglyMeasurable
    (Measurable.stronglyMeasurable
      ((hS.g_meas sN).comp (Θ.toTuple.stronglyMeasurable_xAt (Fin.last N)).measurable))

include hS in
/-- The drift at a statistic path is square integrable when the drift at the own law is. -/
theorem memLp_statB {i : Fin N} {a : Fin n} (hb : MemLp (Θ.toTuple.evalB C T i a) 2 μ) :
    MemLp (fun ω => bt (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) a) 2 μ :=
  HVecTuple.memLp_of_sub_bounded hb
    ((adapted_statB hS i a).mono (D.le_ambient _)).aestronglyMeasurable
    _ fun ω => norm_le_abs_of_sum_sq_le (F := fun a => Θ.toTuple.evalB C T i a ω
      - bt (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) a)
      (Θ.sum_evalB_sub_statB_sq_le hS s i ω) a

include hS in
/-- The driver at a statistic path is square integrable when the driver at the own law is. -/
theorem memLp_statF {i : Fin N} {c : Fin m} (hf : MemLp (Θ.toTuple.evalF C T i c) 2 μ) :
    MemLp (fun ω => ft (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) c) 2 μ :=
  HVecTuple.memLp_of_sub_bounded hf
    ((adapted_statF hS i c).mono (D.le_ambient _)).aestronglyMeasurable
    _ fun ω => norm_le_abs_of_sum_sq_le (F := fun c => Θ.toTuple.evalF C T i c ω
      - ft (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) c)
      (Θ.sum_evalF_sub_statF_sq_le hS s i ω) c

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
include hS in
/-- The terminal value at a statistic is square integrable when the terminal value at the law of
the terminal state is. -/
theorem memLp_statG {c : Fin m} (hg : MemLp (Θ.toTuple.evalG C c) 2 μ) :
    MemLp (fun ω => gt (Θ.toTuple.xAt (Fin.last N) ω) sN c) 2 μ :=
  HVecTuple.memLp_of_sub_bounded hg
    ((adapted_statG hS c).mono (D.le_ambient _)).aestronglyMeasurable
    _ fun ω => norm_le_abs_of_sum_sq_le (F := fun c => Θ.toTuple.evalG C c ω
      - gt (Θ.toTuple.xAt (Fin.last N) ω) sN c) (Θ.sum_evalG_sub_statG_sq_le hS sN ω) c

variable (Θ s sN)

include hS in
/-- The coefficient values at a statistic path: `b̃(tᵢ, Θᵢ, sᵢ)`, the forward integrand
`(σ, h)(tᵢ, Θᵢ, Law Θᵢ)`, `f̃(tᵢ, Θᵢ, sᵢ)` and `g̃(X_N, s_N)`, as coefficient values of a vector
tuple, when the coefficients read at the own laws are square integrable. -/
noncomputable def statAlongOfMemLp (hT : 0 ≤ T) (hJ : JointBorel T C)
    (hE : Θ.toTuple.EvalMemLp C T) (hg : ∀ c, MemLp (Θ.toTuple.evalG C c) 2 μ) :
    HVecCoeffData D n m where
  fwd a := ⟨fun i ω => bt (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) a,
    fun i => Θ.toTuple.evalS C T i a, fun _ => memLp_statB hS (hE.b _ a),
    fun i => adapted_statB hS i a, fun i => hE.s i a,
    fun i => HVecTuple.adapted_evalS hT hJ i a⟩
  bwd c := ⟨fun i ω => ft (gridPt T N i) (Θ.toTuple.nodeState i ω) (s i) c,
    fun ω => gt (Θ.toTuple.xAt (Fin.last N) ω) sN c, fun _ => memLp_statF hS (hE.f _ c),
    fun i => adapted_statF hS i c, memLp_statG hS (hg c), adapted_statG hS c⟩

include hS in
/-- The vector tuple with the state of the candidate and the coefficient values at the statistic
path. -/
noncomputable def statFollowerOfMemLp (hT : 0 ≤ T) (hJ : JointBorel T C)
    (hE : Θ.toTuple.EvalMemLp C T) (hg : ∀ c, MemLp (Θ.toTuple.evalG C c) 2 μ) :
    HVecTuple D n m :=
  (Θ.followerOfMemLp hT hJ hE hg).withCoeff (Θ.statAlongOfMemLp hS s sN hT hJ hE hg)

/-- The statistic plug-in estimator of the candidate is the estimator of the tuple with its state
and the coefficient values at the statistic path, with the initial residual energy `E|X₀ − ξ₀|²`. -/
theorem EpiStat_eq_EpiWith [NeZero N] (hT : 0 ≤ T) (hJ : JointBorel T C)
    (hE : Θ.toTuple.EvalMemLp C T) (hg : ∀ c, MemLp (Θ.toTuple.evalG C c) 2 μ)
    (ξ₀ : Fin n → Ω → ℝ) :
    Θ.EpiStat C T bt ft gt s sN ξ₀
      = (Θ.statFollowerOfMemLp hS s sN hT hJ hE hg).EpiWith
        (∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ) := by
  rw [HVecTuple.EpiWith_eq]
  rfl

/-! ### Corollary C.2 -/

include hS in
/-- **The statistic plug-in bound** (Corollary C.2): on a grid of horizon `N τ ≤ T`, for
jointly Borel coefficients reading the law at the nodes through statistics, by maps `b̃, f̃, g̃`
Lipschitz in the statistic with constants `K_b, K_f, K_g` and measurable in the state, a
candidate along which the coefficients read at its own laws are square integrable, every initial
datum `ξ₀` and every statistic path `s`,
`|√Eπ^plug(s) − √Eπ| ≤ (T² K_b² + T² K_f² + K_g²)^{1/2} ε_stat(s)`. -/
theorem abs_sqrt_EpiStat_sub_le [NeZero N] (hT : 0 ≤ T) (hJ : JointBorel T C)
    (hE : Θ.toTuple.EvalMemLp C T) (hg : ∀ c, MemLp (Θ.toTuple.evalG C c) 2 μ)
    (hNT : (N : ℝ) * D.τ ≤ T) (ξ₀ : Fin n → Ω → ℝ) :
    |Real.sqrt (Θ.EpiStat C T bt ft gt s sN ξ₀) - Real.sqrt (Θ.Epi C T ξ₀)|
      ≤ Real.sqrt (T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * Θ.statGap s sN S SN := by
  set ε := Θ.statGap s sN S SN with hε_def
  have hε : 0 ≤ ε := Θ.statGap_nonneg s sN
  have hsq : ∀ {K x : ℝ}, 0 ≤ x → x ≤ ε → (K * x) ^ 2 ≤ (|K| * ε) ^ 2 := by
    intro K x hx h
    rw [← sq_abs (K * x), abs_mul, abs_of_nonneg hx]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg K) hx)
      (mul_le_mul_of_nonneg_left h (abs_nonneg K)) 2
  have hr : 0 ≤ ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun a _ => integral_nonneg fun ω => sq_nonneg _
  have key := HVecTuple.abs_sqrt_EpiWith_withCoeff_sub_le_sqrt
    (Θ := Θ.followerOfMemLp hT hJ hE hg) (cd := Θ.statAlongOfMemLp hS s sN hT hJ hE hg) hr
    (mul_nonneg (abs_nonneg Kb) hε) le_rfl (mul_nonneg (abs_nonneg Kf) hε)
    (mul_nonneg (abs_nonneg Kg) hε)
    (fun j => by
      simp only [HGridTuple.norm_db_sq]
      exact sum_integral_sq_le
        (F := fun a ω => Θ.toTuple.evalB C T j a ω
          - bt (gridPt T N j) (Θ.toTuple.nodeState j ω) (s j) a)
        (fun a => (hE.b j a).sub (memLp_statB hS (hE.b j a))) fun ω =>
          (Θ.sum_evalB_sub_statB_sq_le hS s j ω).trans
            (hsq (norm_nonneg _) (Θ.norm_sub_le_statGap s sN j)))
    (fun j => by
      refine sum_integral_norm_sq_le
        (F := fun a ω => Θ.toTuple.evalS C T j a ω - Θ.toTuple.evalS C T j a ω)
        (fun a => (hE.s j a).sub (hE.s j a)) fun ω => ?_
      simp)
    (fun j => by
      simp only [HGridTuple.norm_df_sq]
      refine sum_integral_sq_le
        (F := fun c ω => ft (gridPt T N j) (Θ.toTuple.nodeState j ω) (s j) c
          - Θ.toTuple.evalF C T j c ω)
        (fun c => (memLp_statF hS (hE.f j c)).sub (hE.f j c)) fun ω => ?_
      refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ => ?_)
        ((Θ.sum_evalF_sub_statF_sq_le hS s j ω).trans
          (hsq (norm_nonneg _) (Θ.norm_sub_le_statGap s sN j)))
      ring)
    (by
      simp only [HGridTuple.norm_dg_sq]
      exact sum_integral_sq_le
        (F := fun c ω => Θ.toTuple.evalG C c ω - gt (Θ.toTuple.xAt (Fin.last N) ω) sN c)
        (fun c => (hg c).sub (memLp_statG hS (hg c))) fun ω =>
          (Θ.sum_evalG_sub_statG_sq_le hS sN ω).trans
            (hsq (norm_nonneg _) (Θ.norm_sub_le_statGap_last s sN)))
  rw [Θ.EpiStat_eq_EpiWith hS s sN hT hJ hE hg, Θ.Epi_eq_EpiWith_of_memLp hT hJ hE hg]
  refine key.trans ?_
  have hT' : 0 ≤ (N : ℝ) * D.τ := mul_nonneg (Nat.cast_nonneg _) D.τ_nonneg
  have hT2 : ((N : ℝ) * D.τ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hT' hNT 2
  have hb2 := mul_le_mul_of_nonneg_right hT2 (mul_nonneg (sq_nonneg Kb) (sq_nonneg ε))
  have hf2 := mul_le_mul_of_nonneg_right hT2 (mul_nonneg (sq_nonneg Kf) (sq_nonneg ε))
  have hR : Real.sqrt (T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * ε
      = Real.sqrt ((T ^ 2 * Kb ^ 2 + T ^ 2 * Kf ^ 2 + Kg ^ 2) * ε ^ 2) := by
    rw [Real.sqrt_mul' _ (sq_nonneg ε), Real.sqrt_sq hε]
  rw [hR]
  refine Real.sqrt_le_sqrt ?_
  simp only [mul_zero, add_zero, mul_pow, sq_abs]
  linarith

end HVecCand

end APosteriori.CoupledFBSDEJ
