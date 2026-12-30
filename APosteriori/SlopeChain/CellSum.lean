/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.SlopeChain.Candidate
import APosteriori.SlopeChain.Energy

/-!
# The oscillation of the integrand of the rotated chain over coarse cells

Let `Z_i = G(h_i, p_i(ζ_i))` along the rotated chain. The one-step drift inequality with constant
`K` gives, for `l ≤ m < N`,

`E (Z_m − Z_l)² ≤ Ψ_m − Ψ_l`,  `Ψ_i = E Z_i² − 2 z_* λ(h_i) + 2 z_* i K τ^{3/2}`,

so `Ψ` is nondecreasing. On a grid of `N = N₀ k` steps the differences telescope over the coarse
cells, and

`∑_{j < N₀} ∑_{l < k} τ E (Z_{jk+l} − Z_{jk})² ≤ (T / N₀) (2 z_*² + 2 z_* K T √τ)`.

## Main definitions

* `RotatedChain.integrand` — the variables `Z_i`.
* `RotatedChain.potential` — the numbers `Ψ_i`.

## Main statements

* `sum_cells_sub_le` — telescoping of a nondecreasing sequence over coarse cells.
* `RotatedChain.integral_sq_sub_le` — the increments of `Z` in terms of those of `Ψ`.
* `RotatedChain.cell_sum_le` — the sum over the coarse cells.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

universe u v w

namespace APosteriori.SlopeChain

open MVFBSDEJ LevyStochCalc LevyStochCalc.Driver APosteriori.CoupledFBSDEJ APosteriori.Slope
  MVFBSDEJ.WellPosedness.Enlarged

/-- The differences of a nondecreasing sequence from the start of the coarse cell sum to at most
`k` times its total increase. -/
theorem sum_cells_sub_le {Ψ : ℕ → ℝ} (hΨ : Monotone Ψ) (N₀ k : ℕ) :
    ∑ j ∈ Finset.range N₀, ∑ l ∈ Finset.range k, (Ψ (j * k + l) - Ψ (j * k))
      ≤ k * (Ψ (N₀ * k) - Ψ 0) := by
  have h : ∀ j ∈ Finset.range N₀, ∑ l ∈ Finset.range k, (Ψ (j * k + l) - Ψ (j * k))
      ≤ k * (Ψ ((j + 1) * k) - Ψ (j * k)) := fun j _ => by
    refine (Finset.sum_le_card_nsmul _ _ (Ψ ((j + 1) * k) - Ψ (j * k)) fun l hl => ?_).trans
      (by simp)
    refine sub_le_sub_right (hΨ ?_) _
    rw [add_mul, one_mul]
    exact Nat.add_le_add_left (Finset.mem_range.1 hl).le _
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => Ψ (j * k)), zero_mul]

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {S : SlopeCoeff T}
  {N : ℕ} {g : ℝ → ℝ} {B : ℝ}

namespace RotatedChain

variable {𝒮 : SlopeScheme S N g B} {D : LevyDriver.{u, v, w} P 1 (0 : Measure E)} {h𝒢₀ : 𝒢₀ ≤ mΩ}
  {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {hτ : 0 < T / N} {ξ₀ : Ω → ℝ}
  (Γ : RotatedChain 𝒮 D h𝒢₀ hind₀ hτ ξ₀)

/-- The integrand `Z_i = G(h_i, p_i(ζ_i))` of the chain, for `i < N`. -/
noncomputable def integrand (i : ℕ) (ω : Ω) : ℝ := 𝒮.obs i (Γ.ζ (Fin.ofNat (N + 1) i) ω)

theorem integrand_coe (i : Fin N) (ω : Ω) :
    Γ.integrand i ω = 𝒮.obs i (Γ.ζ i.castSucc ω) := by
  have e : Fin.ofNat (N + 1) (i : ℕ) = i.castSucc :=
    Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans (Nat.lt_succ_self N)))
  rw [integrand, e]

theorem integrand_mem {i : ℕ} (hi : i < N) (ω : Ω) :
    Γ.integrand i ω ∈ Icc (S.lam (timeLeft T N i)) S.zs :=
  ⟨𝒮.lam_le_obs (horizon_nonneg hτ) hi _, 𝒮.obs_le (horizon_nonneg hτ) hi _⟩

theorem integrand_nonneg {i : ℕ} (hi : i < N) (ω : Ω) : 0 ≤ Γ.integrand i ω :=
  𝒮.obs_nonneg (horizon_nonneg hτ) hi _

/-- The numbers `Ψ_i = E Z_i² − 2 z_* λ(h_i) + 2 z_* i K τ^{3/2}`. -/
noncomputable def potential (K : ℝ) (i : ℕ) : ℝ :=
  ∫ ω, Γ.integrand i ω ^ 2 ∂P - 2 * S.zs * S.lam (timeLeft T N i)
    + 2 * S.zs * (i * (K * (T / N * √(T / N))))

variable (hξ : MemLp ξ₀ 2 P)
  (hξm : StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ 0] ξ₀)
include hξ hξm

theorem memLp_integrand {i : ℕ} (hi : i < N) : MemLp (Γ.integrand i) 2 P :=
  (Γ.memLp_obs hξ hξm ⟨i, hi⟩).ae_eq
    (ae_of_all _ fun ω => (Γ.integrand_coe ⟨i, hi⟩ ω).symm)

theorem stronglyMeasurable_integrand (i : Fin N) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i.castSucc]
      (Γ.integrand i) := by
  rw [show Γ.integrand i = fun ω => 𝒮.obs i (Γ.ζ i.castSucc ω) from funext (Γ.integrand_coe i)]
  exact Γ.stronglyMeasurable_obs hξ hξm i

/-- The one-step drift inequality along the chain:
`E[Z_{j+1} | ℱ_j] ≥ Z_j − (λ(h_j) − λ(h_{j+1})) − K τ^{3/2}`. -/
theorem le_condExp_integrand {K : ℝ} (hK : 𝒮.DriftBound K) (j : Fin N) (hj : (j : ℕ) + 1 < N) :
    ∀ᵐ ω ∂P, Γ.integrand j ω - (S.lam (timeLeft T N j) - S.lam (timeLeft T N (j + 1)))
        - K * (T / N * √(T / N))
      ≤ (P[Γ.integrand (j + 1)
          | (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ j.castSucc]) ω := by
  have hT := horizon_nonneg hτ
  have e : Γ.integrand (j + 1) = fun ω => 𝒮.obs (j + 1) (Γ.ζ j.castSucc ω
      + 𝒮.vol j (Γ.ζ j.castSucc ω) * cellNoise₁ 𝒢₀ D h𝒢₀ hind₀ hτ j ω) := by
    funext ω
    refine (Γ.integrand_coe ⟨j + 1, hj⟩ ω).trans (congrArg (𝒮.obs (j + 1)) ?_)
    exact congrFun (Γ.ζ_succ j) ω
  have hi := (Γ.memLp_integrand hξ hξm hj).integrable one_le_two
  rw [e] at hi ⊢
  have hφ : Continuous fun q : ℝ × ℝ => 𝒮.obs (j + 1) (q.1 + 𝒮.vol j q.1 * q.2) :=
    (𝒮.continuous_obs hT hj).comp (continuous_fst.add
      (((𝒮.continuous_vol hT j.isLt).comp continuous_fst).mul continuous_snd))
  filter_upwards [Γ.condExp_comp hξ hξm j hφ.measurable hi] with ω h
  rw [h, Γ.integrand_coe j]
  refine (hK j hj (Γ.ζ j.castSucc ω)).trans (le_of_eq ?_)
  exact (𝒮.integral_vol_mul hT j.isLt (Γ.ζ j.castSucc ω)
    fun w => 𝒮.obs (j + 1) (Γ.ζ j.castSucc ω + w)).symm

/-- One step of the correlation of the integrand with its past. -/
theorem le_integral_mul_succ {K : ℝ} (hK0 : 0 ≤ K) (hK : 𝒮.DriftBound K) {l j : ℕ} (hl : l ≤ j)
    (hj : j + 1 < N) :
    ∫ ω, Γ.integrand l ω * Γ.integrand j ω ∂P
        - S.zs * (S.lam (timeLeft T N j) - S.lam (timeLeft T N (j + 1))
          + K * (T / N * √(T / N)))
      ≤ ∫ ω, Γ.integrand l ω * Γ.integrand (j + 1) ω ∂P := by
  have hT := horizon_nonneg hτ
  have hj' : j < N := (Nat.lt_succ_self j).trans hj
  have hl' : l < N := hl.trans_lt hj'
  set c := S.lam (timeLeft T N j) - S.lam (timeLeft T N (j + 1)) + K * (T / N * √(T / N))
    with hc
  have hc0 : 0 ≤ c := by
    have h1 := S.lam_mono _ (timeLeft_mem hT hj'.le) _ (timeLeft_mem hT hj.le) (by
      rw [timeLeft_succ]; linarith)
    have h2 : 0 ≤ K * (T / N * √(T / N)) := by positivity
    rw [hc]
    linarith
  have hA := Γ.memLp_integrand hξ hξm hl'
  have hAm := (Γ.stronglyMeasurable_integrand hξ hξm ⟨l, hl'⟩).mono
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).mono
      (show Fin.castSucc ⟨l, hl'⟩ ≤ Fin.castSucc ⟨j, hj'⟩ from hl))
  have hF := Γ.memLp_integrand hξ hξm hj
  rw [integral_mul_eq_integral_mul_condExp
    ((levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).le_ambient _) hA hAm hF]
  have i1 : Integrable (fun ω => Γ.integrand l ω * Γ.integrand j ω) P :=
    hA.integrable_mul (Γ.memLp_integrand hξ hξm hj')
  have h1 : ∫ ω, (Γ.integrand l ω * Γ.integrand j ω - S.zs * c) ∂P
      = ∫ ω, Γ.integrand l ω * Γ.integrand j ω ∂P - S.zs * c := by
    rw [integral_sub i1 (integrable_const _)]
    simp
  rw [← h1]
  refine integral_mono_ae (i1.sub (integrable_const _))
    (hA.integrable_mul (hF.condExp one_le_two)) ?_
  filter_upwards [Γ.le_condExp_integrand hξ hξm hK ⟨j, hj'⟩ hj] with ω h
  have h2 := mul_le_mul_of_nonneg_left h (Γ.integrand_nonneg hl' ω)
  have h3 := mul_le_mul_of_nonneg_right (Γ.integrand_mem hl' ω).2 hc0
  refine le_trans ?_ h2
  change Γ.integrand l ω * Γ.integrand j ω - S.zs * c ≤ _
  have h4 : Γ.integrand l ω * (Γ.integrand j ω - (S.lam (timeLeft T N j)
      - S.lam (timeLeft T N (j + 1))) - K * (T / N * √(T / N)))
      = Γ.integrand l ω * Γ.integrand j ω - Γ.integrand l ω * c := by
    rw [hc]; ring
  exact le_of_le_of_eq (by linarith) h4.symm

/-- `E Z_l Z_m ≥ E Z_l² − z_* (λ(h_l) − λ(h_m) + (m − l) K τ^{3/2})` for `l ≤ m`. -/
theorem le_integral_mul {K : ℝ} (hK0 : 0 ≤ K) (hK : 𝒮.DriftBound K) {l m : ℕ} (hl : l ≤ m)
    (hm : m < N) :
    ∫ ω, Γ.integrand l ω ^ 2 ∂P
        - S.zs * (S.lam (timeLeft T N l) - S.lam (timeLeft T N m)
          + (m - l) * (K * (T / N * √(T / N))))
      ≤ ∫ ω, Γ.integrand l ω * Γ.integrand m ω ∂P := by
  induction m, hl using Nat.le_induction with
  | base => simp [sq]
  | succ j hj ih =>
    have h1 := ih ((Nat.lt_succ_self j).trans hm)
    have h2 := Γ.le_integral_mul_succ hξ hξm hK0 hK hj hm
    refine le_trans (le_of_eq ?_) ((sub_le_sub_right h1 _).trans h2)
    push_cast
    ring

/-- **The increments of the integrand**: `E (Z_m − Z_l)² ≤ Ψ_m − Ψ_l` for `l ≤ m < N`. -/
theorem integral_sq_sub_le {K : ℝ} (hK0 : 0 ≤ K) (hK : 𝒮.DriftBound K) {l m : ℕ} (hl : l ≤ m)
    (hm : m < N) :
    ∫ ω, (Γ.integrand m ω - Γ.integrand l ω) ^ 2 ∂P ≤ Γ.potential K m - Γ.potential K l := by
  have hZl := Γ.memLp_integrand hξ hξm (hl.trans_lt hm)
  have hZm := Γ.memLp_integrand hξ hξm hm
  have i1 : Integrable (fun ω => Γ.integrand l ω * Γ.integrand m ω) P := hZl.integrable_mul hZm
  have e : ∀ ω, (Γ.integrand m ω - Γ.integrand l ω) ^ 2 = Γ.integrand m ω ^ 2
      + (Γ.integrand l ω ^ 2 - 2 * (Γ.integrand l ω * Γ.integrand m ω)) := fun ω => by ring
  have i2 : Integrable (fun ω => Γ.integrand l ω ^ 2
      - 2 * (Γ.integrand l ω * Γ.integrand m ω)) P := hZl.integrable_sq.sub (i1.const_mul 2)
  simp only [e]
  rw [integral_add hZm.integrable_sq i2, integral_sub hZl.integrable_sq (i1.const_mul 2),
    integral_const_mul]
  have h := Γ.le_integral_mul hξ hξm hK0 hK hl hm
  unfold potential
  linarith

/-- The total increase of `Ψ` is at most `2 z_*² + 2 z_* K T √τ`. -/
theorem potential_sub_le {K : ℝ} (hK0 : 0 ≤ K) {m : ℕ} (hm : m < N) :
    Γ.potential K m - Γ.potential K 0 ≤ 2 * S.zs ^ 2 + 2 * S.zs * (K * T * √(T / N)) := by
  have hT := horizon_nonneg hτ
  have h0 : 0 < N := (Nat.zero_le m).trans_lt hm
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have hl0 := S.lam_nonneg _ (timeLeft_mem hT (Nat.zero_le N))
  have hlm := S.lam_nonneg _ (timeLeft_mem hT hm.le)
  have hz : 0 ≤ S.zs := hl0.trans (S.lam_le_zs (timeLeft_mem hT (Nat.zero_le N)))
  have h1 : ∫ ω, Γ.integrand m ω ^ 2 ∂P ≤ S.zs ^ 2 := by
    refine (integral_mono (Γ.memLp_integrand hξ hξm hm).integrable_sq (integrable_const (S.zs ^ 2))
      fun ω => pow_le_pow_left₀ (Γ.integrand_nonneg hm ω) (Γ.integrand_mem hm ω).2 2).trans ?_
    simp
  have h2 : S.lam (timeLeft T N 0) ^ 2 ≤ ∫ ω, Γ.integrand 0 ω ^ 2 ∂P := by
    refine le_trans (by simp) (integral_mono (integrable_const (S.lam (timeLeft T N 0) ^ 2))
      (Γ.memLp_integrand hξ hξm h0).integrable_sq
      fun ω => pow_le_pow_left₀ hl0 (Γ.integrand_mem h0 ω).1 2)
  have h3 : (m : ℝ) * (K * (T / N * √(T / N))) ≤ K * T * √(T / N) := by
    have h4 : (m : ℝ) ≤ N := Nat.cast_le.2 hm.le
    calc _ ≤ (N : ℝ) * (K * (T / N * √(T / N))) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = K * (N * (T / N)) * √(T / N) := by ring
      _ = _ := by rw [mul_div_cancel₀ T hN]
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * S.zs)
  have h6 := mul_nonneg hz hlm
  unfold potential
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  nlinarith [sq_nonneg (S.zs - S.lam (timeLeft T N 0))]

/-- **The sum over the coarse cells**: on a grid of `N = N₀ k` steps
`∑_{j < N₀} ∑_{l < k} τ E (Z_{jk+l} − Z_{jk})² ≤ (T / N₀) (2 z_*² + 2 z_* K T √τ)`. -/
theorem cell_sum_le {K : ℝ} (hK0 : 0 ≤ K) (hK : 𝒮.DriftBound K) {N₀ k : ℕ} (hN : N = N₀ * k) :
    ∑ j ∈ Finset.range N₀, ∑ l ∈ Finset.range k,
        T / N * ∫ ω, (Γ.integrand (j * k + l) ω - Γ.integrand (j * k) ω) ^ 2 ∂P
      ≤ T / N₀ * (2 * S.zs ^ 2 + 2 * S.zs * (K * T * √(T / N))) := by
  have h0 : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hτ
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [hN, h] at h0
  set Ψ : ℕ → ℝ := fun i => Γ.potential K (min i (N - 1)) with hΨ
  have hlt : ∀ i, min i (N - 1) < N := fun i =>
    (min_le_right _ _).trans_lt (Nat.sub_lt h0 one_pos)
  have hmono : Monotone Ψ := fun a b hab => by
    have h := (integral_nonneg fun _ => sq_nonneg _).trans
      (Γ.integral_sq_sub_le hξ hξm hK0 hK (min_le_min_right (N - 1) hab) (hlt b))
    exact sub_nonneg.1 h
  have hterm : ∀ j ∈ Finset.range N₀, ∀ l ∈ Finset.range k,
      ∫ ω, (Γ.integrand (j * k + l) ω - Γ.integrand (j * k) ω) ^ 2 ∂P
        ≤ Ψ (j * k + l) - Ψ (j * k) := fun j hj l hl => by
    have h1 : j * k + l < N := by
      rw [hN]
      calc j * k + l < j * k + k := Nat.add_lt_add_left (Finset.mem_range.1 hl) _
        _ = (j + 1) * k := by ring
        _ ≤ N₀ * k := Nat.mul_le_mul_right k (Finset.mem_range.1 hj)
    have h2 := Γ.integral_sq_sub_le hξ hξm hK0 hK (Nat.le_add_right (j * k) l) h1
    simp only [hΨ]
    rwa [min_eq_left (Nat.le_sub_one_of_lt h1),
      min_eq_left (Nat.le_sub_one_of_lt ((Nat.le_add_right _ _).trans_lt h1))]
  have h1 := (Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hterm j hj)).trans
    (sum_cells_sub_le hmono N₀ k)
  have h2 : Ψ (N₀ * k) - Ψ 0 ≤ 2 * S.zs ^ 2 + 2 * S.zs * (K * T * √(T / N)) := by
    simp only [hΨ, Nat.zero_min]
    exact Γ.potential_sub_le hξ hξm hK0 (hlt _)
  have h3 := mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k))) hτ.le
  simp only [← Finset.mul_sum]
  refine h3.trans (le_of_eq ?_)
  have e : T / N * k = T / N₀ := by
    rw [hN, Nat.cast_mul, div_mul_eq_div_div, div_mul_cancel₀ _ hk]
  rw [← mul_assoc, e]

end RotatedChain

end APosteriori.SlopeChain
