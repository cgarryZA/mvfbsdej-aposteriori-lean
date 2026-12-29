/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.Chain.NodeIncrement
import APosteriori.HVecEnlTheorems
import APosteriori.HVecLipschitz
import APosteriori.HVecMonotone
import APosteriori.OneStep.LevyIncrement

/-!
# The node integrand in terms of the one-cell energies

For an exact solution `Θ` of the discrete scheme of law-dependent coefficients and a node `i`, put
`q = E‖(Z_i, U_i)‖²`. The Lipschitz condition gives `E|b_i|² + E‖(σ, h)_i‖² ≤ c (1 + q)`, with `c`
depending on `L`, the energies of `X_i, Y_i` and the origin values, and Assumption 2.5 along `Θ_i`
and `(X_i, Y_i, 0, 0)`, each at its own law, gives
`E⟪G (σ, h)_i, (Z_i, U_i)⟫ ≤ −β₁ E‖Gᵀ (Z_i, U_i)‖² + c' q^{1/2}`. With a field `v` for which
`E|Y_{i+1} − v(X_{i+1})|² = O(τ)`, the identities over one cell bound `q` for small `τ`.

## Main definitions

* `HVecTuple.dropZ` — the tuple `(X, Y, 0, 0)`.

## Main statements

* `exists_levy_constants_coercive` — the constants of the recursion with the regime.
* `node_integrand_close` — the real inequality closing the estimate.
* `HVecTuple.node_integrand_le` — the bound of `q`.
-/

open MeasureTheory WithLp MVFBSDEJ.Law MVFBSDEJ.WellPosedness MVFBSDEJ.WellPosedness.System
  MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec APosteriori.WellPosedness.System
  APosteriori.FrozenLaw APosteriori.OneStep

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### Constants -/

/-- **The constants of the recursion with the regime**: either `m ≤ n` and `β₁ > 0`, or the fields
are strongly monotone. -/
theorem exists_levy_constants_coercive {E : Type*} [MeasurableSpace E] {n m : ℕ} (ν : Measure E)
    (d : ℕ) {G : Matrix (Fin m) (Fin n) ℝ} {T L α β₁ β₂ : ℝ} (hc : Constants n m α β₁ β₂)
    (hG : G.rank = min m n) (hT : 0 ≤ T) :
    ∃ β γ a : ℝ, IsRegime ν d G L α β₁ β₂ β γ a ∧
      ∃ S : StepConst (4 * L ^ 2) L T β γ a, (m ≤ n ∧ 0 < β₁) ∨ 0 < S.κ := by
  by_cases hI : m ≤ n ∧ 0 < β₁
  · obtain ⟨β, γ, a, hR, ⟨S⟩⟩ := exists_levy_constants (L := L) ν d hc hG hT
    exact ⟨β, γ, a, hR, S, Or.inl hI⟩
  · have h1 := hc.β₁_nonneg
    have h2 := hc.β₂_nonneg
    set cG := (sMin G ^ 2)⁻¹ + 1 with hcGdef
    have hcG : 0 < cG := by positivity
    have h3 : n ≤ m ∧ 0 < α ∧ 0 < β₂ := by
      rcases lt_trichotomy m n with h | h | h
      · exact absurd ⟨h.le, hc.rank_lt h⟩ hI
      · have h0 : ¬ 0 < β₁ := fun h' => hI ⟨h.le, h'⟩
        rcases hc.dichotomy with h' | h'
        · exact absurd h' h0
        · exact ⟨h.ge, h'.2⟩
      · exact ⟨h.le, hc.rank_gt h⟩
    have hf : GCoerciveForward (GX G) cG := fun x =>
      (gCoerciveForward_of_rank hG h3.1 x).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have ha : 0 < α / cG := div_pos h3.2.1 hcG
    have hγ : 0 < β₂ / cG := div_pos h3.2.2 hcG
    obtain ⟨S⟩ := nonempty_stepConst (Λ := 4 * L ^ 2) (L := L) (T := T) (β := 0) (by positivity) hT
      ha.le (Or.inr ⟨hγ, ha⟩)
    refine ⟨0, β₂ / cG, α / cG, ⟨le_rfl, hγ.le, fun C h t μ =>
      mono_ptCoeffs_forward h h1 h2 hcG hf t μ, fun C h ρ x x' => ?_⟩, S,
      Or.inr (S.regime.elim (fun h => absurd h.2.1 (lt_irrefl _)) fun h => h.1)⟩
    have h4 := mul_le_mul_of_nonneg_left (hf (x - x')) ha.le
    rw [← mul_assoc, div_mul_cancel₀ _ hcG.ne'] at h4
    have h5 := h.mono_g x x' ρ ρ
    rw [real_inner_comm] at h5
    exact h4.trans h5

/-! ### The closing inequality -/

/-- `λ q ≤ c₀ + M (√t (1 + q) + √(1 + q))` with `M √t ≤ λ / 4` bounds `q`. -/
theorem le_of_mul_le_add_sqrt {lam c₀ M t q : ℝ} (hlam : 0 < lam) (hq : 0 ≤ q)
    (ht : M * √t ≤ lam / 4) (h : lam * q ≤ c₀ + M * (√t * (1 + q) + √(1 + q))) :
    q ≤ 2 * c₀ / lam + 1 + 2 * M ^ 2 / lam ^ 2 := by
  have h1 : M * √(1 + q) ≤ lam / 4 * (1 + q) + M ^ 2 / lam := by
    have h2 := Real.sq_sqrt (by linarith : 0 ≤ 1 + q)
    have h3 : lam / 4 * √(1 + q) ^ 2 + M ^ 2 / lam - M * √(1 + q)
        = lam / 4 * (√(1 + q) - 2 * M / lam) ^ 2 := by
      field_simp
      ring
    have h4 : 0 ≤ lam / 4 * (√(1 + q) - 2 * M / lam) ^ 2 := by positivity
    rw [h2] at h3
    linarith
  have h5 := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ 1 + q)
  have h6 : lam * q ≤ 2 * c₀ + lam + 2 * (M ^ 2 / lam) := by
    linarith [mul_add M (√t * (1 + q)) (√(1 + q)), mul_assoc M (√t) (1 + q)]
  have h7 : q ≤ (2 * c₀ + lam + 2 * (M ^ 2 / lam)) / lam := by
    rw [le_div_iff₀ hlam]; linarith
  refine h7.trans (le_of_eq ?_)
  field_simp

/-- **The closing inequality.** The inequalities of one cell with `b₂, s₂ ≤ c (1 + q)`, `s₀ ≤ c`,
`r ≤ R t` and a monotone combination `B ≤ −λ₁ q`, where `λ₁ > 0` or `κ > 0`, bound `q` for small
`t`, uniformly. -/
theorem node_integrand_close {g c R Cv κ lam₁ : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hκ : 0 ≤ κ) (hl : 0 ≤ lam₁) (hreg : 0 < lam₁ ∨ 0 < κ) :
    ∃ t₀ K : ℝ, 0 < t₀ ∧ 0 ≤ K ∧ ∀ t q b₂ s₂ s₀ r B eΔ w : ℝ, 0 < t → t ≤ t₀ → t ≤ 1 → 0 ≤ q →
      0 ≤ b₂ → b₂ ≤ c * (1 + q) → s₂ ≤ c * (1 + q) → s₀ ≤ c → r ≤ R * t →
      B ≤ -lam₁ * q → 0 ≤ eΔ → 0 ≤ w → eΔ = t ^ 2 * b₂ + t * s₂ → t * q ≤ w →
      w ≤ 2 * r + 2 * Cv ^ 2 * eΔ →
      κ * eΔ ≤ t * (g * √b₂ * √w) + g * √eΔ * √r + t * (B + g * √s₀ * √q) → q ≤ K := by
  set c₂ := 2 * R + 4 * Cv ^ 2 * c with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set M := g * (√c * √c₂ + √(2 * c) * √R + √c) with hM
  have hM0 : 0 ≤ M := by positivity
  -- the bound of the right-hand side
  have key : ∀ t q b₂ s₂ s₀ r B eΔ w : ℝ, 0 < t → t ≤ 1 → 0 ≤ q →
      0 ≤ b₂ → b₂ ≤ c * (1 + q) → s₂ ≤ c * (1 + q) → s₀ ≤ c → r ≤ R * t →
      B ≤ -lam₁ * q → 0 ≤ eΔ → 0 ≤ w → eΔ = t ^ 2 * b₂ + t * s₂ →
      w ≤ 2 * r + 2 * Cv ^ 2 * eΔ →
      κ * eΔ ≤ t * (g * √b₂ * √w) + g * √eΔ * √r + t * (B + g * √s₀ * √q) →
      κ * eΔ ≤ t * (M * (√t * (1 + q) + √(1 + q)) - lam₁ * q) := by
    intro t q b₂ s₂ s₀ r B eΔ w ht ht1 hq hb0 hb hs hs0 hr hB heΔ hw e hw' h
    set p := 1 + q with hp
    have hp1 : 1 ≤ p := by linarith
    have hp0 : 0 ≤ p := by linarith
    have he : eΔ ≤ 2 * c * (t * p) := by
      have h1 : t ^ 2 * b₂ ≤ t * (c * p) := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hb0 ht1).trans hb) ht.le
      have h2 := mul_le_mul_of_nonneg_left hs ht.le
      rw [e]; linarith
    have hwb : w ≤ c₂ * (t * p) := by
      have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * Cv ^ 2)
      have h2 : R * t ≤ R * (t * p) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le hp1) hR
      rw [hc₂]; linarith
    have hpp : √p * √p = p := Real.mul_self_sqrt hp0
    have htt : √t * √t = t := Real.mul_self_sqrt ht.le
    have hsp : √q ≤ √p := Real.sqrt_le_sqrt (by linarith)
    have a1 : √b₂ * √w ≤ √c * √c₂ * (√t * p) := by
      have h1 : √b₂ ≤ √c * √p := by
        rw [← Real.sqrt_mul hc]; exact Real.sqrt_le_sqrt hb
      have h2 : √w ≤ √c₂ * (√t * √p) := by
        rw [← Real.sqrt_mul ht.le, ← Real.sqrt_mul hc₂0]; exact Real.sqrt_le_sqrt hwb
      refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
      linear_combination √c * √c₂ * √t * hpp
    have a2 : √eΔ * √r ≤ t * (√(2 * c) * √R * √p) := by
      have h1 : √eΔ ≤ √(2 * c) * (√t * √p) := by
        rw [← Real.sqrt_mul ht.le, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt he
      have h2 : √r ≤ √R * √t := by
        rw [← Real.sqrt_mul hR]; exact Real.sqrt_le_sqrt hr
      refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
      linear_combination √(2 * c) * √p * √R * htt
    have a3 : √s₀ * √q ≤ √c * √p :=
      mul_le_mul (Real.sqrt_le_sqrt hs0) hsp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have b1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 hg) ht.le
    have b2 := mul_le_mul_of_nonneg_left a2 hg
    have b3 := mul_le_mul_of_nonneg_left (add_le_add hB (mul_le_mul_of_nonneg_left a3 hg)) ht.le
    have b4 : 0 ≤ t * (g * (√c * √c₂) * √p) := by positivity
    have b5 : 0 ≤ t * (g * (√(2 * c) * √R + √c) * (√t * p)) := by positivity
    have e1 : t * (M * (√t * p + √p) - lam₁ * q)
        = t * (g * (√c * √c₂ * (√t * p))) + g * (t * (√(2 * c) * √R * √p))
          + t * (-lam₁ * q + g * (√c * √p)) + t * (g * (√c * √c₂) * √p)
          + t * (g * (√(2 * c) * √R + √c) * (√t * p)) := by rw [hM]; ring
    rw [e1]
    refine h.trans ?_
    linarith [mul_assoc g (√b₂) (√w), mul_assoc g (√eΔ) (√r), mul_assoc g (√s₀) (√q),
      congrArg (t * ·) (mul_assoc g (√b₂) (√w)), congrArg (t * ·) (mul_assoc g (√s₀) (√q))]
  have hsmall : ∀ {lam M t : ℝ}, 0 < lam → 0 ≤ M → 0 < t → t ≤ (lam / (4 * (M + 1))) ^ 2 →
      M * √t ≤ lam / 4 := fun {lam M t} hlam hM ht h => by
    have h1 : √t ≤ lam / (4 * (M + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ lam / (4 * (M + 1)))]
      exact Real.sqrt_le_sqrt h
    calc M * √t ≤ (M + 1) * (lam / (4 * (M + 1))) := by gcongr; linarith
      _ = lam / 4 := by field_simp
  rcases hreg with hl' | hκ'
  · refine ⟨(lam₁ / (4 * (M + 1))) ^ 2, 2 * 0 / lam₁ + 1 + 2 * M ^ 2 / lam₁ ^ 2, by positivity,
      by positivity, ?_⟩
    intro t q b₂ s₂ s₀ r B eΔ w ht ht0 ht1 hq hb0 hb hs hs0 hr hB heΔ hw e hqw hw' h
    have h1 := (mul_nonneg hκ heΔ).trans
      (key t q b₂ s₂ s₀ r B eΔ w ht ht1 hq hb0 hb hs hs0 hr hB heΔ hw e hw' h)
    have h2 := nonneg_of_mul_nonneg_right h1 ht
    exact le_of_mul_le_add_sqrt hl' hq (hsmall hl' hM0 ht ht0) (by linarith)
  · set M' := 2 * Cv ^ 2 * M with hM'
    have hM'0 : 0 ≤ M' := by positivity
    refine ⟨(κ / (4 * (M' + 1))) ^ 2, 2 * (2 * R * κ) / κ + 1 + 2 * M' ^ 2 / κ ^ 2, by positivity,
      by positivity, ?_⟩
    intro t q b₂ s₂ s₀ r B eΔ w ht ht0 ht1 hq hb0 hb hs hs0 hr hB heΔ hw e hqw hw' h
    have h1 := key t q b₂ s₂ s₀ r B eΔ w ht ht1 hq hb0 hb hs hs0 hr hB heΔ hw e hw' h
    refine le_of_mul_le_add_sqrt hκ' hq (hsmall hκ' hM'0 ht ht0) ?_
    set Z := √t * (1 + q) + √(1 + q)
    have h2 : κ * (t * q) ≤ κ * (2 * (R * t)) + 2 * Cv ^ 2 * (t * (M * Z)) := by
      have h3 := mul_le_mul_of_nonneg_left (hqw.trans hw') hκ
      have h4 : κ * eΔ ≤ t * (M * Z) := h1.trans
        (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hl hq]) ht.le)
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * Cv ^ 2)
      have h6 := mul_le_mul_of_nonneg_left hr hκ
      nlinarith
    have h3 : t * (κ * q) ≤ t * (2 * R * κ + M' * Z) := by rw [hM']; linarith
    exact le_of_mul_le_mul_left h3 ht

/-! ### The coefficients along a node -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace HVecTuple

section DropZ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ}
  {D : HGridDrivers μ N H}

/-- The tuple `(X, Y, 0, 0)` of a tuple. -/
def dropZ (Θ : HVecTuple D n m) : HVecTuple D n m where
  fwd := Θ.fwd
  bwd c := { (HBackwardData.zero : HBackwardData D) with
    Y := (Θ.bwd c).Y
    memLp_Y := (Θ.bwd c).memLp_Y
    adapted_Y := (Θ.bwd c).adapted_Y }

variable {Θ Θ' : HVecTuple D n m} {Λ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The coefficient energies at a node through those of a second tuple. -/
theorem coeff_energy_le (h : Θ.LipschitzDiff Θ' Λ) (i : Fin N) :
    ∑ a, ‖(Θ.fwdTuple a).bv i‖ ^ 2
        ≤ 2 * (Λ * Θ.errNode Θ' i) + 2 * ∑ a, ‖(Θ'.fwdTuple a).bv i‖ ^ 2 ∧
      ∑ a, ∫ ω, ‖(Θ.fwd a).s i ω‖ ^ 2 ∂μ
        ≤ 2 * (Λ * Θ.errNode Θ' i) + 2 * ∑ a, ∫ ω, ‖(Θ'.fwd a).s i ω‖ ^ 2 ∂μ := by
  constructor
  · have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (show ‖(Θ.fwdTuple a).bv i‖ ^ 2
        ≤ 2 * ‖(Θ.fwdTuple a).db (Θ'.fwdTuple a) i‖ ^ 2 + 2 * ‖(Θ'.fwdTuple a).bv i‖ ^ 2 by
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_norm_sub_add ((Θ.fwdTuple a).bv i) ((Θ'.fwdTuple a).bv i)) 2
      change _ ≤ 2 * ‖(Θ.fwdTuple a).bv i - (Θ'.fwdTuple a).bv i‖ ^ 2 + _
      nlinarith [sq_nonneg (‖(Θ.fwdTuple a).bv i - (Θ'.fwdTuple a).bv i‖
        - ‖(Θ'.fwdTuple a).bv i‖)])
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith [h.b i]
  · have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (show ∫ ω, ‖(Θ.fwd a).s i ω‖ ^ 2 ∂μ
        ≤ 2 * (Θ.fwdTuple a).eδs (Θ'.fwdTuple a) i + 2 * ∫ ω, ‖(Θ'.fwd a).s i ω‖ ^ 2 ∂μ by
      have i1 := (integrable_norm_sq_of_memLp
        (((Θ.fwd a).memLp_s i).sub ((Θ'.fwd a).memLp_s i))).const_mul 2
      have i2 := (integrable_norm_sq_of_memLp ((Θ'.fwd a).memLp_s i)).const_mul 2
      have h3 := integral_mono (integrable_norm_sq_of_memLp ((Θ.fwd a).memLp_s i)) (i1.add i2)
        fun ω => (show ‖(Θ.fwd a).s i ω‖ ^ 2 ≤ 2 * ‖(Θ.fwd a).s i ω - (Θ'.fwd a).s i ω‖ ^ 2
            + 2 * ‖(Θ'.fwd a).s i ω‖ ^ 2 by
          have h2 := pow_le_pow_left₀ (norm_nonneg _)
            (norm_le_norm_sub_add ((Θ.fwd a).s i ω) ((Θ'.fwd a).s i ω)) 2
          nlinarith [sq_nonneg (‖(Θ.fwd a).s i ω - (Θ'.fwd a).s i ω‖ - ‖(Θ'.fwd a).s i ω‖)])
      refine h3.trans (le_of_eq ((integral_add i1 i2).trans ?_))
      rw [integral_const_mul, integral_const_mul]
      rfl)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith [h.s i]

end DropZ

section Levy

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N n m d : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {Θ : HVecTuple D n m} {G : Matrix (Fin m) (Fin n) ℝ} {C : Coeffs ν n m d}
  {T L α β₁ β₂ K₀ B : ℝ} {ℱ : Filtration ℝ mΩ}

/-- The coefficient energies at a node of a tuple of vanishing node state are the origin values. -/
theorem coeff_energy_zero_le {Θ' : HVecTuple D n m} (hf : Θ'.Follows C T) (i : Fin N)
    (h0 : ∀ ω, Θ'.nodeState i ω = 0)
    (hK : ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2
      + ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 + ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₀) :
    ∑ a, ‖(Θ'.fwdTuple a).bv i‖ ^ 2 ≤ K₀ ∧ ∑ a, ∫ ω, ‖(Θ'.fwd a).s i ω‖ ^ 2 ∂μ ≤ K₀ := by
  have hlaw : lawP2 μ (Θ'.nodeState i) = P2.dirac 0 := by
    rw [show Θ'.nodeState i = fun _ => 0 from funext h0, Existence.lawP2_const_zero]
  have p1 := sq_nonneg ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖
  have p2 := sq_nonneg ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖
  have p3 := sq_nonneg ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖
  have p4 := sq_nonneg ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖
  constructor
  · have h1 : ∀ a, ‖(Θ'.fwdTuple a).bv i‖ ^ 2 = C.b (gridPt T N i) 0 (P2.dirac 0) a ^ 2 :=
      fun a => by
        have h2 : ‖(Θ'.fwdTuple a).bv i‖ ^ 2 = ∫ ω, (Θ'.fwd a).b i ω ^ 2 ∂μ := norm_toLp_sq _
        rw [h2, hf.b]
        simp only [evalB, h0, hlaw, integral_const, probReal_univ, one_smul]
    simp only [h1]
    rw [← EuclideanSpace.real_norm_sq_eq]
    linarith
  · simp only [hf.s, evalS, h0, hlaw, integral_const, probReal_univ, one_smul]
    rw [← norm_sq_add_norm_sq_eq_sum]
    linarith

/-- **The inequalities of one cell** along an exact solution following `C`, with `q = E‖Z_i‖²`. -/
theorem node_quantities (hT : 0 < T) (hJ : JointBorel T C) (hD : D.LeFiltration ℱ T)
    (hN : NodeHyps ℱ μ T N G L α β₁ β₂ C) (hG : G.rank = min m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hs : Θ.IsScheme) (hf : Θ.Follows C T) (i : Fin N)
    (hK : ‖C.b (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 + ‖C.σ (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2
      + ‖C.h (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 + ‖C.f (gridPt T N i) 0 (P2.dirac 0)‖ ^ 2 ≤ K₀)
    (hX : ∑ a, ∫ ω, (Θ.fwd a).X i.castSucc ω ^ 2 ∂μ ≤ B)
    (hY : ∑ c, ∫ ω, (Θ.bwd c).Y i.castSucc ω ^ 2 ∂μ ≤ B)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {κ Cv : ℝ} (hCv : 0 ≤ Cv)
    (hvm : ∀ x x', κ * ‖x - x'‖ ^ 2 ≤ inner ℝ (GX G (x - x')) (v x - v x'))
    (hvl : ∀ x x', ‖v x - v x'‖ ≤ Cv * ‖x - x'‖) {lam₁ : ℝ}
    (hlam : lam₁ = 0 ∨ m ≤ n ∧ lam₁ = β₁ * sMin G ^ 2) :
    ∃ b₂ s₂ s₀ Bm eΔ w : ℝ, 0 ≤ b₂
      ∧ b₂ ≤ (20 * L ^ 2 * (2 * B + 1) + 2 * K₀) * (1 + ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ)
      ∧ s₂ ≤ (20 * L ^ 2 * (2 * B + 1) + 2 * K₀) * (1 + ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ)
      ∧ s₀ ≤ 20 * L ^ 2 * (2 * B + 1) + 2 * K₀
      ∧ Bm ≤ -lam₁ * ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ ∧ 0 ≤ eΔ ∧ 0 ≤ w
      ∧ eΔ = D.τ ^ 2 * b₂ + D.τ * s₂
      ∧ D.τ * ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ ≤ w
      ∧ w ≤ 2 * ∫ ω, ‖Θ.yAt i.succ ω - v (Θ.xAt i.succ ω)‖ ^ 2 ∂μ + 2 * Cv ^ 2 * eΔ
      ∧ κ * eΔ ≤ D.τ * (‖GX G‖ * √b₂ * √w)
        + ‖GX G‖ * √eΔ * √(∫ ω, ‖Θ.yAt i.succ ω - v (Θ.xAt i.succ ω)‖ ^ 2 ∂μ)
        + D.τ * (Bm + ‖GX G‖ * √s₀ * √(∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ)) := by
  set q := ∑ c, ∫ ω, ‖(Θ.bwd c).Z i ω‖ ^ 2 ∂μ with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  set Θ₀ := Θ.dropZ.following hT.le hJ hD hN.lipschitz hN.terminalLipschitz with hΘ₀
  have hf₀ : Θ₀.Follows C T := follows_following _ hT.le hJ hD hN.lipschitz hN.terminalLipschitz
  set O : HVecTuple D n m := ⟨fun _ => HForwardData.zero, fun _ => HBackwardData.zero⟩ with hO
  set Θ' := O.following hT.le hJ hD hN.lipschitz hN.terminalLipschitz with hΘ'
  have hf' : Θ'.Follows C T := follows_following _ hT.le hJ hD hN.lipschitz hN.terminalLipschitz
  have hns : ∀ ω, Θ'.nodeState i ω = 0 := fun ω => by
    have e : Θ'.zuAt i ω = 0 := by
      unfold zuAt
      exact map_zero (integrandCoordEquiv ν (Fin m) (Fin d)).symm
    rw [nodeState, e]
    rfl
  obtain ⟨o1, o2⟩ := coeff_energy_zero_le hf' i hns hK
  have hL20 : 0 ≤ L ^ 2 := sq_nonneg L
  have eX : Θ.eX Θ' i.castSucc ≤ B := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hX
    refine (HGridTuple.norm_dX_sq _ _ _).trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    change ((Θ.fwd a).X i.castSucc ω - 0) ^ 2 = _
    rw [sub_zero]
  have eX₀ : Θ₀.eX Θ' i.castSucc ≤ B := eX
  have eY : Θ.eY Θ' i.castSucc ≤ B := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hY
    refine (HGridTuple.norm_dY_sq _ _ _).trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    change ((Θ.bwd a).Y i.castSucc ω - 0) ^ 2 = _
    rw [sub_zero]
  have eY₀ : Θ₀.eY Θ' i.castSucc ≤ B := eY
  have eZ : Θ.eZU Θ' i = q := by
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ‖(Θ.bwd a).Z i ω - 0‖ ^ 2 = _
    rw [sub_zero]
  have eZ₀ : Θ₀.eZU Θ' i = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : ∀ ω, ‖(Θ₀.bwdTuple a).Z i ω - (Θ'.bwdTuple a).Z i ω‖ ^ 2 = 0 := fun ω => by
      change ‖(0 : WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) - 0‖ ^ 2 = 0
      simp
    unfold HGridTuple.eδZ
    simp only [h1, integral_zero]
  have eZ₁ : Θ.eZU Θ₀ i = q := by
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ‖(Θ.bwd a).Z i ω - 0‖ ^ 2 = _
    rw [sub_zero]
  have l1 := coeff_energy_le (lipschitzDiff_of_follows hT.le hD hN.lipschitz hN.terminalLipschitz
    hf hf') i
  have l0 := coeff_energy_le (lipschitzDiff_of_follows hT.le hD hN.lipschitz hN.terminalLipschitz
    hf₀ hf') i
  have hB0 : 0 ≤ B := (Θ.eX_nonneg Θ' _).trans eX
  have hK0 : 0 ≤ K₀ := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans o1
  have n1 : Θ.errNode Θ' i ≤ 2 * B + q := by unfold errNode; linarith
  have n0 : Θ₀.errNode Θ' i ≤ 2 * B := by unfold errNode; linarith
  have n1' := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ 20 * L ^ 2)
  have n0' := mul_le_mul_of_nonneg_left n0 (by positivity : 0 ≤ 20 * L ^ 2)
  have hle : 20 * L ^ 2 * (2 * B + q) + 2 * K₀ ≤ (20 * L ^ 2 * (2 * B + 1) + 2 * K₀) * (1 + q) := by
    nlinarith [mul_nonneg hL20 (mul_nonneg hB0 hq0), mul_nonneg hK0 hq0]
  obtain ⟨eΔ, w, h1, h2, h3, h4, h5, h6⟩ := node_increment (Θ₀ := Θ₀) (G := G) hs i
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hCv hvm hvl
  have hmono := (monotoneDiff_of_follows G hT.le hD hN.monotone hN.terminalMonotone hf hf₀).interior
    i
  refine ⟨_, _, _, _, eΔ, w, Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_, ?_, ?_, ?_, h1, h2, h3,
    h4, h5, h6⟩
  · linarith [l1.1]
  · linarith [l1.2]
  · linarith [l0.2]
  · refine hmono.trans ?_
    have g1 := mul_nonneg hβ₂ (Θ.eGX_nonneg Θ₀ G i.castSucc)
    have g2 : 0 ≤ Θ.eGtY Θ₀ G i.castSucc := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have g3 : 0 ≤ Θ.eGtZU Θ₀ G i := Finset.sum_nonneg fun a _ => HGridTuple.eδZ_nonneg _ _ i
    have g4 := mul_nonneg hβ₁ g2
    rcases hlam with h | ⟨hmn, h⟩
    · rw [h]
      linarith [mul_nonneg hβ₁ g3]
    · have g5 := Θ.eZU_le_of_rankA Θ₀ (rankA_of_rank G hG hmn) i
      have g6 : 0 < sMin G ^ 2 := pow_pos (sMin_pos G hG hn hm) 2
      rw [eZ₁, inv_mul_eq_div, le_div_iff₀ g6] at g5
      have g7 := mul_le_mul_of_nonneg_left g5 hβ₁
      rw [h]
      linarith

end Levy

end HVecTuple

end APosteriori.CoupledFBSDEJ
