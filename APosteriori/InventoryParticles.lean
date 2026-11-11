/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.EnlGridDrivers
import APosteriori.InventoryRiccatiDiscrete

/-!
# The particle system of the inventory benchmark

§6.2.4 of the a-posteriori paper, the paragraph *Control regret* and Proposition 6.2. The control
of the inventory benchmark is evaluated on `p` interacting particles with independent initial data
and driving noises. For `v ∈ ℝ^p` write `v̄ = p⁻¹ 𝟙ᵀ v`, `ṽ = v − v̄ 𝟙` and
`|v|²_p = p⁻¹ ∑ₐ |vᵃ|²`. Replacing `𝔼[Xᵢ]` and `𝔼[Yᵢ]` by the empirical means gives the particle
FBSDE in `ℝ^p`: the law-free system with

`b(x, y) = −κ x − ā x̄ 𝟙 − R⁻¹ y`, `σ = σ₀ I_p`, `h = h₀` on the mark of each particle,
`f(x, y) = −κ y − ā ȳ 𝟙 + Q x̃ + Q̄ x̄ 𝟙`, `g(x) = Q_T x̃ + Q̄_T x̄ 𝟙`.

The `p` independent Brownian motions are the coordinates of a `p`-dimensional Brownian motion, and
the `p` independent compensated Poisson random measures of intensity `ν` are the restrictions to
the sets `{a} × E` of one Poisson random measure on `Fin p × E` of intensity `count ⊗ ν`
(`particleMarks`). The forward integrand of the particle `a` is `(σ₀ eₐ, h₀ 𝟙_{{a} × E})`, so the
increment `ξᵢᵃ = σ₀ ΔWᵢᵃ + h₀ ΔÑᵢᵃ` moves only the coordinate `a`.

On the grid of step `τ` the control `u` drives the state `X₀`,
`X_{i+1} = Xᵢ + τ (−κ Xᵢ − ā X̄ᵢ 𝟙 + uᵢ) + ξᵢ`, with the left-endpoint cost

`J_{π,p}(u) = 𝔼[∑_{i<N} τ (Q |X̃ᵢ|²_p + Q̄ X̄ᵢ² + R |uᵢ|²_p) + Q_T |X̃_N|²_p + Q̄_T X̄_N²]`.

The discrete-optimal feedback is `u⋆ᵢ = −kᵢ X̃ᵢ − k̄ᵢ X̄ᵢ 𝟙` with `ℓ = 1 − κτ`, `ℓ̄ = 1 − (κ + ā)τ`,

`S_N = Q_T`, `Sᵢ = τ Q + ℓ² R S_{i+1} / (R + τ S_{i+1})`, `kᵢ = ℓ S_{i+1} / (R + τ S_{i+1})`,

and `S̄`, `k̄` the same with `κ + ā`, `Q̄`, `Q̄_T`. The regret is `ℛ_{π,p}(u) = J(u) − J(u⋆)`, the
Euler-FBSDE feedback `u^FB = −R⁻¹ Y^π` and the baseline `B_{π,p} = ℛ_{π,p}(u^FB)`.

## Main definitions

* `InvData` — the parameters `κ, ā, R, Q, Q̄, Q_T, Q̄_T, σ₀, h₀` of the benchmark.
* `particleMarks` — the mark intensity `count ⊗ ν` on `Fin p × E`.
* `empMean`, `empCentre`, `pNormSq`, `pInner` — `v̄`, `ṽ`, `|v|²_p` and `p⁻¹ ∑ₐ vᵃ wᵃ`.
* `ctrlRic`, `ctrlGain` — the recursion `S` and the gain `k`.
* `particleCoeffs` — the coefficients of the particle FBSDE.
* `particleIntegrand`, `particleNoise` — the forward integrand and the increment `ξᵢ`.
* `ctrlState`, `ctrlCost`, `costJ`, `costJENN` — the controlled state, the cost along a path and
  the functional `J_{π,p}`, real valued and valued in `[0, ∞]`.
* `optState`, `optCtrl`, `regret`, `valueCtrl`, `baseline` — `u⋆` with its state, `ℛ_{π,p}`,
  the feedback `−R⁻¹ Y` and `B_{π,p}`.
* `InvData.wMax`, `InvData.gainGap`, `InvData.cInv` — `w_max`, `Δ_k` and `C_inv`.
* `particleEpi`, `particleDpi` — the estimator `Eπ,p` and the discrete error `Dπ,p`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp APosteriori.OneStep MVFBSDEJ.Law
    APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
open scoped ENNReal

namespace APosteriori
open MVFBSDEJ APosteriori APosteriori.CoupledFBSDEJ

/-! ### The parameters -/

/-- The parameters of the inventory benchmark of §6.2.4: the mean reversion `κ`, the crowding
coefficient `ā`, the control cost `R`, the running costs `Q, Q̄`, the terminal costs `Q_T, Q̄_T`,
the diffusion coefficient `σ₀` and the jump size `h₀`. -/
structure InvData where
  /-- The mean reversion `κ`. -/
  κ : ℝ
  /-- The crowding coefficient `ā`. -/
  abar : ℝ
  /-- The control cost `R`. -/
  R : ℝ
  /-- The running cost `Q` of the centred state. -/
  Q : ℝ
  /-- The running cost `Q̄` of the mean. -/
  Qbar : ℝ
  /-- The terminal cost `Q_T` of the centred state. -/
  QT : ℝ
  /-- The terminal cost `Q̄_T` of the mean. -/
  QbarT : ℝ
  /-- The diffusion coefficient `σ₀`. -/
  σ₀ : ℝ
  /-- The jump size `h₀`. -/
  h₀ : ℝ

/-- The reported parameters of §6.2.4: `κ = 0.5`, `ā = 0.3`, `R = Q = 1`, `Q̄ = 0.8`,
`Q_T = 0.9`, `Q̄_T = 0.7`, `σ₀ = 0.4`, `h₀ = 0.3`. -/
noncomputable def InvData.reported : InvData :=
  ⟨1 / 2, 3 / 10, 1, 1, 4 / 5, 9 / 10, 7 / 10, 2 / 5, 3 / 10⟩

/-! ### Empirical means on `ℝ^p` -/

section Empirical

variable {p : ℕ}

/-- The empirical mean `v̄ = p⁻¹ ∑ₐ vᵃ` of `v ∈ ℝ^p`. -/
noncomputable def empMean (v : Fin p → ℝ) : ℝ := (p : ℝ)⁻¹ * ∑ a, v a

/-- The centred vector `ṽ = v − v̄ 𝟙`. -/
noncomputable def empCentre (v : Fin p → ℝ) : Fin p → ℝ := fun a => v a - empMean v

/-- The normalised inner product `p⁻¹ ∑ₐ vᵃ wᵃ` on `ℝ^p`. -/
noncomputable def pInner (v w : Fin p → ℝ) : ℝ := (p : ℝ)⁻¹ * ∑ a, v a * w a

/-- The normalised squared norm `|v|²_p = p⁻¹ ∑ₐ |vᵃ|²`. -/
noncomputable def pNormSq (v : Fin p → ℝ) : ℝ := (p : ℝ)⁻¹ * ∑ a, v a ^ 2

theorem pNormSq_eq_pInner (v : Fin p → ℝ) : pNormSq v = pInner v v := by
  simp only [pNormSq, pInner, sq]

theorem pNormSq_nonneg (v : Fin p → ℝ) : 0 ≤ pNormSq v := by
  unfold pNormSq
  positivity

theorem pInner_comm (v w : Fin p → ℝ) : pInner v w = pInner w v := by
  simp only [pInner, mul_comm (v _)]

theorem pInner_add_left (u v w : Fin p → ℝ) : pInner (u + v) w = pInner u w + pInner v w := by
  simp only [pInner, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem pInner_sub_left (u v w : Fin p → ℝ) : pInner (u - v) w = pInner u w - pInner v w := by
  simp only [pInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem pInner_smul_left (r : ℝ) (v w : Fin p → ℝ) : pInner (r • v) w = r * pInner v w := by
  simp only [pInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem pInner_add_right (u v w : Fin p → ℝ) : pInner u (v + w) = pInner u v + pInner u w := by
  rw [pInner_comm, pInner_add_left, pInner_comm v, pInner_comm w]

theorem pInner_smul_right (r : ℝ) (v w : Fin p → ℝ) : pInner v (r • w) = r * pInner v w := by
  rw [pInner_comm, pInner_smul_left, pInner_comm]

theorem pInner_const_right (v : Fin p → ℝ) (r : ℝ) :
    pInner v (fun _ => r) = r * empMean v := by
  simp only [pInner, empMean, ← Finset.sum_mul]
  ring

theorem empMean_add (v w : Fin p → ℝ) : empMean (v + w) = empMean v + empMean w := by
  simp only [empMean, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem empMean_sub (v w : Fin p → ℝ) : empMean (v - w) = empMean v - empMean w := by
  simp only [empMean, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

theorem empMean_smul (r : ℝ) (v : Fin p → ℝ) : empMean (r • v) = r * empMean v := by
  simp only [empMean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

variable [NeZero p]

theorem natCast_ne_zero_of_neZero : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)

/-- The mean of a constant vector is the constant. -/
theorem empMean_const (r : ℝ) : empMean (fun _ : Fin p => r) = r := by
  simp only [empMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [natCast_ne_zero_of_neZero (p := p)]

/-- The centred vector has mean zero. -/
theorem empMean_empCentre (v : Fin p → ℝ) : empMean (empCentre v) = 0 := by
  have h : empCentre v = v - fun _ => empMean v := rfl
  rw [h, empMean_sub, empMean_const, sub_self]

theorem pInner_empCentre_const (v : Fin p → ℝ) (r : ℝ) :
    pInner (empCentre v) (fun _ => r) = 0 := by
  rw [pInner_const_right, empMean_empCentre, mul_zero]

/-- The orthogonal split `|v|²_p = |ṽ|²_p + v̄²`. -/
theorem pNormSq_eq_centre_add (v : Fin p → ℝ) :
    pNormSq v = pNormSq (empCentre v) + empMean v ^ 2 := by
  have hv : v = empCentre v + fun _ => empMean v := by
    funext a
    simp [empCentre]
  have h1 : pInner (fun _ : Fin p => empMean v) (fun _ => empMean v) = empMean v ^ 2 := by
    rw [pInner_const_right, empMean_const, sq]
  conv_lhs => rw [hv]
  rw [pNormSq_eq_pInner, pNormSq_eq_pInner, pInner_add_left, pInner_add_right,
    pInner_add_right, pInner_empCentre_const, pInner_comm (fun _ => empMean v),
    pInner_empCentre_const, h1]
  ring

/-- `pNormSq v = 0` forces `v = 0`. -/
theorem eq_zero_of_pNormSq_eq_zero {v : Fin p → ℝ} (h : pNormSq v = 0) : v = 0 := by
  have hp : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (NeZero.ne p)))
  have hs : ∑ a, v a ^ 2 = 0 := by
    unfold pNormSq at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hp.ne'
    · exact h
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (v a))).mp hs a
    (Finset.mem_univ a)
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this

end Empirical

/-! ### The recursion of the control problem -/

section Riccati

variable {N : ℕ}

/-- The backward recursion `S_N = q_T`, `Sᵢ = τ q + (1 − kτ)² R S_{i+1} / (R + τ S_{i+1})` of the
discrete control problem. -/
noncomputable def ctrlRic (k R q qT τ : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  Fin.reverseInduction qT fun _ s => τ * q + (1 - k * τ) ^ 2 * R * s / (R + τ * s)

/-- The feedback gain `kᵢ = (1 − kτ) S_{i+1} / (R + τ S_{i+1})`. -/
noncomputable def ctrlGain (k R q qT τ : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (1 - k * τ) * ctrlRic k R q qT τ N i.succ / (R + τ * ctrlRic k R q qT τ N i.succ)

variable {k R q qT τ : ℝ}

theorem ctrlRic_last : ctrlRic k R q qT τ N (Fin.last N) = qT :=
  Fin.reverseInduction_last

theorem ctrlRic_castSucc (i : Fin N) :
    ctrlRic k R q qT τ N i.castSucc = τ * q + (1 - k * τ) ^ 2 * R * ctrlRic k R q qT τ N i.succ
      / (R + τ * ctrlRic k R q qT τ N i.succ) :=
  Fin.reverseInduction_castSucc i

/-- The iterates of `S` are nonnegative for `R > 0`, `q, q_T ≥ 0` and `τ ≥ 0`. -/
theorem ctrlRic_nonneg (hR : 0 < R) (hq : 0 ≤ q) (hqT : 0 ≤ qT) (hτ : 0 ≤ τ)
    (i : Fin (N + 1)) : 0 ≤ ctrlRic k R q qT τ N i := by
  induction i using Fin.reverseInduction with
  | last => rw [ctrlRic_last]; exact hqT
  | cast i ih =>
    rw [ctrlRic_castSucc]
    have : 0 < R + τ * ctrlRic k R q qT τ N i.succ := by positivity
    positivity

/-- The weights `R + τ S_i` are positive for `R > 0`, `q, q_T ≥ 0` and `τ ≥ 0`. -/
theorem ctrlRic_weight_pos (hR : 0 < R) (hq : 0 ≤ q) (hqT : 0 ≤ qT) (hτ : 0 ≤ τ)
    (i : Fin (N + 1)) : 0 < R + τ * ctrlRic k R q qT τ N i := by
  have := ctrlRic_nonneg (k := k) (N := N) hR hq hqT hτ i
  positivity

end Riccati

namespace InvData

variable (c : InvData) (τ : ℝ) (N : ℕ)

/-- The recursion `S` of the centred part: `ctrlRic κ R Q Q_T`. -/
noncomputable def S : Fin (N + 1) → ℝ := ctrlRic c.κ c.R c.Q c.QT τ N

/-- The recursion `S̄` of the mean part: `ctrlRic (κ + ā) R Q̄ Q̄_T`. -/
noncomputable def Sbar : Fin (N + 1) → ℝ := ctrlRic (c.κ + c.abar) c.R c.Qbar c.QbarT τ N

/-- The gain `kᵢ` of the centred part. -/
noncomputable def gain : Fin N → ℝ := ctrlGain c.κ c.R c.Q c.QT τ N

/-- The gain `k̄ᵢ` of the mean part. -/
noncomputable def gainBar : Fin N → ℝ := ctrlGain (c.κ + c.abar) c.R c.Qbar c.QbarT τ N

/-- The Euler-FBSDE recursion `P` (§6.2.4): `invRic κ R Q Q_T`. -/
noncomputable def Pr : Fin (N + 1) → ℝ := invRic c.κ c.R c.Q c.QT τ N

/-- The Euler-FBSDE recursion `Π` (§6.2.4): `invRic (κ + ā) R Q̄ Q̄_T`. -/
noncomputable def Pb : Fin (N + 1) → ℝ := invRic (c.κ + c.abar) c.R c.Qbar c.QbarT τ N

/-- The matrix `𝖯ᵢ = Pᵢ I + (Πᵢ − Pᵢ) 𝟙𝟙ᵀ / p` of the Euler solution, entrywise. -/
noncomputable def Pmat (p : ℕ) (k : Fin (N + 1)) (a b : Fin p) : ℝ :=
  (if a = b then c.Pr τ N k else 0) + (c.Pb τ N k - c.Pr τ N k) / p

variable [NeZero N]

/-- `w_max = maxᵢ max {R + τ S_{i+1}, R + τ S̄_{i+1}}`, over the steps `i < N`. -/
noncomputable def wMax : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N =>
    max (c.R + τ * c.S τ N i.succ) (c.R + τ * c.Sbar τ N i.succ)

/-- `Δ_k = maxᵢ max {|kᵢ − Pᵢ / R|, |k̄ᵢ − Πᵢ / R|}`, over the steps `i < N`. -/
noncomputable def gainGap : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N =>
    max |c.gain τ N i - c.Pr τ N i.castSucc / c.R| |c.gainBar τ N i - c.Pb τ N i.castSucc / c.R|

/-- `C_inv = 10 T w_max (1 + T Δ_k)² / R²` on the horizon `T`. -/
noncomputable def cInv (T : ℝ) : ℝ :=
  10 * T * c.wMax τ N / c.R ^ 2 * (1 + T * c.gainGap τ N) ^ 2

end InvData

/-! ### The particle coefficients -/

section Coefficients

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) (p : ℕ)

/-- The mark intensity `count ⊗ ν` on `Fin p × E`: its restrictions to the sets `{a} × E` are
the jump intensities `ν` of the `p` particles. -/
noncomputable def particleMarks : Measure (Fin p × E) :=
  (Measure.count : Measure (Fin p)).prod ν

instance [SigmaFinite ν] : SigmaFinite (particleMarks ν p) := by
  unfold particleMarks
  infer_instance

instance [IsFiniteMeasure ν] : IsFiniteMeasure (particleMarks ν p) := by
  unfold particleMarks
  infer_instance

/-- The mark set `{a} × E` of the particle `a` has mass `ν(E)`. -/
theorem particleMarks_singleton_prod [SigmaFinite ν] (a : Fin p) :
    particleMarks ν p ({a} ×ˢ Set.univ) = ν Set.univ := by
  unfold particleMarks
  rw [Measure.prod_prod]
  simp

/-- The diffusion matrix `σ₀ I_p`. -/
noncomputable def particleSigma (σ₀ : ℝ) : EuclideanSpace ℝ (Fin p × Fin p) :=
  toLp 2 fun ab => if ab.1 = ab.2 then σ₀ else 0

variable [IsFiniteMeasure ν]

/-- The indicator `𝟙_{{a} × E}` of the mark set of the particle `a`, in `L²(count ⊗ ν)`. -/
noncomputable def particleInd (a : Fin p) : Lp ℝ 2 (particleMarks ν p) :=
  indicatorConstLp 2 ((measurableSet_singleton a).prod MeasurableSet.univ) (measure_ne_top _ _)
    (1 : ℝ)

/-- The jump coefficient `(a, e) ↦ h₀ eₐ`: a jump of the particle `a` moves the coordinate `a` by
`h₀`. -/
noncomputable def particleJump (h₀ : ℝ) : Lp (EuclideanSpace ℝ (Fin p)) 2 (particleMarks ν p) :=
  ∑ a, lpSingle (particleMarks ν p) a (h₀ • particleInd ν p a)

/-- **The coefficients of the particle FBSDE** of §6.2.4: on `H = ℝ^p × ℝ^p × ℝ^{p×p} ×
L²(count ⊗ ν; ℝ^p)`, ignoring the law, `b(x, y) = −κ x − ā x̄ 𝟙 − R⁻¹ y`, `σ = σ₀ I_p`,
`h(a, e) = h₀ eₐ`, `f(x, y) = −κ y − ā ȳ 𝟙 + Q x̃ + Q̄ x̄ 𝟙` and `g(x) = Q_T x̃ + Q̄_T x̄ 𝟙`. -/
noncomputable def particleCoeffs (c : InvData) : Coeffs (particleMarks ν p) p p p where
  b _ θ _ := toLp 2 fun a => -(c.κ * θ.1 a) - c.abar * empMean (fun b => θ.1 b) - c.R⁻¹ * θ.2.1 a
  σ _ _ _ := particleSigma p c.σ₀
  h _ _ _ := particleJump ν p c.h₀
  f _ θ _ := toLp 2 fun a => -(c.κ * θ.2.1 a) - c.abar * empMean (fun b => θ.2.1 b)
    + c.Q * (θ.1 a - empMean (fun b => θ.1 b)) + c.Qbar * empMean (fun b => θ.1 b)
  g x _ := toLp 2 fun a => c.QT * (x a - empMean (fun b => x b)) + c.QbarT * empMean (fun b => x b)

/-- The forward integrand `(σ₀ eₐ, h₀ 𝟙_{{a} × E}) ∈ ℝ^p ⊕₂ L²(count ⊗ ν)` of the particle `a`:
the row `a` of `σ₀ I_p` and the coordinate `a` of the jump coefficient. -/
noncomputable def particleIntegrand (c : InvData) (a : Fin p) :
    LevyL2Integrand p (particleMarks ν p) :=
  integrandCoordEquiv (particleMarks ν p) (Fin p) (Fin p)
    (toLp 2 (particleSigma p c.σ₀, particleJump ν p c.h₀)) a

variable {ν p}

/-- The Brownian part of the forward integrand of the particle `a` is `σ₀ eₐ`. -/
theorem particleIntegrand_fst (c : InvData) (a b : Fin p) :
    (particleIntegrand ν p c a).fst b = if a = b then c.σ₀ else 0 := by
  simp only [particleIntegrand, integrandCoordEquiv_apply, toLp_fst, rowsEquiv_apply,
    particleSigma]

/-- The jump part of the forward integrand of the particle `a` is `h₀ 𝟙_{{a} × E}`. -/
theorem particleIntegrand_snd (c : InvData) (a : Fin p) :
    (particleIntegrand ν p c a).snd = c.h₀ • particleInd ν p a := by
  simp only [particleIntegrand, integrandCoordEquiv_apply, toLp_snd, particleJump, map_sum,
    lpCoord_lpSingle]
  rw [Finset.sum_pi_single]
  simp

end Coefficients

/-! ### The controlled particle system on the grid -/

section Control

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {N p : ℕ}
  (G : HGridDrivers P N (LevyL2Integrand p (particleMarks ν p))) (c : InvData)

/-- The increment `ξᵢᵃ = σ₀ ΔWᵢᵃ + h₀ ΔÑᵢᵃ` of the particle `a` over the step `i`: the increment
of the forward integrand of the particle `a`. -/
noncomputable def particleNoise (i : Fin N) (ω : Ω) (a : Fin p) : ℝ :=
  (G.step i).incrFun
    (toLpMeas (G.ℱ i.castSucc) (memLp_const (particleIntegrand ν p c a)) stronglyMeasurable_const)
    ω

/-- **The controlled particle state**: `X₀ = ξ₀` and
`X_{i+1} = Xᵢ + τ (−κ Xᵢ − ā X̄ᵢ 𝟙 + uᵢ) + ξᵢ`, for a control `u` with `uᵢ(ω) ∈ ℝ^p`. -/
noncomputable def ctrlState (X₀ : Fin p → Ω → ℝ) (u : Fin N → Ω → Fin p → ℝ) :
    Fin (N + 1) → Ω → Fin p → ℝ :=
  Fin.induction (fun ω a => X₀ a ω) fun i Xi ω a =>
    Xi ω a + G.τ * (-(c.κ * Xi ω a) - c.abar * empMean (Xi ω) + u i ω a)
      + particleNoise G c i ω a

/-- The cost along a path of the state `X` and the control `u`:
`∑_{i<N} τ (Q |X̃ᵢ|²_p + Q̄ X̄ᵢ² + R |uᵢ|²_p) + Q_T |X̃_N|²_p + Q̄_T X̄_N²`. -/
noncomputable def ctrlCost (X : Fin (N + 1) → Ω → Fin p → ℝ) (u : Fin N → Ω → Fin p → ℝ)
    (ω : Ω) : ℝ :=
  ∑ i : Fin N, G.τ * (c.Q * pNormSq (empCentre (X i.castSucc ω))
      + c.Qbar * empMean (X i.castSucc ω) ^ 2 + c.R * pNormSq (u i ω))
    + c.QT * pNormSq (empCentre (X (Fin.last N) ω)) + c.QbarT * empMean (X (Fin.last N) ω) ^ 2

/-- **The left-endpoint discretisation of the control objective**, `J_{π,p}(u)`: the
expectation of the cost along the state of `u` started at `X₀` (a Bochner integral). -/
noncomputable def costJ (X₀ : Fin p → Ω → ℝ) (u : Fin N → Ω → Fin p → ℝ) : ℝ :=
  ∫ ω, ctrlCost G c (ctrlState G c X₀ u) u ω ∂P

/-- The control objective `J_{π,p}(u) ∈ [0, ∞]` as the expectation of the nonnegative part of the
cost, a lower Lebesgue integral. -/
noncomputable def costJENN (X₀ : Fin p → Ω → ℝ) (u : Fin N → Ω → Fin p → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (ctrlCost G c (ctrlState G c X₀ u) u ω) ∂P

/-- The state of the discrete-optimal feedback: `X⋆₀ = ξ₀` and
`X⋆_{i+1} = X⋆ᵢ + τ (−κ X⋆ᵢ − ā X̄⋆ᵢ 𝟙 − kᵢ X̃⋆ᵢ − k̄ᵢ X̄⋆ᵢ 𝟙) + ξᵢ`. -/
noncomputable def optState (X₀ : Fin p → Ω → ℝ) : Fin (N + 1) → Ω → Fin p → ℝ :=
  Fin.induction (fun ω a => X₀ a ω) fun i Xi ω a =>
    Xi ω a + G.τ * (-(c.κ * Xi ω a) - c.abar * empMean (Xi ω)
      + (-(c.gain G.τ N i * (Xi ω a - empMean (Xi ω))) - c.gainBar G.τ N i * empMean (Xi ω)))
      + particleNoise G c i ω a

/-- **The discrete-optimal feedback** `u⋆ᵢ = −kᵢ X̃⋆ᵢ − k̄ᵢ X̄⋆ᵢ 𝟙` along its own state. -/
noncomputable def optCtrl (X₀ : Fin p → Ω → ℝ) : Fin N → Ω → Fin p → ℝ := fun i ω a =>
  -(c.gain G.τ N i * (optState G c X₀ i.castSucc ω a - empMean (optState G c X₀ i.castSucc ω)))
    - c.gainBar G.τ N i * empMean (optState G c X₀ i.castSucc ω)

/-- **The control regret** `ℛ_{π,p}(u) = J_{π,p}(u) − J_{π,p}(u⋆)`. -/
noncomputable def regret (X₀ : Fin p → Ω → ℝ) (u : Fin N → Ω → Fin p → ℝ) : ℝ :=
  costJ G c X₀ u - costJ G c X₀ (optCtrl G c X₀)

/-- The closed-loop feedback `uᵢ = −R⁻¹ Yᵢ` of a backward state `Y`. -/
noncomputable def valueCtrl (Y : Fin p → Fin (N + 1) → Ω → ℝ) : Fin N → Ω → Fin p → ℝ :=
  fun i ω a => -(c.R⁻¹ * Y a i.castSucc ω)

/-- **The Euler-FBSDE baseline** `B_{π,p} = ℛ_{π,p}(u^FB)`, `u^FB = −R⁻¹ Y^π`, for an exact Euler
solution `Θπ` of the particle FBSDE. -/
noncomputable def baseline (X₀ : Fin p → Ω → ℝ) (Θπ : HVecTuple G p p) : ℝ :=
  regret G c X₀ (valueCtrl c fun a => (Θπ.bwd a).Y)

/-- A control is adapted: `uᵢᵃ` is `ℱᵢ`-measurable. -/
def IsAdaptedCtrl (u : Fin N → Ω → Fin p → ℝ) : Prop :=
  ∀ i a, StronglyMeasurable[G.ℱ i.castSucc] fun ω => u i ω a

variable (P) in
/-- A control is square integrable: `uᵢᵃ ∈ L²`. -/
def IsL2Ctrl (u : Fin N → Ω → Fin p → ℝ) : Prop :=
  ∀ i a, MemLp (fun ω => u i ω a) 2 P

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [NeZero N]

/-- **The particle estimator** `Eπ,p = p⁻¹ Eπ` of a candidate: the estimator of Definition 3.6
for the particle FBSDE with the normalised norms `|·|²_p`. -/
noncomputable def particleEpi (Θ : HVecCand G p p) (T : ℝ) (X₀ : Fin p → Ω → ℝ) : ℝ :=
  (p : ℝ)⁻¹ * Θ.Epi (particleCoeffs ν p c) T X₀

/-- **The particle discrete error** `Dπ,p = p⁻¹ Dπ` of a candidate against a tuple, with the
normalised norms `|·|²_p`, `|·|²_{p,F}` and, for mark-constant jump integrands,
`ν(E) |·|²_{p,F}`. -/
noncomputable def particleDpi (Θ Θ' : HVecCand G p p) : ℝ :=
  (p : ℝ)⁻¹ * Θ.Dpi Θ'

end Control

end APosteriori
