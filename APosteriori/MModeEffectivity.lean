/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecMartingaleEnergy
import APosteriori.OrthogonalWitness

/-!
# The martingale mode has effectivity one

§8.1.1 of the a-posteriori paper. Let the drivers of the discrete scheme carry integrands in
`ℝᵈ ⊕₂ L²(ν)`, let `C = (b, σ, h, f, g)` be coefficients on the tuple space, and let `Θπ` be an
exact discrete solution following `C` with initial value `ξ₀`. Its residuals vanish: the forward
and backward Euler relations telescope, with `M₀ = 0`, to `Cˣᵢ = 0` and `Cʸᵢ = 0`, and the
terminal condition gives `Y_N = g(X_N, Law X_N)`.

Let the candidate `Θ` agree with `Θπ` in the states and the integrands and carry the martingale
`M̂ = M + δM`, for `δM` square integrable and adapted with `δM₀ = 0` and increments that are
martingale differences orthogonal to every increment `Iᵢ U`. The coefficients read along `Θ` do
not read the martingale, so every residual of `Θ` is the one of `Θπ` except
`Cʸᵢ(Θ) = Cʸᵢ(Θπ) − δM_{i+1} = −δM_{i+1}`. The increments of `δM` are orthogonal, so
`i ↦ E|δMᵢ|²` is nondecreasing and the maximum over the nodes is attained at `N`:

`Dπ = Eπ = E|δM_N|²`,

for every exact solution and every such perturbation, with no affine structure of the exact
solution required. Hence no reliability constant can be smaller than one: at the grid drivers of
the enlarged filtration with `d, m, N ≥ 1`, the admissible martingale
`δMₖ = ∑_{i < k} ((ΔWᵢ¹)² − τ)` has `E|δM_N|² > 0`, so `Dπ ≤ C' Eπ` for every candidate forces
`C' ≥ 1`.

## Main definitions

* `HVecCand.addM` — the candidate with its martingale shifted by `δM`.
* `HVecCand.addAdmissibleM` — the same at the grid drivers of the enlarged filtration, for an
  admissible orthogonal martingale `δM` (Definition 3.3).

## Main statements

* `HVecTuple.resX_cand_ae_eq_zero`, `HVecTuple.resY_cand_ae_eq_zero`,
  `HVecTuple.Y_last_cand_ae_eq_evalG` — the residuals of an exact solution vanish.
* `HVecCand.Dpi_eq_of_eq_XYZ` — `Dπ` against a candidate with the same states and integrands is
  the terminal martingale error energy.
* `HVecCand.Epi_eq_of_eq_XYZ` — so is `Eπ`, against an exact solution.
* `HVecCand.Dpi_addM`, `HVecCand.Epi_addM` — the M-mode has effectivity one: `Dπ = Eπ = E|δM_N|²`.
* `HVecCand.Dpi_addAdmissibleM_levyL2GridDriversEnl`,
  `HVecCand.Epi_addAdmissibleM_levyL2GridDriversEnl` — the M-mode at the grid drivers of the
  enlarged filtration.
* `HVecCand.one_le_of_forall_Dpi_le_Epi_levyL2GridDriversEnl` — no reliability constant below one
  at the grid drivers of the enlarged filtration.
-/

universe u v w

open MeasureTheory ProbabilityTheory Filter LevyStochCalc LevyStochCalc.Driver APosteriori.OneStep
    MVFBSDEJ.Law APosteriori.Law MVFBSDEJ.WellPosedness APosteriori.WellPosedness
        MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Spec
            APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged APosteriori

namespace APosteriori.CoupledFBSDEJ
open MVFBSDEJ APosteriori

/-! ### Shifting the martingale of a candidate -/

section Shift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N n m : ℕ} {D : HGridDrivers μ N H}

namespace HVecCand
open MVFBSDEJ APosteriori

/-- The candidate `Θ` with its martingale shifted by `δM`: the states and the integrands of `Θ`,
and on the backward coordinate `c` the process `M_c + δM_c`, for a square-integrable adapted
`δM` with `δM₀ = 0` whose increments are martingale differences orthogonal to the increments
`Iᵢ U` of every square-integrable `ℱᵢ`-measurable integrand. -/
noncomputable def addM [IsFiniteMeasure μ] (Θ : HVecCand D n m)
    (δM : Fin m → Fin (N + 1) → Ω → ℝ) (hδ : ∀ c i, MemLp (δM c i) 2 μ)
    (hδm : ∀ c i, StronglyMeasurable[D.ℱ i] (δM c i)) (hδ0 : ∀ c, δM c 0 =ᵐ[μ] 0)
    (hδmart : ∀ c (i : Fin N),
      μ[fun ω => δM c i.succ ω - δM c i.castSucc ω | D.ℱ i.castSucc] =ᵐ[μ] 0)
    (hδorth : ∀ c (i : Fin N) (U : lpMeas H ℝ (D.ℱ i.castSucc) 2 μ),
      inner ℝ ((D.step i).I U) ((hδ c i.succ).toLp _ - (hδ c i.castSucc).toLp _) = 0) :
    HVecCand D n m where
  X := Θ.X
  Y := Θ.Y
  Z := Θ.Z
  M c i := Θ.M c i + δM c i
  memLp_X := Θ.memLp_X
  adapted_X := Θ.adapted_X
  memLp_Y := Θ.memLp_Y
  adapted_Y := Θ.adapted_Y
  memLp_Z := Θ.memLp_Z
  adapted_Z := Θ.adapted_Z
  memLp_M c i := (Θ.memLp_M c i).add (hδ c i)
  adapted_M c i := (Θ.adapted_M c i).add (hδm c i)
  M_zero c := by
    filter_upwards [Θ.M_zero c, hδ0 c] with ω h1 h2
    simp [h1, h2]
  M_mart c i := by
    have hI1 : Integrable (fun ω => Θ.M c i.succ ω - Θ.M c i.castSucc ω) μ :=
      ((Θ.memLp_M c i.succ).sub (Θ.memLp_M c i.castSucc)).integrable one_le_two
    have hI2 : Integrable (fun ω => δM c i.succ ω - δM c i.castSucc ω) μ :=
      ((hδ c i.succ).sub (hδ c i.castSucc)).integrable one_le_two
    have e : (fun ω => (Θ.M c i.succ + δM c i.succ) ω - (Θ.M c i.castSucc + δM c i.castSucc) ω)
        = (fun ω => Θ.M c i.succ ω - Θ.M c i.castSucc ω)
          + fun ω => δM c i.succ ω - δM c i.castSucc ω := by
      funext ω
      simp only [Pi.add_apply]
      ring
    rw [e]
    filter_upwards [condExp_add hI1 hI2 (D.ℱ i.castSucc), Θ.M_mart c i, hδmart c i]
      with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp
  M_orth c i U := by
    rw [MemLp.toLp_add (Θ.memLp_M c i.succ) (hδ c i.succ),
      MemLp.toLp_add (Θ.memLp_M c i.castSucc) (hδ c i.castSucc),
      show (Θ.memLp_M c i.succ).toLp _ + (hδ c i.succ).toLp _
          - ((Θ.memLp_M c i.castSucc).toLp _ + (hδ c i.castSucc).toLp _)
        = ((Θ.memLp_M c i.succ).toLp _ - (Θ.memLp_M c i.castSucc).toLp _)
          + ((hδ c i.succ).toLp _ - (hδ c i.castSucc).toLp _) by abel,
      inner_add_right, Θ.M_orth c i U, hδorth c i U, add_zero]

/-- **The true error against a candidate with the same states and integrands** is the terminal
martingale error energy `∑_c E|M_{c,N} − M'_{c,N}|²`. -/
theorem Dpi_eq_of_eq_XYZ {Θ Θ' : HVecCand D n m} (hX : Θ.X = Θ'.X) (hY : Θ.Y = Θ'.Y)
    (hZ : Θ.Z = Θ'.Z) :
    Θ.Dpi Θ' = ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂μ := by
  unfold Dpi
  simp only [hX, hY, hZ, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    norm_zero, integral_zero, Finset.sum_const_zero, Finset.sup'_const, mul_zero, zero_add]

end HVecCand

end Shift

/-! ### The residuals of an exact solution -/

section Exact

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {N d n m : ℕ}
  {D : HGridDrivers μ N (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν))}
  {C : Coeffs ν n m d} {T : ℝ}

namespace HVecTuple
open MVFBSDEJ APosteriori

variable {Θπ : HVecTuple D n m} (hs : Θπ.IsScheme) (hf : Θπ.Follows C T)
include hs hf

/-- **The cumulative forward residuals of an exact solution vanish**: for a vector tuple solving
the Euler scheme and following `C`, `Cˣᵢ = 0` almost everywhere on every forward coordinate. -/
theorem resX_cand_ae_eq_zero (i : Fin N) (a : Fin n) : Θπ.cand.resX C T i a =ᵐ[μ] 0 := by
  have hstep : ∀ j : Fin N, ∀ᵐ ω ∂μ, Θπ.cand.X a j.succ ω - Θπ.cand.X a j.castSucc ω
      - (D.τ * Θπ.cand.toTuple.evalB C T j a ω
        + D.incr j (Θπ.cand.toTuple.evalS C T j a) ω) = 0 := fun j => by
    have hb : Θπ.cand.toTuple.evalB C T j a = (Θπ.fwd a).b j := (hf.b j a).symm
    have hsv : D.incr j (Θπ.cand.toTuple.evalS C T j a)
        = (D.step j).incrFun ((Θπ.fwd a).sv j) := by
      have e : Θπ.cand.toTuple.evalS C T j a = (Θπ.fwd a).s j := (hf.s j a).symm
      rw [e]
      exact D.incr_eq j ((Θπ.fwd a).memLp_s j) ((Θπ.fwd a).adapted_s j)
    filter_upwards [hs.fwd a j] with ω hω
    rw [hb, hsv]
    change (Θπ.fwd a).X j.succ ω - (Θπ.fwd a).X j.castSucc ω - _ = 0
    rw [hω]
    ring
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  have e : Θπ.cand.resX C T i a ω = cum (fun j => Θπ.cand.X a j.succ ω
      - Θπ.cand.X a j.castSucc ω - (D.τ * Θπ.cand.toTuple.evalB C T j a ω
        + D.incr j (Θπ.cand.toTuple.evalS C T j a) ω)) i.succ := by
    rw [cum_sub (fun j => Θπ.cand.X a j.succ ω - Θπ.cand.X a j.castSucc ω),
      cum_telescope (fun k => Θπ.cand.X a k ω)]
    rfl
  rw [e, Pi.zero_apply]
  simp only [hω]
  simp [cum]

/-- **The one-step backward defects of an exact solution vanish**: for a vector tuple solving
the Euler scheme and following `C`,
`ρ_{j,c} = Y_{c,j+1} − Y_{c,j} + f(t_j, Θ_j, Law Θ_j)_c τ − I_j Z_{c,j} − ΔM_{c,j} = 0` almost
everywhere. -/
theorem rho_cand_ae_eq_zero (j : Fin N) (c : Fin m) : Θπ.cand.rho C T j c =ᵐ[μ] 0 := by
  have hF : Θπ.cand.toTuple.evalF C T j c = (Θπ.bwd c).f j := (hf.f j c).symm
  have hz : D.incr j (Θπ.cand.Z c j) = (D.step j).incrFun ((Θπ.bwd c).Zv j) :=
    D.incr_eq j ((Θπ.bwd c).memLp_Z j) ((Θπ.bwd c).adapted_Z j)
  filter_upwards [(hs.bwd c).backward j] with ω hω
  unfold HVecCand.rho
  rw [hF, hz]
  change (Θπ.bwd c).Y j.succ ω - (Θπ.bwd c).Y j.castSucc ω + D.τ * (Θπ.bwd c).f j ω
    - (D.step j).incrFun ((Θπ.bwd c).Zv j) ω
    - ((Θπ.bwd c).M j.succ ω - (Θπ.bwd c).M j.castSucc ω) = 0
  rw [hω]
  ring

/-- **The cumulative backward residuals of an exact solution vanish**: for a vector tuple solving
the Euler scheme and following `C`, `Cʸᵢ = 0` almost everywhere on every backward coordinate. -/
theorem resY_cand_ae_eq_zero (i : Fin N) (c : Fin m) : Θπ.cand.resY C T i c =ᵐ[μ] 0 := by
  filter_upwards [Θπ.cand.resY_ae_eq_cum_rho C T i c,
    ae_all_iff.mpr fun j => rho_cand_ae_eq_zero hs hf j c] with ω h1 h2
  rw [h1, Pi.zero_apply]
  simp only [h2, Pi.zero_apply]
  simp [cum]

/-- **The terminal residual of an exact solution vanishes**: for a vector tuple solving the Euler
scheme and following `C`, `Y_N = g(X_N, Law X_N)` almost everywhere on every backward
coordinate. -/
theorem Y_last_cand_ae_eq_evalG (c : Fin m) :
    Θπ.cand.Y c (Fin.last N) =ᵐ[μ] Θπ.cand.toTuple.evalG C c :=
  (hs.bwd c).terminal.trans (EventuallyEq.of_eq (hf.g c))

end HVecTuple

/-! ### The estimator of a martingale perturbation -/

namespace HVecCand
open MVFBSDEJ APosteriori

section Congr

variable {Θ Θ' : HVecCand D n m}

/-- Candidates with the same states and integrands have the same cumulative forward residuals. -/
theorem resX_congr (hX : Θ.X = Θ'.X) (hY : Θ.Y = Θ'.Y) (hZ : Θ.Z = Θ'.Z) :
    Θ.resX C T = Θ'.resX C T := by
  cases Θ
  cases Θ'
  cases hX
  cases hY
  cases hZ
  rfl

omit [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] in
/-- Candidates with the same forward states read the same terminal values. -/
theorem evalG_congr (hX : Θ.X = Θ'.X) : Θ.toTuple.evalG C = Θ'.toTuple.evalG C := by
  cases Θ
  cases Θ'
  cases hX
  rfl

/-- Candidates with the same states and integrands read the same drivers. -/
theorem evalF_congr (hX : Θ.X = Θ'.X) (hY : Θ.Y = Θ'.Y) (hZ : Θ.Z = Θ'.Z) :
    Θ.toTuple.evalF C T = Θ'.toTuple.evalF C T := by
  cases Θ
  cases Θ'
  cases hX
  cases hY
  cases hZ
  rfl

/-- **The cumulative backward residuals of candidates with the same states and integrands**
differ by the martingale difference: `Cʸᵢ(Θ) = Cʸᵢ(Θ') − (M_{c,i+1} − M'_{c,i+1})`. -/
theorem resY_eq_sub (hX : Θ.X = Θ'.X) (hY : Θ.Y = Θ'.Y) (hZ : Θ.Z = Θ'.Z) (i : Fin N)
    (c : Fin m) (ω : Ω) :
    Θ.resY C T i c ω = Θ'.resY C T i c ω - (Θ.M c i.succ ω - Θ'.M c i.succ ω) := by
  unfold resY
  rw [evalF_congr hX hY hZ, hY, hZ]
  ring

end Congr

variable [NeZero N] {Θπ : HVecTuple D n m} (hs : Θπ.IsScheme) (hf : Θπ.Follows C T)
  {ξ₀ : Fin n → Ω → ℝ} (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[μ] ξ₀ a)
include hs hf hξ

/-- **The estimator of a candidate with the states and integrands of an exact solution** is the
terminal martingale error energy: for an exact solution `Θπ` following `C` with initial value
`ξ₀` and every candidate `Θ` with its states and integrands, `Eπ = ∑_c E|M_{c,N} − Mπ_{c,N}|²`. -/
theorem Epi_eq_of_eq_XYZ (Θ : HVecCand D n m) (hX : Θ.X = Θπ.cand.X) (hY : Θ.Y = Θπ.cand.Y)
    (hZ : Θ.Z = Θπ.cand.Z) :
    Θ.Epi C T ξ₀ = ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂μ := by
  have hint0 : ∀ {f g : Ω → ℝ}, f =ᵐ[μ] g → ∫ ω, (f ω - g ω) ^ 2 ∂μ = 0 := fun {f g} h => by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [h] with ω hω
    rw [hω, sub_self]
    ring
  have e0 : ∑ a, ∫ ω, (Θ.X a 0 ω - ξ₀ a ω) ^ 2 ∂μ = 0 :=
    Finset.sum_eq_zero fun a _ => hint0 (by rw [hX]; exact hξ a)
  have eT : ∑ c, ∫ ω, (Θ.Y c (Fin.last N) ω - Θ.toTuple.evalG C c ω) ^ 2 ∂μ = 0 :=
    Finset.sum_eq_zero fun c _ => hint0 (by
      rw [hY, evalG_congr hX]
      exact HVecTuple.Y_last_cand_ae_eq_evalG hs hf c)
  have eX : (fun i => ∑ a, ∫ ω, Θ.resX C T i a ω ^ 2 ∂μ) = fun _ => (0 : ℝ) := by
    funext i
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [resX_congr hX hY hZ, integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [HVecTuple.resX_cand_ae_eq_zero hs hf i a] with ω hω
    rw [hω, Pi.zero_apply]
    ring
  have eY : (fun i => ∑ c, ∫ ω, Θ.resY C T i c ω ^ 2 ∂μ)
      = fun i : Fin N => ∑ c, ∫ ω, (Θ.M c i.succ ω - Θπ.cand.M c i.succ ω) ^ 2 ∂μ := by
    funext i
    refine Finset.sum_congr rfl fun c _ => integral_congr_ae ?_
    filter_upwards [HVecTuple.resY_cand_ae_eq_zero hs hf i c] with ω hω
    rw [resY_eq_sub hX hY hZ, hω, Pi.zero_apply, zero_sub, neg_sq]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin N => ∑ c, ∫ ω, (Θ.M c i.succ ω - Θπ.cand.M c i.succ ω) ^ 2 ∂μ)
      = ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θπ.cand.M c (Fin.last N) ω) ^ 2 ∂μ := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ =>
      Finset.sum_le_sum fun c _ => Θ.integral_M_sub_sq_le Θπ.cand c i.succ) ?_
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero (x := Fin.last N)
      fun h => NeZero.ne N (Fin.last_eq_zero_iff.mp h)
    rw [← hi]
    exact Finset.le_sup'
      (fun i : Fin N => ∑ c, ∫ ω, (Θ.M c i.succ ω - Θπ.cand.M c i.succ ω) ^ 2 ∂μ)
      (Finset.mem_univ i)
  unfold Epi
  rw [e0, eT, eX, eY, hsup, Finset.sup'_const]
  ring

variable (δM : Fin m → Fin (N + 1) → Ω → ℝ) (hδ : ∀ c i, MemLp (δM c i) 2 μ)
  (hδm : ∀ c i, StronglyMeasurable[D.ℱ i] (δM c i)) (hδ0 : ∀ c, δM c 0 =ᵐ[μ] 0)
  (hδmart : ∀ c (i : Fin N),
    μ[fun ω => δM c i.succ ω - δM c i.castSucc ω | D.ℱ i.castSucc] =ᵐ[μ] 0)
  (hδorth : ∀ c (i : Fin N)
    (U : lpMeas (WithLp 2 (EuclideanSpace ℝ (Fin d) × Lp ℝ 2 ν)) ℝ (D.ℱ i.castSucc) 2 μ),
    inner ℝ ((D.step i).I U) ((hδ c i.succ).toLp _ - (hδ c i.castSucc).toLp _) = 0)

omit hs hf hξ [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E] [NeZero N] in
/-- **The true error of the M-mode**: the candidate `Θπ + δM`, the exact solution with its
martingale shifted by `δM`, has `Dπ = ∑_c E|δM_{c,N}|²`. -/
theorem Dpi_addM :
    (Θπ.cand.addM δM hδ hδm hδ0 hδmart hδorth).Dpi Θπ.cand
      = ∑ c, ∫ ω, δM c (Fin.last N) ω ^ 2 ∂μ := by
  rw [Dpi_eq_of_eq_XYZ (Θ := Θπ.cand.addM δM hδ hδm hδ0 hδmart hδorth) (Θ' := Θπ.cand) rfl rfl
    rfl]
  simp only [addM, Pi.add_apply, add_sub_cancel_left]

/-- **The estimator of the M-mode** (§8.1.1): for every exact solution `Θπ` following `C` with
initial value `ξ₀`, the candidate `Θπ + δM` has `Eπ = ∑_c E|δM_{c,N}|²`, which is its true error
`Dπ`, so the M-mode has effectivity one. -/
theorem Epi_addM :
    (Θπ.cand.addM δM hδ hδm hδ0 hδmart hδorth).Epi C T ξ₀
      = ∑ c, ∫ ω, δM c (Fin.last N) ω ^ 2 ∂μ := by
  rw [Epi_eq_of_eq_XYZ hs hf hξ (Θπ.cand.addM δM hδ hδm hδ0 hδmart hδorth) rfl rfl rfl]
  simp only [addM, Pi.add_apply, add_sub_cancel_left]

end HVecCand

end Exact

/-! ### Over the enlarged filtration -/

section Enlarged

variable {Ω : Type u} {𝒢₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  [MeasurableSpace.CountablyGenerated E] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {h𝒢₀ : 𝒢₀ ≤ mΩ} {hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P} {T : ℝ} {N : ℕ}
  {hτ : 0 < T / N} {n m : ℕ} {C : Coeffs ν n m d}

omit [MeasurableSpace.CountablyGenerated E] in
/-- The cumulative sums `δMₖ = ∑_{i < k} ((ΔWᵢʲ)² − τ)` at the step `τ = T / N` are square
integrable. -/
theorem memLp_gridBrownianSqMart (hτ : 0 < T / N) (j : Fin d) (k : Fin (N + 1)) :
    MemLp (gridBrownianSqMart D (T / N) N j k) 2 P :=
  memLp_cum (fun i => memLp_gridBrownianSq (D := D) (P := P) hτ i j) k

omit [MeasurableSpace.CountablyGenerated E] in
/-- The cumulative sums `δMₖ = ∑_{i < k} ((ΔWᵢʲ)² − τ)` are adapted to the node σ-algebras of
the grid drivers of the enlarged filtration. -/
theorem stronglyMeasurable_gridBrownianSqMart (j : Fin d) (k : Fin (N + 1)) :
    StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ k]
      (gridBrownianSqMart D (T / N) N j k) :=
  (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).stronglyMeasurable_cum
    (fun i => stronglyMeasurable_gridBrownianSq h𝒢₀ hτ i j) k

omit [MeasurableSpace.CountablyGenerated E] in
/-- The energy of the cumulative sums `δMₖ = ∑_{i < k} ((ΔWᵢʲ)² − τ)` at the last node is
positive, for `N ≥ 1`. -/
theorem integral_gridBrownianSqMart_last_sq_pos [NeZero N] (hτ : 0 < T / N) (j : Fin d) :
    0 < ∫ ω, gridBrownianSqMart D (T / N) N j (Fin.last N) ω ^ 2 ∂P := by
  set i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have e : gridBrownianSqMart D (T / N) N j i₀.succ = gridBrownianSq D (T / N) 0 j := by
    funext ω
    simp [gridBrownianSqMart, cum, i₀]
  have h1 : ∫ ω, gridBrownianSqMart D (T / N) N j i₀.succ ω ^ 2 ∂P = 2 * (T / N) ^ 2 := by
    rw [e]
    exact integral_gridBrownianSq_sq hτ 0 j
  have hind : Indep ⊥ (⨆ t, D.filtration t) P := indep_bot_left _
  have h2 := (isAdmissible_gridBrownianSqMart (n := N) bot_le hind hτ j).integral_sq_le_last D
    bot_le hind hτ (memLp_gridBrownianSqMart hτ j)
    (stronglyMeasurable_gridBrownianSqMart (h𝒢₀ := bot_le) (hind₀ := hind) (hτ := hτ) j)
    i₀.succ
  have h3 : 0 < 2 * (T / N) ^ 2 := by positivity
  linarith

namespace HVecCand
open MVFBSDEJ APosteriori

omit [MeasurableSpace.CountablyGenerated E] in
/-- The candidate `Θ` with its martingale shifted by `δM`, at the grid drivers of the enlarged
filtration, for a square-integrable adapted `δM` that is an admissible orthogonal martingale on
every backward coordinate (Definition 3.3). -/
noncomputable def addAdmissibleM (Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (δM : Fin m → Fin (N + 1) → Ω → ℝ) (hδ : ∀ c i, MemLp (δM c i) 2 P)
    (hδm : ∀ c i, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i] (δM c i))
    (hδa : ∀ c, IsAdmissible D h𝒢₀ hind₀ hτ (δM c)) :
    HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m :=
  Θ.addM δM hδ hδm (fun c => ((isAdmissible_iff D h𝒢₀ hind₀ hτ (hδ c)).mp (hδa c)).1)
    (fun c => ((isAdmissible_iff D h𝒢₀ hind₀ hτ (hδ c)).mp (hδa c)).2.1)
    (fun c => ((isAdmissible_iff D h𝒢₀ hind₀ hτ (hδ c)).mp (hδa c)).2.2)

variable [NeZero N] {Θπ : HVecTuple (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m}
  (hs : Θπ.IsScheme) (hf : Θπ.Follows C T) {ξ₀ : Fin n → Ω → ℝ}
  (hξ : ∀ a, (Θπ.fwd a).X 0 =ᵐ[P] ξ₀ a) (δM : Fin m → Fin (N + 1) → Ω → ℝ)
  (hδ : ∀ c i, MemLp (δM c i) 2 P)
  (hδm : ∀ c i, StronglyMeasurable[(levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N).ℱ i] (δM c i))
  (hδa : ∀ c, IsAdmissible D h𝒢₀ hind₀ hτ (δM c))

omit [MeasurableSpace.CountablyGenerated E] [NeZero N] in
/-- **The true error of the M-mode at the grid drivers of the enlarged filtration**: for an
admissible orthogonal martingale `δM`, the candidate `Θπ + δM` has `Dπ = ∑_c E|δM_{c,N}|²`. -/
theorem Dpi_addAdmissibleM_levyL2GridDriversEnl :
    (Θπ.cand.addAdmissibleM δM hδ hδm hδa).Dpi Θπ.cand = ∑ c, ∫ ω, δM c (Fin.last N) ω ^ 2 ∂P :=
  Dpi_addM _ _ _ _ _ _

include hs hf hξ in
/-- **The M-mode has effectivity one at the grid drivers of the enlarged filtration** (§8.1.1):
for every exact solution `Θπ` following `C` with initial value `ξ₀` and every admissible
orthogonal martingale `δM`, the candidate `Θπ + δM` has `Eπ = ∑_c E|δM_{c,N}|² = Dπ`. -/
theorem Epi_addAdmissibleM_levyL2GridDriversEnl :
    (Θπ.cand.addAdmissibleM δM hδ hδm hδa).Epi C T ξ₀ = ∑ c, ∫ ω, δM c (Fin.last N) ω ^ 2 ∂P :=
  Epi_addM hs hf hξ _ _ _ _ _ _

include hs hf hξ in
/-- **No reliability constant below one at the grid drivers of the enlarged filtration**
(§8.1.1): for `d, m, N ≥ 1` and every exact solution `Θπ` following `C` with initial value `ξ₀`,
every constant `C'` with `Dπ ≤ C' Eπ` for every bare candidate satisfies `1 ≤ C'`. The
perturbation `δMₖ = ∑_{i < k} ((ΔWᵢ¹)² − τ)` of the martingale has positive energy. -/
theorem one_le_of_forall_Dpi_le_Epi_levyL2GridDriversEnl (hd : 0 < d) (hm : 0 < m) {C' : ℝ}
    (h : ∀ Θ : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m,
      Θ.Dpi Θπ.cand ≤ C' * Θ.Epi C T ξ₀) : 1 ≤ C' := by
  set j₀ : Fin d := ⟨0, hd⟩
  have hpos : 0 < ∑ c : Fin m, ∫ ω, gridBrownianSqMart D (T / N) N j₀ (Fin.last N) ω ^ 2 ∂P := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hm) (integral_gridBrownianSqMart_last_sq_pos hτ j₀)
  have h1 := h (Θπ.cand.addAdmissibleM (fun _ => gridBrownianSqMart D (T / N) N j₀)
    (fun _ => memLp_gridBrownianSqMart hτ j₀)
    (fun _ => stronglyMeasurable_gridBrownianSqMart j₀)
    (fun _ => isAdmissible_gridBrownianSqMart h𝒢₀ hind₀ hτ j₀))
  rw [Dpi_addAdmissibleM_levyL2GridDriversEnl, Epi_addAdmissibleM_levyL2GridDriversEnl hs hf hξ]
    at h1
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hpos

end HVecCand

end Enlarged

end APosteriori.CoupledFBSDEJ
