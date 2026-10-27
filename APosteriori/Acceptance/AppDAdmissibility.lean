/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.AppDAdmissibility
import APosteriori.Acceptance.AppD

/-!
# The hypotheses of the benchmarks, Appendix D of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.fulllaw_certificate_assumption25` — a positive definite `4 × 4`
  certificate gives Assumption 2.5 for the full-tuple drift, with positive constants.
* `APosteriori.Acceptance.fulllaw_certificate_assumption25_hypotheses` — the certificate is
  positive definite at the parameters printed in §6.1.2 on the single-mark space.
* `APosteriori.Acceptance.sec8_benchmark_projector` — `G⁺G` is the orthogonal projector onto
  `(ker G)^⊥`, and every mean coupling factors through `G`.
* `APosteriori.Acceptance.app_inventory_pairing` — the cross terms of the inventory pairing
  cancel, leaving the variance and mean terms.
* `APosteriori.Acceptance.app_inventory_without_adjoint` — without the mean-field adjoint term
  the inventory model fails Assumption 2.5 for large crowding.
* `APosteriori.Acceptance.rem_direct_benchmark_mono` — Remark D.1: Sylvester's criterion for
  the dissipation matrix, and Assumption 2.5 for the linear benchmark with the floor of the
  dissipation matrix.
* `APosteriori.Acceptance.rem_joint_admiss` — Remark D.1: one set of printed constants gives
  Assumptions 2.3, 2.5 and C.1 and Convention 3.1 for the linear benchmark, with `ω ≡ 0`, and
  Assumption C.1 holds with `L_μ = max{|ā|, |c̄|‖G‖, |Ḡ|‖G‖}`.
* `APosteriori.Acceptance.rem_joint_admiss_lipschitz` — Remark D.1: Assumption 2.3 with the
  printed `L`, Assumption C.1 with the printed `L_μ` and `ω ≡ 0` for `β₁, β₂ ≥ 0`, without the
  monotonicity hypotheses.
* `APosteriori.Acceptance.app_inventory_admissible` — the inventory benchmark satisfies every
  hypothesis, for any crowding parameters, with `G = 1` and `c_G = 1`.
-/

open MeasureTheory Filter Topology

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori.CoupledFBSDEJ.Dissipation MVFBSDEJ.WellPosedness.Spec
    APosteriori.WellPosedness.Spec APosteriori MVFBSDEJ.WellPosedness.System
        APosteriori.WellPosedness.System ProbabilityTheory MVFBSDEJ.WellPosedness.Existence
            APosteriori.WellPosedness.Existence APosteriori.Spec

universe u v

/-- Remark D.2 and §6.1.2, the certificate gives Assumption 2.5. -/
theorem fulllaw_certificate_assumption25 :
    APosteriori.PaperSpec.fulllaw_certificate_assumption25.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T β₁ β₂ lX lY lZ lU σ₀ h₀ hβ₁ hβ₂ hνE hPD
  have hS := ((APosteriori.fulllawDissipation_posDef_iff β₁ β₂ (ν.real Set.univ) 1 lX lY lZ lU
    hβ₁ hνE zero_le_one).mp hPD).2
  have hc : ContinuousAt
      (fun ε : ℝ => (β₂ - ε) * schur2 (β₁ - ε) (ν.real Set.univ) lY lZ lU) 0 := by
    unfold schur2
    refine (continuousAt_const.sub continuousAt_id).mul
      (((continuousAt_const.sub continuousAt_id).sub continuousAt_const).sub
        (continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_))
    simp only [sub_zero]
    exact mul_ne_zero four_ne_zero hβ₁.ne'
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      lX ^ 2 * 1 ^ 2 / 4 < (β₂ - ε) * schur2 (β₁ - ε) (ν.real Set.univ) lY lZ lU :=
    hc.eventually (eventually_gt_nhds (by simpa [schur2] using hS))
  obtain ⟨ε, ⟨hS', hε₁, hε₂⟩, hε⟩ :=
    (((hev.and ((eventually_lt_nhds hβ₁).and (eventually_lt_nhds hβ₂))).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
  have hε0 : 0 < ε := hε
  have hJ := Spec.jointBorel_correctedFullTuple (ν := ν) (β₁ := β₁) (β₂ := β₂) (lX := lX)
    (lY := lY) (lZ := lZ) (lU := lU) (σ₀ := σ₀) (h₀ := h₀) T
  have h23 : Assumption23 ℱ P T (correctedFullTupleLip ν β₁ β₂ lX lY lZ lU)
      (correctedFullTupleCoeffs ν β₁ β₂ lX lY lZ lU σ₀ h₀) :=
    assumption23_iff.mpr ⟨zero_le_one.trans (le_max_right _ _),
      diagonalLipschitzH_correctedFullTuple (le_max_left _ _),
      terminalLipschitz_correctedFullTuple (le_max_right _ _)⟩
  have hconst := constants_correctedFullTuple hβ₁ hβ₂.le hε0
  rw [min_eq_right hε₁.le, min_eq_right hε₂.le] at hconst
  have hM := diagonalMonotone_correctedFullTuple_of_schur (ℱ := ℱ) (P := P) (T := T) (σ₀ := σ₀)
    (h₀ := h₀) hε₁ hε₂ hνE hS'
  have hMT := terminalMonotone_correctedFullTuple (ℱ := ℱ) (P := P) (T := T) (ν := ν)
    (β₁ := β₁) (β₂ := β₂) (lX := lX) (lY := lY) (lZ := lZ) (lU := lU) (σ₀ := σ₀) (h₀ := h₀)
  exact ⟨ε, ε, hε0, hε0, Assumption25.of_monotone hJ h23 hconst hM hMT⟩

/-- **The certificate is positive definite at the parameters printed in §6.1.2.** On the
single-mark space `E = {∗}`, `ν = δ_∗`, with `β₁ = β₂ = 1` and
`(λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06)`, `ν(E) = 1` and the `4 × 4` dissipation matrix
at `c_G = 1` is positive definite. -/
theorem fulllaw_certificate_assumption25_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 0 < (Measure.dirac ()).real Set.univ
      ∧ (APosteriori.PaperSpec.fulllawDissipation 1 1 ((Measure.dirac ()).real Set.univ) 1 (3 / 20)
        (1 / 10) (2 / 25) (3 / 50)).PosDef := by
  have hν : (Measure.dirac ()).real (Set.univ : Set Unit) = 1 := by simp
  refine ⟨one_pos, one_pos, hν ▸ one_pos, ?_⟩
  rw [hν, APosteriori.fulllawDissipation_posDef_iff 1 1 1 1 _ _ _ _ one_pos one_pos zero_le_one,
    schur2]
  norm_num

/-- §6.1.1, the projector `G⁺G`. -/
theorem sec8_benchmark_projector : APosteriori.PaperSpec.sec8_benchmark_projector := by
  intro n m G
  refine ⟨(LinearMap.ker (GX G).toLinearMap)ᗮ.isIdempotentElem_starProjection,
    isSelfAdjoint_starProjection _, fun x => ⟨norm_kerPerpProj_le G x, GX_kerPerpProj G x⟩,
    fun x y hxy => ?_⟩
  have hmem : x - y ∈ (LinearMap.ker (GX G).toLinearMap)ᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      map_sub, hxy, sub_self]
  have h0 : kerPerpProj G (x - y) = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr hmem
  rwa [map_sub, sub_eq_zero] at h0

/-- Appendix D.2, the inventory pairing. -/
theorem app_inventory_pairing : APosteriori.PaperSpec.app_inventory_pairing := by
  intro Ω _ P _ x y κ abar R Q Qbar hx hy
  dsimp only
  generalize hmx : ∫ ω, x ω ∂P = mx
  generalize hmy : ∫ ω, y ω ∂P = my
  have ix := hx.integrable one_le_two
  have iy := hy.integrable one_le_two
  have ixx : Integrable (fun ω => x ω ^ 2) P := hx.integrable_sq
  have iyy : Integrable (fun ω => y ω ^ 2) P := hy.integrable_sq
  have hsq : ∀ (f : Ω → ℝ) (c : ℝ), Integrable f P → Integrable (fun ω => f ω ^ 2) P →
      ∫ ω, (f ω - c) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - 2 * c * ∫ ω, f ω ∂P + c ^ 2 := by
    intro f c hf hf2
    have i1 : Integrable (fun ω => f ω ^ 2 - 2 * c * f ω) P := hf2.sub (hf.const_mul _)
    rw [show (fun ω => (f ω - c) ^ 2) = fun ω => (f ω ^ 2 - 2 * c * f ω) + c ^ 2 from
      funext fun ω => by ring, integral_add i1 (integrable_const _), integral_sub hf2
      (hf.const_mul _), integral_const_mul, integral_const]
    simp
  have i1 : Integrable (fun ω => -R⁻¹ * y ω ^ 2 - Q * x ω ^ 2) P :=
    (iyy.const_mul _).sub (ixx.const_mul _)
  have i2 : Integrable (fun ω => ((Q - Qbar) * mx + abar * my) * x ω - abar * mx * y ω) P :=
    (ix.const_mul _).sub (iy.const_mul _)
  rw [show (fun ω => (-κ * x ω - abar * mx - y ω / R) * y ω
        + (κ * y ω + abar * my - Q * (x ω - mx) - Qbar * mx) * x ω)
      = fun ω => (-R⁻¹ * y ω ^ 2 - Q * x ω ^ 2)
        + (((Q - Qbar) * mx + abar * my) * x ω - abar * mx * y ω) from
      funext fun ω => by ring,
    integral_add i1 i2, integral_sub (iyy.const_mul _) (ixx.const_mul _),
    integral_sub (ix.const_mul _) (iy.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, hsq x mx ix ixx, hsq y my iy iyy, hmx, hmy]
  ring

/-- **The hypotheses of the inventory pairing hold** for a standard Gaussian state and adjoint. -/
theorem app_inventory_pairing_hypotheses : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal 2

/-- Appendix D.2, without the adjoint term monotonicity fails. -/
theorem app_inventory_without_adjoint :
    APosteriori.PaperSpec.app_inventory_without_adjoint.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ T κ abar R Q Qbar QT QbarT σ₀ h₀ hT hR hQbar habar α β₁ β₂
  exact Spec.not_assumption25_inventoryNoAdjoint hT one_pos hR hQbar
    (by rwa [← div_eq_mul_inv]) α β₁ β₂

/-- **The hypotheses of the failure hold** at `T = R = 1`, `Q̄ = 4/5` and `ā = 2`, where
`ā² = 4 ≥ 4 Q̄ / R = 16/5`. -/
theorem app_inventory_without_adjoint_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 / 5 ∧ 4 * (4 / 5 : ℝ) / 1 ≤ 2 ^ 2 := by
  norm_num

/-- Remark D.1, Sylvester's criterion and the direct monotonicity check of the linear
benchmark. -/
theorem rem_direct_benchmark_mono : APosteriori.PaperSpec.rem_direct_benchmark_mono.{u, v} := by
  refine ⟨fun n m G abar cbar β₁ β₂ => ?_, ?_⟩
  · have hc : 0 ≤ (sMin G ^ 2)⁻¹ := by positivity
    rw [neg_mul, APosteriori.posDef_two_iff_sylvester, mul_pow, sq_abs, Real.sq_sqrt hc]
  · intro Ω mΩ ℱ P _ E _ ν _ _ n m d T hn hm hT G abar cbar Gbar β₁ β₂ σ₀ h₀ hG hβ₁ hβ₂ hβ₂m
      hGbar hdet
    obtain ⟨hlam, -, -, -, h25, -⟩ := Spec.bench_assumptionsB_printed (ℱ := ℱ) (P := P) (ν := ν)
      (σ₀ := σ₀) (h₀ := h₀) (Gbar := Gbar) hT hG hβ₁ hβ₂ hβ₂m hGbar hdet
      (ξ₀ := fun _ => 0) stronglyMeasurable_const (memLp_const 0)
    exact ⟨hlam, h25⟩

/-- **The hypotheses of Remark D.1 hold** at `G = 1`, `ā = c̄ = Ḡ = 1/5`, `β₁ = β₂ = 1`: `G` has
full rank, the diagonal entries `β₁ = 1` and `β₂ + c̄ = 6/5` are positive, and the determinant
condition `ā² c_G / 4 < (β₂ + c̄) β₁` holds. -/
theorem rem_direct_benchmark_mono_hypotheses :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 + 1 / 5
      ∧ (1 / 5 : ℝ) ^ 2 * (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4 < (1 + 1 / 5) * 1 := by
  refine ⟨MVFBSDEJ.WellPosedness.System.rank_one_eq_min, one_pos, by norm_num, ?_⟩
  rw [sMin_one]
  norm_num

/-- Remark D.1, one set of printed constants serves the remaining hypotheses of the linear
benchmark. -/
theorem rem_joint_admiss : APosteriori.PaperSpec.rem_joint_admiss.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T _ _ hT G abar cbar Gbar β₁ β₂ σ₀ h₀ hG hβ₁ hβ₂ hβ₂m hGbar
    hdet
  obtain ⟨hlam, -, -, h23, h25, h31, -, -⟩ := bench_assumptionsB_printed (ℱ := ℱ) (P := P)
    (ν := ν) (σ₀ := σ₀) (h₀ := h₀) (ξ₀ := 0) hT hG hβ₁ hβ₂ hβ₂m hGbar hdet
    stronglyMeasurable_const MemLp.zero
  have hL : benchLipPrinted G abar cbar Gbar β₁ β₂
      = max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))
        (max (|abar| + |cbar| * ‖GX G‖) (‖GX G‖ * max 1 |Gbar|)) := by
    unfold benchLipPrinted
    rw [max_assoc]
  rw [hL] at h23 h31
  exact ⟨hlam, h23, h25, h31, assumptionC1_bench_max T,
    fun τ => timeModulus_eq_zero_of_timeIndependent (timeIndependent_bench T) τ⟩

/-- Remark D.1, the Lipschitz constants of the linear benchmark and `ω ≡ 0`. -/
theorem rem_joint_admiss_lipschitz : APosteriori.PaperSpec.rem_joint_admiss_lipschitz.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n m d T _ _ _ G abar cbar Gbar β₁ β₂ σ₀ h₀ hβ₁ hβ₂
  have h23 := assumption23_bench_printed (ℱ := ℱ) (P := P) (T := T) (ν := ν) (G := G)
    (abar := abar) (cbar := cbar) (Gbar := Gbar) (σ₀ := σ₀) (h₀ := h₀) hβ₁ hβ₂
  have hL : benchLipPrinted G abar cbar Gbar β₁ β₂
      = max (max (β₁ * ‖GX G‖) (β₂ * ‖GX G‖))
        (max (|abar| + |cbar| * ‖GX G‖) (‖GX G‖ * max 1 |Gbar|)) := by
    unfold benchLipPrinted
    rw [max_assoc]
  rw [hL] at h23
  exact ⟨h23, assumptionC1_bench_max T,
    fun τ => timeModulus_eq_zero_of_timeIndependent (timeIndependent_bench T) τ⟩

/-- Appendix D.2, the hypotheses of the inventory benchmark. -/
theorem app_inventory_admissible : APosteriori.PaperSpec.app_inventory_admissible.{u, v} := by
  intro Ω mΩ ℱ P _ E _ ν _ _ n d T κ abar R Q Qbar QT QbarT σ₀ h₀ ξ₀ hn hT hR hQ hQbar hQT hQbarT
    hξm hξ
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hJ, h22, h23, h25, h31, hreg, hC1⟩ := inventory_assumptionsB (ℱ := ℱ) (P := P)
    (ν := ν) (κ := κ) (abar := abar) (σ₀ := σ₀) (h₀ := h₀) hT hR.le hQ hQbar hQT hQbarT hξm hξ
  refine ⟨hJ, h22, h23, h25, MVFBSDEJ.WellPosedness.System.rank_one_eq_min, ?_, h31, hC1, hreg⟩
  rw [MVFBSDEJ.WellPosedness.System.sMin_one, one_pow, inv_one]

/-- **The hypotheses of Remark D.1 hold** at `G = 1`, `ā = c̄ = 1/5`, `β₁ = β₂ = 1`, which meet
the determinant condition. -/
theorem rem_joint_admiss_hypotheses :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = min 1 1 ∧ (0 : ℝ) < 1
      ∧ (1 / 5 : ℝ) ^ 2 * (sMin (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2)⁻¹ / 4 < (1 + 1 / 5) * 1 :=
  ⟨rem_direct_benchmark_mono_hypotheses.1, rem_direct_benchmark_mono_hypotheses.2.1,
    rem_direct_benchmark_mono_hypotheses.2.2.2⟩

/-- **The hypotheses of the Lipschitz constants of Remark D.1 hold** at `n = m = 1`, `T = 1` and
`β₁ = β₂ = 1`. -/
theorem rem_joint_admiss_lipschitz_hypotheses :
    (0 : ℕ) < 1 ∧ (0 : ℕ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 := by
  norm_num

/-- **The hypotheses of the inventory admissibility hold** at `n = 1`, `T = R = Q = 1`,
`Q̄ = 4/5`, `Q_T = 9/10`, `Q̄_T = 7/10`. -/
theorem app_inventory_admissible_hypotheses :
    (0 : ℕ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 / 5 ∧ (0 : ℝ) < 9 / 10
      ∧ (0 : ℝ) < 7 / 10 := by
  norm_num

end APosteriori.Acceptance
