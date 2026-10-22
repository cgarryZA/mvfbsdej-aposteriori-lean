/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8Regularity
import APosteriori.BenchmarkContRate
import APosteriori.BenchmarkRegSq
import APosteriori.Prop66

/-!
# Path regularity of the linear benchmark, Proposition 6.2 of the a-posteriori paper: proofs

## Main statements

* `APosteriori.Acceptance.prop_benchreg_moduli` — for every solution in `𝒮` of the benchmark
  and any `σ`-finite mark measure, the state part of `Reg(τ)` is `O(τ)`, the integrand part
  `O(τ²)` and `Reg(τ) = O(τ)`.
* `APosteriori.Acceptance.prop_benchreg_continuous` — the first-order two-sided continuous
  estimate holds on every instance.
* `APosteriori.Acceptance.sec8_fine_reference` — every exact discrete solution of the
  benchmark is within `K τ` of the continuous solution in `Dc`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

open APosteriori APosteriori.Spec MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System MVFBSDEJ.WellPosedness.Enlarged
        APosteriori.CoupledFBSDEJ

universe u v w

/-- Proposition 6.2, the moduli of the linear benchmark: `Reg(τ) = O(τ)` with an `O(τ²)`
integrand part. -/
theorem prop_benchreg_moduli : APosteriori.PaperSpec.prop_benchreg_moduli.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ _ _ T hT G abar cbar Gbar β₁ β₂ σ₀ h₀ ξ₀ _ hβ₁
    hβ₂ _ _ _ _ X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  obtain ⟨CR, hCR, hreg⟩ := SolutionSEnl.reg_bench_le hβ₁.le hβ₂ h hT
  obtain ⟨CI, hCI, hI⟩ := SolutionSEnl.regIntegrand_bench_le_sq hβ₁.le hβ₂ h hT
  exact ⟨CR, CI, CR, hCR.lt_top, hCI.lt_top, hCR.lt_top, fun N =>
    ⟨le_self_add.trans (hreg N), hI N, hreg N⟩⟩

/-- Proposition 6.2, the first-order continuous-time estimate for the linear benchmark. -/
theorem prop_benchreg_continuous : APosteriori.PaperSpec.prop_benchreg_continuous.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT G abar cbar Gbar β₁ β₂ σ₀ h₀ hG hβ₁
    hβ₂ hβ₂m _ hGbar hdet ξ₀ hξm hξ X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  obtain ⟨KR, -, -, hcK, hK, hmain⟩ := bench_contRate D h𝒢₀ hind₀ hm.ne' hn.ne' hT hG hβ₁ hβ₂ hβ₂m
    hGbar hdet hξm hξ h
  exact ⟨_, _, _, benchRateMesh_pos (ν := ν) (d := d) (Gbar := Gbar) hm.ne' hn.ne' hT.le hG hβ₁
      hβ₂ hβ₂m hdet,
    thm67LowConst_pos _ hT.le, hcK, hK, fun N _ hτ hτs Θ => hmain N hτ hτs.le Θ⟩

/-- §6.1.1, the exact fine Euler reference is within `O(τ)` of the continuous affine solution
in the continuous error `Dc`. -/
theorem sec8_fine_reference : APosteriori.PaperSpec.sec8_fine_reference.{u, v, w} := by
  intro Ω 𝒢₀ mΩ E _ ν _ _ n m d P _ D h𝒢₀ hind₀ hn hm T hT G abar cbar Gbar β₁ β₂ σ₀ h₀ hG hβ₁
    hβ₂ hβ₂m _ hGbar hdet ξ₀ hξm hξ X Y Z U hsol
  obtain ⟨γ, h⟩ := hsol
  obtain ⟨hJ, -, h23, h25, -, h64, -⟩ := bench_assumptionsB (ℱ := enlJoint 𝒢₀ D h𝒢₀) (P := P)
    (σ₀ := σ₀) (h₀ := h₀) hT hG hβ₁ hβ₂ hβ₂m hGbar hdet 0
  have hLa := lipInterior_iff_diagonalLipschitzH.mp h23.interior
  obtain ⟨CR, hCR, hreg⟩ := SolutionSEnl.reg_bench_le hβ₁.le hβ₂ h hT
  have hM := freezeMoment_lt_top h
  set Lb := max (benchLip (d := d) ν G abar cbar β₁ β₂) (benchLipT G Gbar) with hLb
  set b₁ := min β₁ (benchFloor G abar cbar β₁ β₂) with hb₁
  set b₂ := min β₂ (benchFloor G abar cbar β₁ β₂) with hb₂
  refine ⟨benchRateMesh ν d G abar cbar Gbar β₁ β₂ T,
    (3 * prop66Const G Lb T 1 b₁ b₂ (freezeMoment P ν T X Y Z U) + 2) * CR,
    benchRateMesh_pos (Gbar := Gbar) hm.ne' hn.ne' hT.le hG hβ₁ hβ₂ hβ₂m hdet,
    ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
      (prop66Const_lt_top _ _ _ _ _ _ hM), by norm_num⟩) hCR.lt_top, ?_⟩
  intro N _ hτ hτs Θπ hs hf hξ'
  have hN := nodeHyps_of_assumptions hT hJ h23 h25 h64 N
  have h66 := Dpi_sampledCand_le h hτ hG hm.ne' hn.ne' h25.constants hN hJ hLa
    (hτs.le.trans apostMesh_le_meshOfRank) hs hf hξ'
  rw [timeModulus_eq_zero_of_timeIndependent (timeIndependent_bench T), zero_pow two_ne_zero,
    zero_add] at h66
  have hc := contErr_le h hτ Θπ.cand
  rw [HVecCand.Dpi_comm] at hc
  calc contErr T X Y Z U Θπ.cand
      ≤ 3 * (prop66Const G Lb T 1 b₁ b₂ (freezeMoment P ν T X Y Z U)
          * reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U)
        + 2 * reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U := hc.trans (by gcongr)
    _ = (3 * prop66Const G Lb T 1 b₁ b₂ (freezeMoment P ν T X Y Z U) + 2)
          * reg (enlJoint 𝒢₀ D h𝒢₀) P ν T N X Y Z U := by ring
    _ ≤ (3 * prop66Const G Lb T 1 b₁ b₂ (freezeMoment P ν T X Y Z U) + 2)
          * (CR * ENNReal.ofReal (T / N)) := by gcongr; exact hreg N
    _ = _ := by ring

end APosteriori.Acceptance
