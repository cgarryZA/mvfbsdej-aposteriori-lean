/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.NonAdmissibleCandidate
import APosteriori.Acceptance.Sec4

/-!
# The estimate of the abstract and of §1 for every square-integrable adapted candidate: refutations

At the benchmark instance of Theorem 4.1 (`APosteriori.Acceptance.sec4_hypotheses`), on a grid of
`N ≥ 2` steps at which Convention 3.1 holds and an exact discrete solution exists, the tuple with
the states and integrands of the exact solution and its martingale moved by one at the first
interior node is square integrable and adapted, has `Dπ = 0` and `Eπ ≥ 1`. Hence neither
`c Eπ ≤ Dπ` with `c > 0` nor `Eπ ≤ C_eff Dπ` holds for it, on any such grid however fine.

## Main statements

* `APosteriori.Acceptance.not_thm_discrete_printed` — (1.4) fails for some square-integrable
  adapted candidate.
* `APosteriori.Acceptance.not_thm_eff_printed` — its efficiency half fails for some
  square-integrable adapted candidate.
-/

open MeasureTheory ProbabilityTheory MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System
    MVFBSDEJ.WellPosedness.Spec APosteriori.WellPosedness.Spec MVFBSDEJ.WellPosedness.Enlarged

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori APosteriori.Spec

/-- (1.4) as printed in the abstract and §1, for every square-integrable adapted candidate, fails
at the benchmark of Theorem 4.1 on every grid of at least two steps. -/
theorem not_thm_discrete_printed : ¬ APosteriori.PaperSpec.thm_discrete_printed := by
  intro h
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, -, -, hJ, h22, h23, hG, h25,
    hN⟩ := sec4_hypotheses
  obtain ⟨τ₀, hτ₀, hall⟩ := h 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos 1
    one_pos L α β₁ β₂ 1 C ξ₀ hJ h22 h23 hG h25
  set N := N₀ + 2 + ⌈τ₀⁻¹⌉₊ with hNdef
  haveI : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr hNpos
  obtain ⟨h31, Θπ, hs, hf, hξ, -⟩ := hN N hτ (by omega)
  have hlt : (1 : ℝ) / N < τ₀ := by
    rw [div_lt_iff₀ hNpos]
    have h1 : τ₀⁻¹ ≤ (⌈τ₀⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈τ₀⁻¹⌉₊ : ℝ) + 1 ≤ N := by
      rw [hNdef]
      push_cast
      linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    have h3 : τ₀ * τ₀⁻¹ = 1 := mul_inv_cancel₀ hτ₀.ne'
    nlinarith
  obtain ⟨c, C', hc, hb⟩ := hall N hτ h31 hlt Θπ hs hf hξ
  obtain ⟨Mh, hM, hMm, hD0, hE⟩ := exists_dpiWith_eq_zero_le_epiWith (C := C) (T := 1)
    (show N ≠ 1 by omega) hs hf (fun a ω => ξ₀ ω a)
  have hE1 : (1 : ℝ) ≤ epiWith Θπ.cand Mh C 1 (fun a ω => ξ₀ ω a) := by
    simpa using hE
  have hcE := (hb Θπ.cand Mh hM hMm).1
  rw [hD0] at hcE
  nlinarith

/-- The efficiency half of (1.4) as printed in the abstract and §1, for every square-integrable
adapted candidate, fails at the benchmark of Theorem 4.1 on a grid of at least two steps. -/
theorem not_thm_eff_printed : ¬ APosteriori.PaperSpec.thm_eff_printed := by
  intro h
  obtain ⟨Ω, 𝒢₀, _, P, _, D, h𝒢₀, hind₀, ξ₀, C, L, α, β₁, β₂, N₀, -, -, hJ, h22, h23, hG, h25,
    hN⟩ := sec4_hypotheses
  set N := N₀ + 2 with hNdef
  haveI : NeZero N := ⟨by omega⟩
  have hτ : 0 < (1 : ℝ) / N := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  obtain ⟨h31, Θπ, hs, hf, hξ, -⟩ := hN N hτ (by omega)
  obtain ⟨Ceff, hb⟩ := h 𝒢₀ (Measure.dirac (0 : ℝ)) 1 1 1 P D h𝒢₀ hind₀ one_pos one_pos 1 one_pos
    L α β₁ β₂ 1 C ξ₀ hJ h22 h23 hG h25 N hτ h31 Θπ hs hf hξ
  obtain ⟨Mh, hM, hMm, hD0, hE⟩ := exists_dpiWith_eq_zero_le_epiWith (C := C) (T := 1)
    (show N ≠ 1 by omega) hs hf (fun a ω => ξ₀ ω a)
  have hE1 : (1 : ℝ) ≤ epiWith Θπ.cand Mh C 1 (fun a ω => ξ₀ ω a) := by
    simpa using hE
  have hcE := hb Θπ.cand Mh hM hMm
  rw [hD0, mul_zero] at hcE
  linarith

end APosteriori.Acceptance
