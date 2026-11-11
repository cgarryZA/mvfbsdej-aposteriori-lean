/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.PaperSpec.Sec8SNLValue

/-!
# The value recursion of the state-nonlinear benchmark: proofs

## Main statements

* `APosteriori.Acceptance.sec8_snl_value` — existence, uniqueness and the properties of the value
  recursion of §6.2.5.
* `APosteriori.Acceptance.sec8_snl_value_hypotheses` — the hypotheses hold at the printed
  `τ = 1/40`, `ν(E) = 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace APosteriori.Acceptance
open MVFBSDEJ APosteriori APosteriori.Acceptance

/-- §6.2.5: the value recursion of the state-nonlinear benchmark. -/
theorem sec8_snl_value : APosteriori.PaperSpec.sec8_snl_value := by
  intro N τ σ₀ h₀ lam hτ _ H Rec
  have hrec : Rec (snlVal σ₀ h₀ τ lam N) := ⟨snlVal_last N, snlVal_rec hτ N⟩
  refine ⟨⟨_, hrec, fun w hw => eq_snlVal hτ hw.1 hw.2⟩, fun v hv => ?_⟩
  obtain rfl : v = snlVal σ₀ h₀ τ lam N := eq_snlVal hτ hv.1 hv.2
  refine ⟨fun i => snlVal_good hτ N i, fun i => ?_⟩
  obtain ⟨hc, hm, C, hg⟩ := snlVal_good (σ₀ := σ₀) (h₀ := h₀) (lam := lam) hτ N i.succ
  obtain ⟨hHc, hHm, -⟩ := snlH_props (σ₀ := σ₀) (h₀ := h₀) (τ := τ) (lam := lam)
    (snlVal_good hτ N i.succ)
  exact ⟨integrable_snlH_integrand σ₀ h₀ τ lam hc hg, hHc, hHm,
    fun x => ⟨continuous_snlRes hHc x, strictAnti_snlRes hτ.le hHm x,
      tendsto_snlRes_atBot hτ.le hHm x, tendsto_snlRes_atTop hτ.le hHm x⟩,
    fun x₁ x₂ y h => snlRes_lt_snlRes hτ hHm h y⟩

/-- **The hypotheses of `sec8_snl_value` hold at the printed data**: `τ = T / N = 1/40 > 0` and
`λ = ν(E) = 1 ≥ 0`. -/
theorem sec8_snl_value_hypotheses : (0 : ℝ) < 1 / (40 : ℕ) ∧ (0 : ℝ) ≤ 1 := by
  norm_num

end APosteriori.Acceptance
