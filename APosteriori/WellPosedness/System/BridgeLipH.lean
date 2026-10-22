/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.BridgeLip
import MVFBSDEJ.WellPosedness.System.DiagonalLipschitzH
import APosteriori.WellPosedness.System.Tuple
import APosteriori.WellPosedness.Stability.Sub

/-!
# The coupling bound (2.8) for the Hilbert-norm `W₂`

Statement and equation numbers refer to the well-posedness paper at `f598204`.

For square-integrable random tuples `Θ, Θ'` on one probability space, the 2-Wasserstein distance
of the Hilbert norm of the tuple space satisfies the coupling bound (2.8),

`W₂(Law Θ, Law Θ')² ≤ 𝔼 (|δX|² + |δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)})`,

the bound through which the computation (4.9) gives the expected Lipschitz bound (3.2).

## Main statements

* `ofReal_w2H_lawP2_sq_le` — the coupling bound (2.8) for the Hilbert norm, as a lower integral.
-/

open MeasureTheory Filter WithLp MVFBSDEJ.Law
open scoped NNReal ENNReal

namespace APosteriori.WellPosedness.System
open MVFBSDEJ APosteriori MVFBSDEJ.WellPosedness APosteriori.WellPosedness
    MVFBSDEJ.WellPosedness.System APosteriori.WellPosedness.System

open MVFBSDEJ.WellPosedness.BrownianPoisson MVFBSDEJ.WellPosedness.Stability
    APosteriori.WellPosedness.Stability

universe u v w

/-! ### The coupling bound for the Hilbert norm -/

section Coupling

variable {HX HY HZY HUY : Type*} [NormedAddCommGroup HX] [InnerProductSpace ℝ HX]
  [NormedAddCommGroup HY] [InnerProductSpace ℝ HY] [NormedAddCommGroup HZY]
  [InnerProductSpace ℝ HZY] [NormedAddCommGroup HUY] [InnerProductSpace ℝ HUY]
  [MeasurableSpace HX] [MeasurableSpace HY] [MeasurableSpace HZY] [MeasurableSpace HUY]
  [BorelSpace HX] [BorelSpace HY] [BorelSpace HZY] [BorelSpace HUY]
  [SecondCountableTopology HX] [SecondCountableTopology HY] [SecondCountableTopology HZY]
  [SecondCountableTopology HUY]

/-- **The coupling bound (2.8) for the Hilbert norm, as a lower integral.** For square-integrable
random tuples `Θ, Θ'` on one probability space,
`W₂(Law Θ, Law Θ')² ≤ ∫⁻ (‖δX‖² + ‖δY‖² + ‖δZ‖² + ‖δU‖²) dP`, with `W₂` for the Hilbert norm. -/
theorem ofReal_w2H_lawP2_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ Θ' : Ω → Tuple HX HY HZY HUY} (hΘ : MemLp Θ 2 P)
    (hΘ' : MemLp Θ' 2 P) :
    ENNReal.ofReal (w2H (lawP2 P Θ) (lawP2 P Θ') ^ 2)
      ≤ ∫⁻ ω, ENNReal.ofReal (channelSq (Θ ω - Θ' ω)) ∂P := by
  have hL : MemLp (fun ω => toL2 (Θ ω - Θ' ω)) 2 P :=
    (hΘ.sub hΘ').of_le_mul (c := 2)
      (continuous_toL2.comp_aestronglyMeasurable (hΘ.sub hΘ').aestronglyMeasurable)
      (ae_of_all _ fun ω => norm_toL2_le _)
  have hint : Integrable (fun ω => channelSq (Θ ω - Θ' ω)) P := by
    have h := hL.integrable_norm_pow two_ne_zero
    simp only [norm_toL2_sq] at h
    exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω => channelSq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (w2H_lawP2_sq_le hΘ hΘ')

end Coupling

end APosteriori.WellPosedness.System
