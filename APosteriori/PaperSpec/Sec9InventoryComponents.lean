/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.HVecBare
import APosteriori.EnlGridDrivers

/-!
# §7 of the a-posteriori paper: the components of the true error of the inventory candidates

Statement and equation numbers refer to the a-posteriori paper at `4fe69c21`. The figure of the
inventory true-error components splits `Dπ` of (1.2) into `D_X + D_Y + D_Z + D_U + D_M`, the five
terms of (1.2) in order, and for the inventory candidates evaluates the last two: the jump
integrands do not depend on the mark, so `D_U = ∑ᵢ τ ν(E) 𝔼|Ûᵢ − Uᵢ^π|²`, and `D_M = 0` since
`M̂ = M^π = 0`.

## Main definitions

* `APosteriori.PaperSpec.sec9_inventory_components` — the split and the two components.
-/

open MeasureTheory ProbabilityTheory

namespace APosteriori.PaperSpec
open MVFBSDEJ APosteriori APosteriori.PaperSpec

open APosteriori.CoupledFBSDEJ APosteriori

universe u v w

/-- §7, the components of the true error of the inventory candidates ("`Dπ = D_X + D_Y + D_Z +
D_U + D_M` as in (1.2) … The jump term is `D_U = ∑ᵢ τ ν(E) 𝔼|Ûᵢ − Uᵢ^π|²`; `D_M = 0` since
`M̂ = M^π = 0`"). In the standing setting with a finite mark measure `ν`, on the grid `τ = T / N`,
for two candidates whose jump integrands are constant in the mark, `Ûᵢ(e) = ûᵢ` and
`Uᵢ^π(e) = uᵢ^π`, and whose orthogonal martingales vanish: `Dπ` is the sum of the five terms of
(1.2), with `D_U = ∑ᵢ τ ν(E) ∑_c 𝔼|û_{c,i} − u^π_{c,i}|²`, and `D_M = 0`. The hypotheses on
the integrands and martingales are pointwise in `ω`; a candidate meeting them almost surely, such
as the exact inventory solution, has a version meeting them everywhere with the same `Dπ`. -/
def sec9_inventory_components : Prop :=
  ∀ {Ω : Type u} (𝒢₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {E : Type v}
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated E]
    (n m d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν) (h𝒢₀ : 𝒢₀ ≤ mΩ)
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) (T : ℝ) (N : ℕ) [NeZero N] (hτ : 0 < T / N)
    (Θ Θ' : HVecCand (levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ hτ N) n m)
    (u u' : Fin m → Fin N → Ω → ℝ),
    (∀ c i ω, (Θ.Z c i ω).snd = Lp.const 2 ν (u c i ω)) →
    (∀ c i ω, (Θ'.Z c i ω).snd = Lp.const 2 ν (u' c i ω)) →
    (∀ c k, Θ.M c k = 0) → (∀ c k, Θ'.M c k = 0) →
    let DX := Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ a, ∫ ω, (Θ.X a k ω - Θ'.X a k ω) ^ 2 ∂P)
    let DY := Finset.univ.sup' Finset.univ_nonempty
      (fun k => ∑ c, ∫ ω, (Θ.Y c k ω - Θ'.Y c k ω) ^ 2 ∂P)
    let DZ := ∑ i, T / N * ∑ c, ∫ ω, ‖(Θ.Z c i ω - Θ'.Z c i ω).fst‖ ^ 2 ∂P
    let DU := ∑ i, T / N * (ν Set.univ).toReal * ∑ c, ∫ ω, (u c i ω - u' c i ω) ^ 2 ∂P
    let DM := ∑ c, ∫ ω, (Θ.M c (Fin.last N) ω - Θ'.M c (Fin.last N) ω) ^ 2 ∂P
    Θ.Dpi Θ' = DX + DY + DZ + DU + DM ∧ DM = 0

end APosteriori.PaperSpec
