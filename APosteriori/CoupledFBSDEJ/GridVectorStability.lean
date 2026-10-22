/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import APosteriori.CoupledFBSDEJ.GridHalves
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import APosteriori.CoupledFBSDEJ.GridStabilityB

/-!
# The rank conditions on the coupling matrix

The rank closure of coefficient-perturbation stability (Proposition 3.5) in the vector-valued
model, with `n` forward and `m` backward coordinates, uses the inequalities of Assumption 2.4 on
the coupling matrix `G`: `|v|² ≤ c_G |Gᵀv|²` in Case A (`n ≥ m`) and `|x|² ≤ c_G |Gx|²` in Case B
(`m ≥ n`).

## Main definitions

* `VecTuple.RankA`, `VecTuple.RankB` — the two rank inequalities of Assumption 2.4.
-/

namespace APosteriori.CoupledFBSDEJ
open APosteriori

open MeasureTheory ProbabilityTheory APosteriori.OneStep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {N d : ℕ}

namespace VecTuple
open APosteriori

variable {Θ' pert}

/-! ### The coupling matrix -/

section Matrix

variable {n m : ℕ}

/-- Case A of Assumption 2.4 (`n ≥ m`): `Gᵀ` is injective with `|v|² ≤ c_G |Gᵀv|²`. -/
def RankA (G : Matrix (Fin m) (Fin n) ℝ) (cG : ℝ) : Prop :=
  ∀ v : Fin m → ℝ, ∑ c, v c ^ 2 ≤ cG * ∑ a, (∑ c, G c a * v c) ^ 2

/-- Case B of Assumption 2.4 (`m ≥ n`): `G` is injective with `|x|² ≤ c_G |Gx|²`. -/
def RankB (G : Matrix (Fin m) (Fin n) ℝ) (cG : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, ∑ a, x a ^ 2 ≤ cG * ∑ c, (∑ a, G c a * x a) ^ 2

end Matrix

end VecTuple

end APosteriori.CoupledFBSDEJ
