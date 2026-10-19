/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Dissertation.WellPosedness.System.HilbertLipschitz
import Mathlib.MeasureTheory.Measure.Support

/-!
# Imports for expected and pointwise monotonicity

This module declares nothing. It collects the Hilbert-norm Lipschitz bounds of the tuple space
and Mathlib's variances and supports of measures, for the modules that compare the diagonal
monotonicity of Assumption 2.5, imposed in expectation, with its pointwise form.
-/

open MeasureTheory Filter Dissertation.Law
open scoped ENNReal Topology
