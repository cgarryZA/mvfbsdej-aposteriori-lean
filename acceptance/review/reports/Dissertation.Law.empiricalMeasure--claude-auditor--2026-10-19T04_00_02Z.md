### B:eq:training-backward-bound, B:rem:lawplugin, B:sec8:training-bound: Dissertation.Law.empiricalMeasure
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9aa984bd2a26c30a5397c48a2bf328b4 (pl-fp-v1:db30f3a650e2b059e701d4ed3b8ac60bd956f130a26f31d307ed5d9d84bd208c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:19Z):
Reading for def:Dissertation.Law.empiricalMeasure (claims B:eq:training-backward-bound,
B:rem:lawplugin, B:sec8:training-bound).

Paper notion: the (training- or pilot-batch) empirical law (1/K) Σ_{k=1}^K δ_{x_k} of K sample
points (multiplicity counted), K >= 1; for a sample of random variables, the random measure
ω ↦ (1/K) Σ δ_{ξ_k(ω)}. A faithful Lean definition: empiricalMeasure x = (K : ℝ≥0∞)^{-1} •
Σ_k Measure.dirac (x k) (or an equivalent normalised sum), with K = cardinality of the index set.
Edge cases: K = 0 (zero measure, Lean's 0^{-1}·0 = 0) must not be used where a probability
measure is required (either excluded by the index type or by the propositions that use it);
weights must be 1/K; multiplicities kept.
Comparison (verdict recorded 2026-10-19T03:50:13Z):
Comparison for def:Dissertation.Law.empiricalMeasure (Law/Empirical.lean:31-33).

Lean: empiricalMeasure (x : Fin B → E) := (B : ℝ≥0∞)⁻¹ • Σ_b δ_{x_b}.
Against my reading: weights 1/B with B the cardinality of the index set ✔; sum of Diracs over Fin B,
multiplicities kept ✔. Edge case B = 0: ⊤ • 0 = 0, the zero measure — outside the paper's notion
(a batch is never empty); every proposition that uses it (eq_training_backward_bound,
sec8_training_bound via TrainBatch, and P2.empirical in rem_lawplugin_no_dimension_free_rate)
carries [NeZero B], and isProbabilityMeasure_empiricalMeasure needs NeZero B, so the junk value is
never used as a law. For a random sample, the user applies it pointwise in ω (the random measure).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): none
