### B:eq:training-backward-bound, B:rem:lawplugin, B:sec8:training-bound: Dissertation.Law.P2.empirical
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ec3c214583fd079641db5cae150eeb9a (pl-fp-v1:0750f1f75ab08a696df14e027434ba60f6f0b7dd0489981d7ac8291bfa75e4e7)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for def:Dissertation.Law.P2.empirical (claims B:eq:training-backward-bound,
B:rem:lawplugin, B:sec8:training-bound).

Paper notion: the empirical law of a finite sample (training batch, pilot batch): for points
x_1, ..., x_K (K >= 1) of a space A (R^n, or H), the probability measure
   μ_K = (1/K) Σ_{k=1}^K δ_{x_k},
as an element of P_2(A) (finite support, hence finite second moment), e.g. ρ̂_N, the training
batch empirical law of X_N, and μ̂_i of the interior tuple; the "empirical particle mean" is its
mean. A faithful Lean definition: P2.empirical x = the bundled P_2 element whose measure is
(1/K) Σ δ_{x_k}, for a nonempty index set (K >= 1 enforced, e.g. Fin (K+1) or a NeZero / Nonempty
hypothesis). Edge cases: K = 0 would give the zero measure (not a probability measure), so it
must be excluded; repeated points counted with multiplicity (sum of Diracs, not the uniform
measure on the set of distinct values); the weight 1/K (not 1); measurability of singletons.
Comparison (verdict recorded 2026-10-19T03:49:49Z):
Comparison for def:Dissertation.Law.P2.empirical (Law/Empirical.lean:52-60).

Lean: for B ≥ 1 ([NeZero B]) points x : Fin B → E, the P2 element with law empiricalMeasure x =
(B)⁻¹ • Σ_b δ_{x_b}, a probability measure (isProbabilityMeasure_empiricalMeasure) of finite second
moment ((1/B) Σ ‖x_b‖² < ∞).
Against my reading: (1/K) Σ δ_{x_k} as an element of P₂ ✔; nonempty index enforced by NeZero B ✔
(no zero-measure junk); weight 1/B ✔; sum of Diracs indexed by Fin B keeps multiplicities ✔;
OpensMeasurableSpace E makes the Diracs and the norm measurable ✔.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:23Z): none
