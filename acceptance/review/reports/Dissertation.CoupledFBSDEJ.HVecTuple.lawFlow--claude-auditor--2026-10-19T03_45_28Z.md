### B:prop:lawbridge, B:rem:lawplugin: Dissertation.CoupledFBSDEJ.HVecTuple.lawFlow
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 21ecf2b3a608dd1ee7cd3db534d6e8f1 (pl-fp-v1:aa9d0f8e1dd72fcb81b4370b80f98d532df937e0a1bc619e082f0591247652dd)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:28Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecTuple.lawFlow

Paper notion: the candidate's own interior-tuple law flow mu^_i := Law(X^_i, Y^_i, Z^_i, U^_i)
(§3.4, body.tex ~570; Prop C.2: "Since Z^_i and U^_i are defined only for i<N, the interior-tuple
law mu^_i is likewise defined only for i<N"), a probability measure on
H = R^n x R^m x R^{m x d} x L^2(nu;R^m), in P2(H) for a square-integrable candidate.
A faithful Lean definition: for i < N, the pushforward of P under omega |-> Theta^_i(omega) in H
(Measure.map), i.e. the JOINT law of the four components (not the product of marginals, not the
law of X only), as a measure on H with H's Borel sigma-algebra. Edge cases: Measure.map of a
non-(AE)measurable map is the zero measure in Mathlib (junk) -- harmless if the tuple is
measurable (adapted); for i >= N any value is outside the paper and must not be used. If the
law is represented as a ProbabilityMeasure or a P2 element, the second-moment condition holds
for square-integrable tuples.
Comparison (verdict recorded 2026-10-19T03:42:52Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.lawFlow
(Lean: Dissertation/Aposteriori/HVecPlugIn.lean:139-140)

Lean: lawFlow i = lawP2 mu (nodeState i), i : Fin N.
Against the reading: the joint law of the node state Theta_i = (X_i, Y_i, Z_i, U_i) in
H = R^n x R^m x R^{m x d} x L^2(nu; R^m) (not a product of marginals, not the law of X only), as a
P2 law; only for i < N (Fin N), as the paper requires. lawP2 is the image measure mu.map Theta_i
when Theta_i is in L^2 and the Dirac mass at 0 otherwise (LawP2.lean:69); the junk branch is never
reached because the node state of every HVecTuple is square integrable (memLp_nodeState,
HVecNodeState.lean:182). The sigma-algebra on H is the product of the Borel sigma-algebras
(lpMeasurableSpace = borel on L^2(nu)), the Borel sigma-algebra of H. Z_i, U_i are assembled from the
per-coordinate integrands by an isometry, so this is the law of the paper's tuple.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:22Z): none
