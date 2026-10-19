### B:prop:lawbridge, B:rem:lawplugin: Dissertation.CoupledFBSDEJ.HVecTuple.lawTerm
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a28eb204bd77a8e02ea0dd8eb7eb1951 (pl-fp-v1:88acbe17959e74a9fd772704bdf3a2ebfb1355659230155c87ca08609206cb18)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:33Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecTuple.lawTerm

Paper notion: the terminal law Law(X^_N) of the candidate's state at the terminal node, a
probability measure on R^n (in P2(R^n)), the law argument of g in r_T^Y = Y^_N - g(X^_N,
Law(X^_N)) and in Prop C.2's W_2(Law(X^_N), rho_N).
A faithful Lean definition: the pushforward of P under omega |-> X^_N(omega) (index N = the
terminal node, not N-1), a measure on R^n with its Borel sigma-algebra. Junk: Measure.map of a
non-measurable map is 0 -- harmless when X^_N is measurable. Must be the law of X^_N alone (the
paper's g takes P2(R^n)), not the law of the tuple.
Comparison (verdict recorded 2026-10-19T03:42:52Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.lawTerm
(Lean: Dissertation/Aposteriori/HVecPlugIn.lean:142-143)

Lean: lawTerm = lawP2 mu (xAt (Fin.last N)).
Against the reading: the law of X_N (terminal index N = Fin.last N) on R^n alone, as a P2 law; the
image measure since xAt is square integrable (memLp_xAt), so the Dirac junk branch of lawP2 is never
reached. Borel sigma-algebra of EuclideanSpace R (Fin n). This is the law argument of g and of
W_2(Law X^_N, rho_N).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:28Z): none
