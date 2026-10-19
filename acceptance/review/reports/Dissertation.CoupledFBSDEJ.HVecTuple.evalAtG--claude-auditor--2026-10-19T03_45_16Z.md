### B:prop:lawbridge, B:rem:lawplugin, B:sec:deepsolver: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtG
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a1334671f10100091c60ef7e52ab1933 (pl-fp-v1:04b421ac87a8b2a4c7563ff7c5aaf80e10118bde1aa38988f8232ccd0cb0f142)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:16Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalAtG

Paper notion: if G refers to the terminal datum: g evaluated at the terminal state and a supplied
terminal law,
  g(X^_N, rho_N)  (rho_N = Law(X^_N) for the population estimator, or the plug-in rho_N in
  P2(R^n)), an R^m-valued random variable, used in r_T^Y = Y^_N - g(X^_N, rho_N).
(If instead the Lean name's "G" stands for the jump coefficient h (e.g. "gamma"), the notion is
h(t_i, Theta^_i, ., mu) in L^2(nu;R^n) at node i with the supplied law.) A faithful Lean
definition: omega |-> g(X_N(omega), rho) with the state at the terminal index N (not N-1) and a
law on R^n (the state space), not on H. Edge: the terminal law argument is the law of X^_N
only (paper: "at the terminal node the sole law argument is Law(X^_N) in g").
Comparison (verdict recorded 2026-10-19T03:42:51Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalAtG
(Lean: Dissertation/Aposteriori/HVecPlugIn.lean:163-165)

Lean: evalAtG C rho c omega = C.g (xAt (Fin.last N) omega) rho c.
Against the reading: "G" is the terminal datum g (my reading's first alternative):
g(X_N(omega), rho_N), coordinate c, with the state at the terminal index N (Fin.last N, not N-1)
and a law rho_N in P2(R^n) on the state space (not on H), as the paper requires ("at the terminal
node the sole law argument is Law(X^_N) in g"); rho = lawTerm gives the own-law evaluation
(evalG_eq_evalAtG). Coordinate c is a trivial representation.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:11Z): none
