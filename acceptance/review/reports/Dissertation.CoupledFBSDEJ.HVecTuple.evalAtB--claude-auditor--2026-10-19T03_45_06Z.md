### B:prop:lawbridge, B:rem:lawplugin, B:sec:deepsolver: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtB
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 87e83fb00dc4ff76344cf4337b6281e9 (pl-fp-v1:d5da967d281e128b2534a2e6967d46cd6cf250800c82441b1a2681c668bc26fb)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:06Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalAtB

Paper notion: the node evaluation of the drift along a tuple at a supplied law:
  b^_i = b(t_i, X^_i, Y^_i, Z^_i, U^_i, mu)  with t_i = i tau,
where mu is either the candidate's own tuple law mu^_i (population estimator) or a plug-in rho_i
(Prop C.2), an R^n-valued random variable (pointwise in omega: b applied to the point
Theta^_i(omega) in H and the deterministic measure argument). Coefficients are deterministic
Borel maps on [0,T] x H x P2(H) evaluated at nodes (Convention 3.1). A faithful Lean definition:
omega |-> b(t_i, (X_i(omega), Y_i(omega), Z_i(omega), U_i(omega)), mu) with the right node time
t_i = i*tau (tau = T/N), the four components of the tuple at the SAME index i, and the law
argument as given. Must not evaluate at t_{i+1}, at mixed indices, or at the law of X only
(unless the state-law specialisation is intended). For U^_i an L^2(nu)-valued random variable
(a.e. class pointwise), the point is the class u in L^2(nu).
Comparison (verdict recorded 2026-10-19T03:42:51Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalAtB
(Lean: Dissertation/Aposteriori/HVecPlugIn.lean:147-149)

Lean: evalAtB C T rho i a omega = C.b (gridPt T N i) (nodeState i omega) (rho i) a.
Against the reading: the drift b(t_i, X_i, Y_i, Z_i, U_i, rho_i), coordinate a, with
t_i = gridPt T N i = i T/N; nodeState i omega = (X_i, Y_i, Z_i, U_i)(omega) in H, all four
components at the same index i (xAt i.castSucc, yAt i.castSucc, zuAt i), Z_i and U_i assembled
from the per-coordinate integrands by the isometry integrandCoordEquiv (row c of Z, coordinate c of
U); the law argument is the supplied full-tuple law rho_i in P2(H) (rho = lawFlow gives the
candidate's own law, evalB_eq_evalAtB). Deterministic coefficient map evaluated pointwise in
omega. The coordinate a is a trivial representation (the vector is (evalAtB ... a)_a).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:01Z): none
