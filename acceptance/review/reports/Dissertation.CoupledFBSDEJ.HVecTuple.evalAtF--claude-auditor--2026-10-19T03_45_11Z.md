### B:prop:lawbridge, B:rem:lawplugin, B:sec:deepsolver: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtF
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b775299faa2a05d0906c7bd0a65457e5 (pl-fp-v1:1b73fd86353ff3426e00b13a55cf9d3f0fb0e42cc3753925fc235c7aeed2463d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:11Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalAtF

Paper notion: node evaluation of the generator along a tuple at a supplied law:
  f^_i = f(t_i, X^_i, Y^_i, Z^_i, U^_i, mu), t_i = i tau, mu = mu^_i (own law) or rho_i (plug-in),
an R^m-valued random variable. A faithful Lean definition: omega |-> f(t_i, Theta_i(omega), mu)
with correct node time, same-index components and the given measure argument (full-tuple law in
P2(H)). Same caveats as for evalAtB.
Comparison (verdict recorded 2026-10-19T03:42:51Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalAtF
(Lean: Dissertation/Aposteriori/HVecPlugIn.lean:159-161)

Lean: evalAtF C T rho i c omega = C.f (gridPt T N i) (nodeState i omega) (rho i) c.
Against the reading: f(t_i, Theta_i(omega), rho_i), coordinate c, node time iT/N, same-index node
state in H, supplied law rho_i in P2(H) (rho = lawFlow gives the own-law evaluation,
evalF_eq_evalAtF). The coordinate c is a trivial representation of the R^m-valued value.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:45:06Z): none
