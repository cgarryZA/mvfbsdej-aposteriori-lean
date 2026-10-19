### B:prop:lawbridge, B:rem:lawplugin, B:sec:deepsolver: Dissertation.CoupledFBSDEJ.HVecTuple.evalAtS
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 749106ba2b6386f05359e3a9d35151c9 (pl-fp-v1:67a435a3e69e4986492e3d1fae065b5672e2e15be78da49ef61a9ca63ab740f0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalAtS

Paper notion: node evaluation of the diffusion coefficient along a tuple at a supplied law:
  sigma^_i = sigma(t_i, X^_i, Y^_i, Z^_i, U^_i, mu) in R^{n x d}, t_i = i tau,
mu = mu^_i or rho_i. A faithful Lean definition: omega |-> sigma(t_i, Theta_i(omega), mu), with the
same caveats as evalAtB (node time, same index, given law). It is then multiplied by dW_i
(matrix-vector product) in C^X.
Comparison (verdict recorded 2026-10-19T03:42:52Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecTuple.evalAtS
(Lean: Dissertation/Aposteriori/HVecPlugIn.lean:151-157)

Lean: evalAtS C T rho i a omega = integrandCoordEquiv nu (Fin n) (Fin d)
   (toLp 2 (C.sigma (gridPt T N i) (nodeState i omega) (rho i),
            C.h     (gridPt T N i) (nodeState i omega) (rho i))) a
 in R^d (+)_2 L^2(nu).
Against the reading: my reading took evalAtS to be sigma alone; the Lean packs the diffusion and
the jump coefficient of forward coordinate a into one integrand: integrandCoordEquiv sends
(sigma, h) in R^{n x d} (+)_2 L^2(nu; R^n) to ((sigma_{a.}, h_a))_a (row a of sigma, coordinate a of
h; integrandCoordEquiv_apply, TupleCoords.lean:214-226), a linear isometry. Both are evaluated at
node time iT/N, at the same-index node state, with the supplied law rho_i. Its increment
D.incr i (evalAtS ...) is then sigma_{a.}(t_i,...) dW_i + int h_a(t_i,...,e) dNtilde_i(de), i.e.
the paper's sigma_i dW_i + int h_i dNtilde_i in coordinate a. So the object is the paper's pair
(sigma_i, h_i) at the plug-in law, in coordinates. Own-law case: evalS_eq_evalAtS.
Representation choice (harmless): sigma and h are combined into the single integrand
(sigma_{a.}, h_a) of the Levy driver per forward coordinate, via an isometry; the paper's sigma and h
are recovered as its two components.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — evalAtS is not sigma alone: it is the pair (sigma_{a.}, h_a)(t_i, Theta_i, rho_i) in R^d (+)_2 L^2(nu)
(row a of sigma, coordinate a of h), obtained from (sigma, h) by the linear isometry
integrandCoordEquiv, because the drivers integrate a combined Brownian-jump integrand. The paper's
sigma_i and h_i at the plug-in law are its two components, and its increment is
sigma_{a.} dW_i + int h_a dNtilde_i; nothing is lost.
Disagreements with the author's review (shown 2026-10-19T03:45:17Z): none
