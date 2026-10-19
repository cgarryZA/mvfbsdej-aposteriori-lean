### B:prop:lawbridge, B:rem:lawplugin, B:sec:deepsolver: Dissertation.CoupledFBSDEJ.HVecCand.resYAt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9293c777a9e1777f0364f712742c8dac (pl-fp-v1:6aa95ad105a56949d2006c2b505a9c2196257532447638844ed68c2ac466bb15)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:45:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.resYAt

Paper notion: the cumulative backward residual path [B:eq:CY] with the interior generator
evaluated at a supplied law flow:
  C_i^Y(rho) = Y^_{i+1} - Y^_0 + sum_{j=0}^{i} ( f(t_j,Theta^_j,rho_j) tau - Z^_j dW_j
               - int_E U^_j(e) dNtilde_j(de) ) - M^_{i+1},   0 <= i <= N-1,
an R^m-valued random variable. Z^_j dW_j is the matrix-vector product (R^{m x d} times R^d);
the jump term is the compensated stochastic integral of the candidate's U^_j in L^2(nu;R^m) over
(t_j,t_{j+1}] x E; M^ is the candidate's orthogonal-martingale component (M^_0 = 0), entering
as -M^_{i+1}. Only f depends on the law argument. Alternatively a per-step defect
d_j^Y = Y^_{j+1} - Y^_j + f_j tau - Z^_j dW_j - int U^_j dNtilde_j - (M^_{j+1} - M^_j), summing to
C_i^Y since M^_0 = 0 (equivalence requires M^_0 = 0, which admissibility gives). In §8.2 scoring
sets M^ = 0. Signs: +f tau, -Z dW, -int U dN, -M. Note: the terminal residual
r_T^Y = Y^_N - g(X^_N, rho_N) is separate.
Comparison (verdict recorded 2026-10-19T03:42:14Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.resYAt
(Lean: Dissertation/Aposteriori/HVecPlugInBridge.lean:90-95)

Lean: resYAt rho i c omega = Y_{c,i+1} - Y_{c,0}
        + cum (j |-> D.tau * evalAtF C T rho j c omega - D.incr j (Z_{c,j}) omega) i.succ
        - M_{c,i+1} omega.
Against the reading:
* = Y^_{i+1} - Y^_0 + sum_{j=0}^{i} (f(t_j, Theta^_j, rho_j) tau - Z^_j dW_j - int U^_j dNtilde_j)
  - M^_{i+1}, coordinate c, with the cumulative (not per-step) form, the right indices (i+1, sum
  to j = i) and the right signs (+f tau, -Z dW, -int U dN, -M). OK.
* Only f depends on the law argument (evalAtF at rho_j, node time jT/N, node state at index j;
  unit 19). The candidate's integrand of coordinate c is the pair (Z_{c.,j}, U_{c,j}) in
  R^d (+)_2 L^2(nu) (HVecCand.Z c j), whose increment D.incr j is Z_{c.,j} . dW_j + int U_{c,j}
  dNtilde_j (L^2 stochastic integral; the candidate's integrands are adapted and L^2 by the
  HVecCand fields, so the junk branch of D.incr is never reached). OK.
* M^ is the candidate's admissible martingale (M_0 = 0 a.e., martingale, orthogonal to all
  increments), entering as -M^_{i+1}; the terminal residual Y^_N - g is separate (in EpiPlug). OK.
Representation choices: coordinatewise; Z and U packed as one integrand per backward coordinate;
step D.tau (= T/N in every consumer).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) One real path per backward coordinate c. (2) The candidate's Z^_j (row c) and U^_j (coordinate c)
are packed as one integrand (Z_{c.,j}, U_{c,j}) in R^d (+)_2 L^2(nu) and Z^_j dW_j + int U^_j dNtilde_j
is its single L^2 increment D.incr j (never the junk 0, since candidate integrands are adapted and
square integrable by the structure's fields). (3) Step D.tau, equal to T/N for the drivers used by
the consumers. None changes the meaning.
Disagreements with the author's review (shown 2026-10-19T03:44:55Z): none
