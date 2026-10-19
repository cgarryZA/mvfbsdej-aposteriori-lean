### B:prop:lawbridge, B:rem:lawplugin, B:sec:deepsolver: Dissertation.CoupledFBSDEJ.HVecCand.resXAt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 2e88b04073157b920f9e132611d58174 (pl-fp-v1:847c7f9c28518e3bc3e253147b6204f5bdd2638257aed6cf6d161041ed8b6c11)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:58Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecCand.resXAt

Paper notion: the forward residual of the candidate with the interior coefficients evaluated at a
supplied law flow (plug-in) -- the cumulative forward residual path of Def 3.x [B:eq:CX]
  C_i^X(rho) = X^_{i+1} - X^_0 - sum_{j=0}^{i} ( b(t_j,Theta^_j,rho_j) tau + sigma(t_j,Theta^_j,rho_j)
               dW_j + int_E h(t_j,Theta^_j,e,rho_j) dNtilde_j(de) ),   0 <= i <= N-1,
as a random variable (an R^n-valued function of omega, or its L^2 class). "At" suggests the law
argument is a parameter: with rho_j = mu^_j it is the population C_i^X, with rho_j = pilot law it
is the plug-in residual (§8.2: C_i^X = 0 analytically when the same frozen law propagates X^).
Alternatively the Lean may define the per-step defect
  d_j^X(rho) = X^_{j+1} - X^_j - ( b_j tau + sigma_j dW_j + int h_j dNtilde_j )
with C_i^X = sum_{j<=i} d_j^X; that is equivalent provided the consumer sums it.
Requirements: t_j = j tau; dW_j the Brownian increment over (t_j, t_{j+1}]; the jump term the
compensated-Poisson stochastic integral of the F_{t_j}-measurable L^2(nu;R^n)-valued integrand
e |-> h(t_j, Theta^_j(omega), e, rho_j) over (t_j, t_{j+1}] x E (an L^2 limit, not a pathwise sum,
for infinite nu); sign conventions as displayed; index i+1 vs i correct.
Comparison (verdict recorded 2026-10-19T03:41:59Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HVecCand.resXAt
(Lean: Dissertation/Aposteriori/HVecPlugInBridge.lean:83-88)

Lean: resXAt rho i a omega = X_{a,i+1} - X_{a,0}
        - cum (j |-> D.tau * evalAtB C T rho j a omega + D.incr j (evalAtS C T rho j a) omega) i.succ,
for i : Fin N (i in {0,...,N-1}), forward coordinate a.
Against the reading:
* Cumulative form: cum F i.succ = sum_{j < i+1} F j = sum_{j=0}^{i} F j (GridEfficiency.lean:46,
  cum_succ), so this is X^_{i+1} - X^_0 - sum_{j<=i} (b_j tau + sigma_j dW_j + int h_j dNtilde_j),
  coordinate a, exactly C_i^X(rho) with index i+1 on X and the sum up to j = i. OK.
* b_j = evalAtB = b(gridPt T N j, Theta^_j, rho_j)_a: node time jT/N, node state at the same
  index j, law rho_j (unit 18). OK.
* The noise term is D.incr j applied to evalAtS = (sigma_{a.}, h_a)(t_j, Theta^_j, rho_j) in
  R^d (+)_2 L^2(nu) (unit 21): at a Levy driver the step's increment is the L^2 (continuous linear)
  extension of 1_B (z,u) |-> 1_B (z . dW_j + int_E u dNtilde_j), B in F_j, i.e. the L^2 stochastic
  integral over (t_j, t_{j+1}] -- not a pathwise sum, so sigma-finite infinite nu is fine. Its value
  is an F_{j+1}-measurable representative; off adapted L^2 integrands D.incr returns 0 (junk),
  unreachable when the coefficient values are adapted and square integrable (consumers' hypotheses).
  OK.
* Step size D.tau: equals T/N for the drivers used by the consumers. Signs as in (3.x). OK.
Representation choices: coordinatewise (one real path per forward coordinate a); Brownian and
jump parts combined into one integrand/increment; step size taken from the drivers; junk 0 for the
increment of a non-adapted or non-L^2 integrand.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) One real path per forward coordinate a (C_i^X = (resXAt rho i a)_a). (2) sigma_j dW_j +
int h_j dNtilde_j is the single increment D.incr j of the combined integrand (sigma_{a.}, h_a) in
R^d (+)_2 L^2(nu), the L^2 stochastic integral of the Levy driver. (3) The step is D.tau (= T/N for
the drivers every consumer uses) and node times are gridPt T N j = jT/N. (4) D.incr is 0 off
adapted square-integrable integrands, a junk branch the consumers' hypotheses (Assumption C.1,
node Lipschitz, joint Borel) exclude. None changes the meaning.
Disagreements with the author's review (shown 2026-10-19T03:44:49Z): No disagreement on meaning. The review leaves out the junk branch of D.incr (0 for an integrand
that is not adapted and square integrable), relevant because the integrand here is the coefficient
read at an arbitrary flow rho; it is unreachable under the consumers' hypotheses (Assumption C.1,
node Lipschitz, joint Borel), which the review could say.
