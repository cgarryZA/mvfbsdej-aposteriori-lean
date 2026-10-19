### B:ssec:lqinv: Dissertation.PaperSpec.B.sec8_inventory_wellposed
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba13a5a719016aafeca (pl-fp-v1:c30d3d35faca47ad2849b3b20033e81421ce86eca5dd066f22722fc115d339a7)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:29Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:45:39Z):
Reading (locked before any Lean is shown) -- spec:Dissertation.PaperSpec.B.sec8_inventory_wellposed
(see the common inventory reading below, part of this locked reading)

Clause: the printed reference is the unique exact discrete solution, on every grid with
1 + kappa tau > 0 and 1 + (kappa + abar) tau > 0.

Paper: "Its optimality system is a fully coupled MV-FBSDEJ with a two-Riccati state-feedback
decoupling and an exact discrete reference for X,Y,Z,U" and "The exact discrete reference uses
the backward recursions ...": the printed tuple IS the exact discrete (Euler) solution. The general
Theorem B:thm:wp gives existence+uniqueness only for tau < tau0; this clause states it for every
grid with the two positivity conditions (a precision; uniqueness on such grids follows from the
reference clause, existence from the explicit construction). It is a fair reading of the printed
claim "exact discrete reference", provided the setting is the paper's.

A faithful statement must contain:
* Setting and parameters as in the reference clause (standing discrete basis with DW_i and single-
  mark DNt_i, or an abstract basis satisfying Def incr-adm; xi0 in L^2(F_0); coefficients of the
  inventory model at node laws; kappa, abar, sigma0, h0 real; Q, Qbar, R, Q_T, Qbar_T > 0; every
  grid with 1 + kappa tau > 0 and 1 + (kappa+abar) tau > 0).
* Existence: the printed tuple - X_0 = xi0, X_{i+1} = X_i + tau(-kappa X_i - abar m_i - Y_i/R) +
  sigma0 DW_i + h0 DNt_i, Y_i = P_i(X_i - m_i) + Pi_i m_i, Z_i = P_{i+1} sigma0, U_i = P_{i+1} h0,
  M = 0, with m_i from the printed recursion (and then E X_i = m_i) - is an exact discrete solution
  in S_pi: adapted, square integrable, M admissible, satisfying dfwd/dbwd with the coefficients
  evaluated at the solution's own node laws, and Y_N = g(X_N, Law X_N).
* Uniqueness: every exact discrete solution equals the printed tuple (a.s., componentwise; U in
  L^2(nu)).
* Quantifier order: for all parameters and grids (no tau0 to be chosen; if a tau0 appears the
  statement is narrower than "every grid with ...").
* The witness/instance: the hypotheses (a probability space carrying the increments with the
  Def incr-adm identities and an F_0-independent structure) must be satisfiable by the paper's
  Brownian-Poisson basis; an abstract basis hypothesis that cannot be met would make it vacuous.

Common inventory reading:
Common reading of the inventory model (§8.2.4 ssec:lqinv, body.tex 1660-1713; App. inv-admiss,
appendices.tex 1056-1098; scheme §3 eqs dfwd/dbwd, Def incr-adm, Lemma kw, solution space S_pi):
* Scalar n = m = d = 1, G = 1. Single mark: N_t Poisson process of rate nu(E) (finite, > 0),
  compensated Nt_t = N_t - nu(E) t. Constants kappa, abar in R (no sign restriction printed),
  sigma0, h0 in R, cost positivity Q, Qbar, R, Q_T, Qbar_T > 0 (App. inv-admiss: "under
  cost-positivity ... alone"). T > 0, uniform grid tau = T/N.
* Coefficients (full-tuple-law form, mu = law of (X,Y,Z,U)):
  b(t,x,y,z,u,mu) = -kappa x - abar mean_X(mu) - y/R; sigma = sigma0; h(e) = h0;
  f(t,x,y,z,u,mu) = -kappa y - abar mean_Y(mu) + Q (x - mean_X(mu)) + Qbar mean_X(mu)
  (backward eq: -dY = [..] dt - Z dW - U dNt, so discrete Delta Y_i = -f_i tau + Z_i DW_i +
  U_i DNt_i + DM_i); g(x, rho) = Q_T (x - mean(rho)) + Qbar_T mean(rho).
* Exact discrete solution = element of S_pi (adapted, square integrable; M admissible, M_0 = 0)
  solving dfwd/dbwd with X_0 = xi0 in L^2(F_0), coefficients at the node laws.
* Printed reference: P_N = Q_T, P_i = ((1-kappa tau)P_{i+1} + tau Q)/(1 + kappa tau + tau P_{i+1}/R);
  Pi_N = Qbar_T, Pi_i = ((1-(kappa+abar)tau)Pi_{i+1} + tau Qbar)/(1+(kappa+abar)tau + tau Pi_{i+1}/R);
  m_{i+1} = m_i (1 - tau(kappa + abar + Pi_i/R)), m_0 = E X_0;
  Y_i = P_i (X_i - m_i) + Pi_i m_i, Z_i = P_{i+1} sigma0, U_i = P_{i+1} h0, M = 0.
* My own check: with a = kappa tau > -1, s = tau/R > 0, the denominator x = 1 + a + s P_{i+1}
  propagates as x' = (a^2 - 1 + 2x + s tau Q)/x; if a <= 1 then P_i > 0 by induction (numerator
  >= tau Q > 0), and if a > 1 then a^2 - 1 > 0 keeps x' > 0; so 1 + kappa tau > 0 with Q, Q_T >= 0,
  R > 0 gives positive denominators on every grid (same for Pi with kappa+abar, Qbar, Qbar_T).
  BUT P_i can vanish (or be negative) when kappa tau > 1: e.g. a = 2, Q_T = 1, tau Q = 1 gives
  P_{N-1} = 0. The backward induction (expectation gives E Y_i = Pi_i m_i; centring gives
  Y_i - E Y_i = P_i (X_i - m_i)) and KW uniqueness (identities of Def incr-adm) give the reference
  for any solution.
* The paper prints no grid restriction for the inventory reference; the clause's "1 + kappa tau > 0
  and 1 + (kappa+abar) tau > 0" is a precision making the recursions well defined; harmless for
  kappa, kappa + abar >= 0 (every grid) and for fine grids. kappa, abar values are not printed.
Comparison (verdict recorded 2026-10-19T07:54:24Z):
Comparison -- spec:Dissertation.PaperSpec.B.sec8_inventory_wellposed
(Lean: Dissertation/PaperSpec/B/Sec8Inventory.lean:89-116; definitions as for
sec8_inventory_reference; witness Dissertation/Acceptance/B/Sec8Inventory.lean:153; proof builds
`InventoryRef.tuple`.)

* Setting, model, coefficients, solution notion (HVecTuple + IsScheme + Follows over the enlarged
  Levy grid drivers): identical to sec8_inventory_reference, i.e. the paper's S_pi solution notion
  of the Euler scheme for the inventory system (checked there: coefficients exactly the printed
  Hamiltonian system, law at the node state's own law, M admissible in the paper's sense).
  Broader in the same respects: n coordinates, d Brownian components, any sigma-finite countably
  generated nu, h0 in L^2(nu;R^n), costs >= 0 with R > 0.
* Initial datum: any xi0 in L^2 measurable for F_0 = enlJoint at time 0 (the paper's F_0 carrying
  the initial randomness): matches X_0 = xi0 in L^2(F_0).
* Grids: every N with 1 + kappa tau > 0 and 1 + (kappa + abar) tau > 0, no tau0: matches the
  clause (stronger than the general Thm 3.8, which needs tau < tau0).
* Existence: there is Θ with IsScheme, Follows, X_0 = xi0: yes.
* Uniqueness: every Θ' with IsScheme, Follows and X_0 = xi0 a.s. agrees with Θ a.s. in X, Y, (Z, U)
  and M at every node: yes (U is the second component of the integrand Z in R^d x L^2(nu)).
* "The printed reference is" the solution: the proposition itself says only that the scheme has
  exactly one exact discrete solution; that this solution has the printed form (P_i, Pi_i, m_i,
  Y = P(X - m) + Pi m, Z = P sigma0, U = P h0, M = 0) is the content of the companion clause
  sec8_inventory_reference, which applies to every exact solution and hence to the one of this
  clause. Together the two clauses state the printed claim; this clause alone is its existence and
  uniqueness half. (The proof does construct the printed tuple `InventoryRef.tuple`.) I record this
  as part of the broader reading, not as a defect, since the clause split is explicit.
* Witness: at the reported costs (kappa = 1/2, abar = 3/10, R = 1, Q = 1, Qbar = 4/5, Q_T = 9/10,
  Qbar_T = 7/10) every grid of T = 1 meets the two conditions, a LevyDriver exists, and xi0 = 1 is
  admissible: hypotheses satisfiable by an intended instance.
Verdict: broader (printed claim: n = d = 1, single mark, positive costs; identification with the
printed formulas through sec8_inventory_reference).
Witness: —
Verdict: broader — Broader than the printed claim in the same respects as sec8_inventory_reference: n coordinates, d
Brownian components, any sigma-finite countably generated mark measure, jump floor in L^2(nu;R^n),
costs only nonnegative (R > 0), any F_0-measurable square-integrable initial datum. Instantiation
giving the printed claim: n = d = 1, nu = nu(E) delta_{e0}, h0 constant, positive costs, X_0 = xi0,
grids with 1 + kappa tau > 0 and 1 + (kappa + abar) tau > 0 (every grid at the reported kappa = 1/2,
abar = 3/10). The proposition states existence and uniqueness of the exact discrete solution; that
this unique solution is the printed reference follows by applying sec8_inventory_reference (which
covers every exact solution) to it, so the printed claim is the conjunction of the two clauses.
Disagreements with the author's review (shown 2026-10-19T08:05:19Z): none. Same verdict (broader). As the author notes, the identification of the unique solution with
the printed formulas comes from combining this clause with sec8_inventory_reference; I recorded the
same reading.
