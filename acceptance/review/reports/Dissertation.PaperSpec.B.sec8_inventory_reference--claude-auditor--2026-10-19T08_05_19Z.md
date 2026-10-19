### B:ssec:lqinv: Dissertation.PaperSpec.B.sec8_inventory_reference
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba152a27c850c7de903 (pl-fp-v1:9decaa764a4c2a50ba3ef26edde951805c715dd32883c4956ee03ba855b40d75)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:19Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:45:11Z):
Reading (locked before any Lean is shown) -- spec:Dissertation.PaperSpec.B.sec8_inventory_reference
(see also the common inventory reading below, part of this locked reading)

Clause: the exact discrete reference: recursions for P_i, Pi_i (denominators positive), m_i from
m_0 = E X_0, Y_i = P_i(X_i - m_i) + Pi_i m_i, Z_i = P_{i+1} sigma0, U_i = P_{i+1} h0 (and M = 0),
for every exact discrete solution, on every grid with 1 + kappa tau > 0 and 1+(kappa+abar)tau > 0.

A faithful statement must contain:
* Setting: the standing discrete basis (filtration, Brownian increments DW_i, compensated Poisson
  increments DNt_i of a single-mark measure of rate nu(E) in (0, inf) - or an abstract basis whose
  increments satisfy the identities of Def incr-adm, which is broader and harmless), xi0 in
  L^2(F_0). The coefficients exactly as in the common reading (b with -abar E X, f with -abar E Y and
  Q(x - m) + Qbar m, g(x,rho) = Q_T(x - mean rho) + Qbar_T mean rho), at the node laws.
* Parameters quantified universally: kappa, abar, sigma0, h0 real; Q, Qbar, R, Q_T, Qbar_T > 0
  (weaker sign hypotheses fine; extra hypotheses such as kappa >= 0, abar >= 0, h0 /= 0 or a fine
  grid tau < tau0 would be narrower); every T > 0, N >= 1 with 1 + kappa tau > 0 and
  1 + (kappa+abar) tau > 0.
* Conclusion (a): the denominators 1 + kappa tau + tau P_{i+1}/R and 1 + (kappa+abar) tau +
  tau Pi_{i+1}/R are positive for all i < N (with P, Pi defined by the printed backward recursions).
* Conclusion (b): for EVERY exact discrete solution (X,Y,Z,U,M) in S_pi (adapted, square
  integrable, M admissible with M_0 = 0, X_0 = xi0): E X_i = m_i for all i (m from the printed
  recursion with m_0 = E X_0), Y_i = P_i(X_i - m_i) + Pi_i m_i a.s. for all i <= N, Z_i = P_{i+1}
  sigma0 a.s. and U_i = P_{i+1} h0 (in L^2(nu), a.s.) for i < N, M_i = 0 a.s. for all i.
* Not part of this clause: existence (that is the well-posedness clause).
* Hypotheses must be satisfiable, and "every exact discrete solution" must range over the paper's
  solution notion (not an artificially restricted class, e.g. not only solutions already of affine
  form, nor solutions with M = 0 assumed).
* Junk values: m_i = E X_i via Bochner integral (integrable by L^2), divisions by R and by the
  denominators (nonzero by (a)).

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
Comparison (verdict recorded 2026-10-19T07:53:22Z):
Comparison -- spec:Dissertation.PaperSpec.B.sec8_inventory_reference
(Lean: Dissertation/PaperSpec/B/Sec8Inventory.lean:49-87; inventoryCoeffs in
Dissertation/Aposteriori/BenchmarkInventory.lean:50; HVecTuple/HForwardData/HBackwardData in
Dissertation/CoupledFBSDEJ/HGridVector.lean, HGridHalves.lean; HGridDrivers/L2IncrementStep;
Follows in Dissertation/Aposteriori/HVecFollows.lean:147; levyL2GridDriversEnl in
Dissertation/Aposteriori/EnlGridDrivers.lean; lawP2, tupleMean, barycentre; witness
Dissertation/Acceptance/B/Sec8Inventory.lean:70)

Setting
* Standing basis: a LevyDriver (multidimensional Brownian W, Poisson random measure N over a
  sigma-finite countably generated (E, nu)) on a probability space, an initial sigma-algebra G0
  independent of the driver's filtration; node sigma-algebras = enlarged joint filtration
  (enlJoint G0 D) at i tau; increment step = the cell map (z,u) -> z.DW + int u dNt, extended to
  F_{t_i}-measurable L^2 integrands. This is the paper's basis (usual augmentation of W, N, F_0).
* The paper's model is scalar (n = d = 1) with a single mark (Poisson process of rate nu(E)); the
  Lean is the coordinatewise n-dimensional version with d Brownian components, general sigma-finite
  nu and jump floor h0 in L^2(nu; R^n). Broader; the printed model is n = d = 1, nu = nu(E) delta_e0,
  h0 = constant.
* Coefficients `inventoryCoeffs`: b = -kappa x - abar m_X(mu) - R^-1 y, sigma = sigma0, h = h0,
  f = -kappa y - abar m_Y(mu) + Q(x - m_X(mu)) + Qbar m_X(mu), g(x, rho) = Q_T(x - bary rho) +
  Qbar_T bary rho - exactly the printed Hamiltonian system (sign of f matches dY = -f dt + ...).
  Law: `Follows` evaluates at lawP2 of the node state (X_i, Y_i, Z_i, U_i) (full tuple law), whose
  mean (tupleMean) is (E X_i, E Y_i, ...) because the node state is square integrable (lawP2 is the
  genuine image law then; no Dirac junk); g at Law(X_N). Matches.
* Exact discrete solution: Θ : HVecTuple with `IsScheme` (forward and backward Euler relations a.e.,
  terminal Y_N = g a.e.) and `Follows` (coefficient fields = evaluations). Components MemLp 2 and
  strongly measurable for the node sigma-algebras; M: M_0 = 0 a.e., E[DM_i | F_i] = 0, and
  <I_i U, DM_i> = 0 for every square-integrable F_i-measurable integrand U = (z, u) in R^d x L^2(nu)
  (with the concrete cell map this is the paper's E_i[DM DW^T] = 0 and E_i[DM (int a DNt)^T] = 0:
  F_i-measurable multipliers are absorbed into U). This is the paper's S_pi solution notion. No
  initial-datum restriction (every X_0), broader harmless.
Parameters / hypotheses
* R > 0; Q, Qbar, Q_T, Qbar_T >= 0 (weaker than the paper's cost positivity > 0: broader).
  kappa, abar arbitrary reals. Grid: every N with 1 + kappa tau > 0, 1 + (kappa+abar) tau > 0 (the
  clause's precision; at the reported kappa = 1/2, abar = 3/10 every grid qualifies; the paper prints
  no grid restriction and does not print kappa, abar).
* Pr, Pb, m: hypotheses that they satisfy the printed recursions (Lean division is total, but the
  recursions determine Pr, Pb, m uniquely, and the conclusion shows the denominators are positive,
  so no junk value is used). m_0 = E X_0 and m_{i+1} = m_i(1 - tau(kappa + abar + Pi_i/R)): printed.
Conclusions
* Denominators of both recursions positive for every i: yes.
* E X_k = m_k for every k and coordinate: yes.
* Y_k = P_k(X_k - m_k) + Pi_k m_k a.s., all k: yes.
* Z_i = P_{i+1} sigma0 (row c) a.s. and U_i(e) = P_{i+1} h0(e) for nu-a.e. e (coordinate c), a.s.,
  i < N: yes (U equality in L^2(nu)).
* M_k = 0 a.s. for all k: yes.
* For every exact discrete solution: Θ universally quantified over the paper's solution class.
Witness: over a LevyDriver with d = 1, nu = dirac 0, G0 = bot, T = 1, at kappa = 1/2, abar = 3/10,
R = 1, Q = 1, Qbar = 4/5, Q_T = 9/10, Qbar_T = 7/10 (the paper's printed costs for Q's), sigma0 = h0 =
1/2, for arbitrarily fine grids an exact discrete solution exists with recursions satisfied - an
intended instance, so the hypotheses can be met. Paper claims the clause (body.tex 1700-1710).
Verdict: broader (dimension, mark measure, cost signs, initial datum), printed claim an instance.
Witness: —
Verdict: broader — Broader than the printed claim: the Lean states the reference for the coordinatewise n-dimensional
inventory system with d Brownian components, any sigma-finite countably generated mark measure nu,
any jump floor h0 in L^2(nu; R^n), costs only nonnegative (R > 0), and any initial datum. The
printed claim is the instance n = d = 1, nu = nu(E) delta_{e0} (Poisson process of rate nu(E)),
h0 the constant function h0, sigma0 the scalar sigma0, Q, Qbar, R, Q_T, Qbar_T > 0, X_0 = xi0, on
any grid with 1 + kappa tau > 0 and 1 + (kappa + abar) tau > 0. The grid condition is not printed
in the paper; it is the clause's precision making the printed recursions well defined, and it
holds on every grid at the reported kappa = 1/2, abar = 3/10 (and whenever kappa, kappa + abar >= 0).
Disagreements with the author's review (shown 2026-10-19T08:05:09Z): none. Same verdict (broader, the printed reference its instance at n = d = 1, single mark, positive
costs). The author justifies the unprinted grid conditions further than I did: through the
threshold tau_stab <= 1/(2 C_theta) of Theorem 3.8 and lower bounds on the Lipschitz constant of the
inventory coefficients, they hold on every grid of the paper's discrete results; I relied only on
their holding on every grid at the witness's kappa = 1/2, abar = 3/10 (and whenever kappa,
kappa + abar >= 0). I did not check the C_theta = 1 + 6L + 18L^2 step of that argument, but it only
strengthens the agreement.
