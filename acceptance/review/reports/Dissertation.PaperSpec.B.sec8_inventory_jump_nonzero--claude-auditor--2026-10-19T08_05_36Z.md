### B:ssec:lqinv: Dissertation.PaperSpec.B.sec8_inventory_jump_nonzero
Pins: manuscript B None; project 6efd2a07b85a65093cd1b04064154b61a877b18a; hash ed839d34f480cba19f5610d5770f2bf4 (pl-fp-v1:6e19062164afa943a679e376f09aa4794312b89f642a7583c85590e5e5584496)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T08:05:36Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T07:45:39Z):
Reading (locked before any Lean is shown) -- spec:Dissertation.PaperSpec.B.sec8_inventory_jump_nonzero
(see the common inventory reading below, part of this locked reading)

Clause: the exact jump integrand is nonzero at every node before the horizon, so the U-component
of Dpi is tested nontrivially.

Paper (body.tex 1667-1668): "The jump integrand is nonzero at every interior node, so the
U-component of Dpi is tested nontrivially." The exact discrete jump integrand is U_i = P_{i+1} h0,
i = 0..N-1 ("interior node" / "before the horizon": every i < N, the indices of U).

A faithful statement must contain:
* Setting/parameters as for the reference clause, plus what the claim implicitly needs: h0 /= 0
  (the forward jump size of the benchmark; a hypothesis h0 /= 0 is necessary, not a narrowing) and
  nu(E) > 0 if nonzeroness is measured in L^2(nu).
* Conclusion: for every i < N, U_i /= 0, i.e. P_{i+1} h0 /= 0 (equivalently ||U_i||_{L^2(nu)}^2 =
  nu(E)|P_{i+1}h0|^2 > 0), for the exact discrete solution (either via the printed formula, or for
  every exact discrete solution / the unique one). Stated about the printed coefficient P_{i+1} h0
  alone it is the content once the reference clause identifies U_i = P_{i+1} h0.
* Needed: P_{i+1} /= 0 for all i < N. By my check (common reading) P_i > 0 for all i when
  -1 < kappa tau <= 1, but for kappa tau > 1 P_i can vanish (a = kappa tau = 2, Q_T = 1, tau Q = 1
  gives P_{N-1} = 0, so U_{N-2} = 0). So a statement "on every grid with 1 + kappa tau > 0" with
  only cost positivity and h0 /= 0 would be FALSE; a faithful TRUE statement needs a grid/parameter
  condition such as kappa tau <= 1 (e.g. kappa <= 0 or a fine grid), which is implicit in the
  paper's benchmark (canonical parameters, fine grids). Such a condition is a legitimate precision;
  check the Lean has one and that it is no stronger than needed for the paper's grids.
* Hypotheses must be met by the paper's benchmark (cost positivity, h0 /= 0, nu(E) > 0, its grids).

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
Comparison (verdict recorded 2026-10-19T07:55:07Z):
Comparison -- spec:Dissertation.PaperSpec.B.sec8_inventory_jump_nonzero
(Lean: Dissertation/PaperSpec/B/Sec8InventoryJump.lean:35-56; definitions as for
sec8_inventory_reference; witness Dissertation/Acceptance/B/Sec8InventoryJump.lean:42)

* Setting/model/solution notion: as in sec8_inventory_reference (paper's S_pi solution of the
  inventory Euler scheme, coefficients exactly the printed system), broader in n, d, nu, h0.
* Hypotheses: R > 0, Q, Qbar, Qbar_T >= 0, Q_T > 0 (cost positivity of the paper implies these);
  h0 /= 0 in L^2(nu; R^n) (the necessary nonzero jump size; implies nu nontrivial); grid conditions
  1 + kappa tau > 0 and (kappa tau < 1, or kappa tau <= 1 with Q > 0); abar arbitrary (no condition
  on 1 + (kappa+abar) tau, correctly, since U_i = P_{i+1} h0 involves only P).
* My reading predicted that a grid/parameter condition of this kind is needed: for kappa tau > 1,
  P_i can vanish (a = 2, Q_T = 1, tau Q = 1 gives P_{N-1} = 0), so a statement on every grid with
  only cost positivity would be false. With kappa tau < 1 (or = 1 and Q > 0), P_N = Q_T > 0 and the
  recursion keeps P_i > 0 (numerator >= (1 - kappa tau) P_{i+1} + tau Q > 0, denominator >=
  1 + kappa tau > 0). The Lean's condition is exactly this sufficient one; under the paper's cost
  positivity (Q > 0) it is kappa tau <= 1, which every grid of T = 1 meets at the reported kappa = 1/2.
* Conclusion: for every exact discrete solution and every i < N (every node before the horizon):
  a.s. some coordinate of U_i is nonzero in L^2(nu), and sum_c E||U_{c,i}||^2_{L^2(nu)} > 0 - i.e.
  U_i /= 0 and the U-component of Dpi is tested nontrivially. Matches (and gives the energy form).
* Witness: d = 1, nu = dirac 0 (single mark, mass 1), T = 1, N = 40, reported costs, kappa = 1/2,
  abar = 3/10, h0 = 3/10 /= 0, sigma0 = 2/5, with an exact discrete solution (from
  sec8_inventory_wellposed): an intended instance; hypotheses can be met.
* Paper claims it (body.tex 1667-1668).
Verdict: broader (printed claim an instance), with the grid condition a precision that the paper's
benchmark meets.
Witness: —
Verdict: broader — Broader in the respects of sec8_inventory_reference (n coordinates, d Brownian components, any
sigma-finite countably generated nu, h0 in L^2(nu;R^n), costs >= 0 except R, Q_T > 0). Instantiation
giving the printed claim: n = d = 1, nu = nu(E) delta_{e0}, h0 a nonzero constant, positive costs, on
the paper's grids, which satisfy 1 + kappa tau > 0 and kappa tau <= 1 (with Q > 0) at the reported
kappa = 1/2. The grid condition kappa tau < 1 (or <= 1 with Q > 0) is not printed; it is needed for
the claim to be true in general (for kappa tau > 1 the coefficient P_{i+1} can vanish, e.g.
kappa tau = 2, Q_T = 1, tau Q = 1 gives P_{N-1} = 0), and the printed benchmark meets it, so it does
not lose a case the paper intends.
Disagreements with the author's review (shown 2026-10-19T08:05:29Z): none. Same verdict (broader), and the same necessity argument for the unprinted grid condition: my
blind reading found the same counterexample (kappa tau = 2, Q_T = 1, tau Q = 1 gives P_{N-1} = 0,
the author's tau = 1, kappa = 2, Q = Q_T = R = 1, N = 2 giving P_1 = 0).
