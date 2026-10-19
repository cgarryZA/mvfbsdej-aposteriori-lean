### B:eq:pbwd, B:eq:pfwd, B:prop:pert: Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 0a1f7912ea7addea0000000000000000 (pl-fp-v1:36107f165a5da8bdeafc5be181a4b9210a7fd6a0b3036cf24bb45726b7c071c7)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:33Z):
READING: def HBackwardData.IsPerturbed (used by Prop 3.5; equations (3.3)-(3.4)).

Paper notion: the backward half of the perturbed scheme (3.4): for i = 0..N-1,
  Delta Y'_i = -f'_i tau + Z'_i Delta W_i + int_E U'_i Delta Nt_i + Delta M'_i + phi_i tau,
  Y'_N = g(X'_N, Law(X'_N)) + zeta,
with f'_i = f(t_i, X'_i, Y'_i, Z'_i, U'_i, mu'_i), mu'_i = Law(X'_i, Y'_i, Z'_i, U'_i) (the JOINT law
of the full tuple in P_2(H)), phi_i in R^m F_{t_i}-measurable square-integrable, zeta in
L^2(F_T; R^m), the jump integral the compensated Poisson integral over (t_i, t_{i+1}] of the
F_{t_i}-measurable L^2(nu)-valued integrand.

A faithful Lean definition must be: a predicate on (tuple, data phi, zeta) asserting the N
increment equations a.s. (or as equalities of random variables / L^2 classes) and the terminal
equation, with exactly these signs (+phi tau, -f' tau, +zeta), node time t_i, and the own joint
law. Measurability/integrability of the data may live elsewhere (theorem hypotheses or a
companion predicate). Edge cases to check: the law used (joint vs marginal; X-marginal for g),
junk value of the stochastic integral for non-integrable integrands (harmless if integrability
is assumed where used), a.e. vs everywhere.
Comparison (verdict recorded 2026-10-19T04:06:41Z):
COMPARISON def HBackwardData.IsPerturbed.
Lean: structure with two fields, for a backward half B (Y, Z = (Z_{c.}, U_c), M, stored driver
values f, stored terminal value g, all adapted L^2, M admissible) and backward defects Q
(phi_i in L^2(F_{t_i}), zeta in L^2(F_T)):
  backward: for all i, Y_{i+1} = Y_i - tau (f_i - phi_i) + I_i(Z_i) + (M_{i+1} - M_i) a.e.;
  terminal: Y_N = g + zeta a.e.
Paper (3.4): Delta Y'_i = -f'_i tau + Z'_i DW_i + int U'_i DNt_i + Delta M'_i + phi_i tau,
Y'_N = g(X'_N, Law X'_N) + zeta. Signs agree (-tau f + tau phi), I_i(Z_i) is Z DW + int U DNt
(the cell step's representative incrFun, F_{t_{i+1}}-measurable, a.e.), terminal agrees.
The coefficient values f_i and g are stored fields; that they are f(t_i, Theta'_i, mu'_i) and
g(X'_N, Law X'_N) at the tuple's own JOINT law is imposed by HVecTuple.Follows, which every use
(prop_pert) assumes alongside. Data measurability lives in HBwdPert. a.e. identities, as in the
paper (equalities of random variables).
Verdict: faithful with representation choices.
Framework checks shared by the units of this chunk (read in the repository after show):
- Basis: LevyDriver = d-dim Brownian W and PRM N of intensity nu (sigma-finite, countably
  generated E) with sigma(W) independent of sigma(N); filtration enlJoint G0 D = usual
  augmentation (right-continuous, P-null sets) of t -> F^{W,N}_t v G0 with G0 independent of the
  driver: the paper's standing basis of §2.1.
- Grid drivers levyL2GridDriversEnl: node sigma-algebras enlJoint(i tau), tau = T/N, increment step
  I_i on integrands in R^d (+)_2 L^2(nu) = continuous linear extension of
  1_B (z,u) -> 1_B (z.DW_i + int u dNt_i): the Brownian and compensated-Poisson cell integrals of
  F_{t_i}-measurable square-integrable integrands, with E(I_i U)^2 = tau E||U||^2.
- HVecTuple / HVecCand: coordinatewise X_a, Y_c in L^2 adapted, the integrand of backward
  coordinate c is (Z_{c.}, U_c) in R^d (+)_2 L^2(nu), M_c in L^2 adapted, M_0 = 0, martingale
  increments orthogonal to every I_i U: this is S_pi with admissible M (Def 3.3).
- IsScheme + Follows C T: Euler relations a.e. with the coefficient fields equal to
  C evaluated at t_i = iT/N, the node state Theta_i = (X_i, Y_i, Z_i, U_i) in H and its joint law
  lawP2 (= P.map for L^2 maps); terminal g(X_N, Law X_N). This is (3.1)-(3.2).
- Epi / Dpi (HVecBare.lean): exactly (3.8) and (1.2): initial and terminal residual energies,
  sup over i < N of the cumulative residual energies, coefficients at the candidate's own law;
  Dpi = max_k sum_a E dX^2 + max_k sum_c E dY^2 + sum_i tau sum_c E||dZ_c||^2 + sum_c E dM_N^2,
  the integrand norm being |dZ|_F^2 + ||dU||^2. Junk: HGridDrivers.incr = 0 off L^2-adapted
  integrands, harmless since every evaluation used is L^2 and adapted under the hypotheses.
- benchCoeffs (Benchmark.lean): b = abar G^+G m_X(mu) - beta1 G^T y, sigma = sigma0 - beta1 G^T z,
  h = h0 - beta1 G^T u, f = beta2 G x + cbar G m_X(mu), g = G x + Gbar G bary(rho): §8.1.1 with a
  general profile h0 in L^2(nu; R^n).
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the coefficient values f_i, g are fields of the backward half, tied to
f(t_i, Theta'_i, Law Theta'_i) and g(X'_N, Law X'_N) by HVecTuple.Follows, assumed wherever the
predicate is used (Proposition 3.5); (2) the martingale increments Z DW + int U DNt enter as the
F_{t_{i+1}}-measurable representative of the L^2 cell step I_i applied to (Z_{c.}, U_c) in
R^d (+)_2 L^2(nu); (3) identities hold a.e., coordinatewise per backward coordinate; (4) the
measurability and square integrability of phi, zeta are fields of HBwdPert.
Disagreements with the author's review (shown 2026-10-19T04:06:50Z): none (agree; the dependence on Follows for the coefficient values at the tuple's own law is the
representation choice I recorded).
