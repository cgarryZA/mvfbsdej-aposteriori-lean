### B:eq:pbwd, B:eq:pfwd, B:prop:pert: Dissertation.CoupledFBSDEJ.HForwardData.IsPerturbed
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f97c01bc58af14a1561f1c294bec3922 (pl-fp-v1:d0b37fac2f14dad8ce6f09faa72a74b2e688d4912fcb6bcb170c864f8e9f01ff)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:33Z):
READING: def HForwardData.IsPerturbed (forward half of the perturbed scheme (3.3)).

Paper notion: for i = 0..N-1,
  Delta X'_i = b'_i tau + sigma'_i Delta W_i + int_E h'_i Delta Nt_i + chi_i tau + gamma_i Delta W_i
               + int_E eta_i Delta Nt_i,
with b'_i, sigma'_i, h'_i evaluated at (t_i, X'_i, Y'_i, Z'_i, U'_i, mu'_i), mu'_i the joint law of
the tuple; chi_i in R^n, gamma_i in R^{n x d}, eta_i in L^2(nu; R^n), F_{t_i}-measurable,
square-integrable. The initial value X'_0 is NOT prescribed (Prop 3.5 keeps E|dX_0|^2 on the
right). A faithful Lean definition: a predicate asserting these N increment identities a.s.,
signs as printed, jump integral = compensated Poisson integral over the cell of the F_{t_i}-
measurable L^2(nu)-valued integrand, h' read through h(t, theta, mu)(e). It must not fix X'_0 to
xi0 (that would narrow Prop 3.5 to equal initial data).
Comparison (verdict recorded 2026-10-19T04:06:41Z):
COMPARISON def HForwardData.IsPerturbed.
Lean: for a forward half F (X adapted L^2, stored drift values b_i and forward-integrand values
s_i = (sigma_{a.}, h_a) in R^d (+)_2 L^2(nu)) and forward defects P (chi_i, gamma_i =
(gamma_{a.}, eta_a), F_{t_i}-measurable L^2): for all i,
X_{i+1} = X_i + tau (b_i + chi_i) + I_i(s_i + gamma_i) a.e.
Paper (3.3): Delta X'_i = b'_i tau + sigma'_i DW_i + int h'_i DNt_i + chi_i tau + gamma_i DW_i +
int eta_i DNt_i. By linearity of I_i, I_i(s + gamma) = (sigma' + gamma) DW + int (h' + eta) DNt:
agrees. X'_0 is not prescribed (good: Prop 3.5 keeps E|dX_0|^2). b_i, s_i are tied to
b, (sigma, h)(t_i, Theta'_i, mu'_i) at the joint law by Follows.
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
Verdict: faithful with representation choices — Representation choices: (1) the coefficient values b_i, s_i = (sigma_{a.}, h_a) are stored fields
tied to the coefficients along the tuple at its own joint law by HVecTuple.Follows where used;
(2) the Brownian and jump parts (sigma' + gamma) DW + int (h' + eta) DNt are one cell increment
I_i(s_i + gamma_i) of an R^d (+)_2 L^2(nu)-valued integrand, through its F_{t_{i+1}}-measurable
representative; (3) a.e. identities per forward coordinate; (4) no initial condition, as in (3.3).
Disagreements with the author's review (shown 2026-10-19T04:06:50Z): none (agree; the dependence on Follows for the coefficient values at the tuple's own law is the
representation choice I recorded).
