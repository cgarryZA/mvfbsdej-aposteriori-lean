### B:eq:pbwd, B:eq:pfwd, B:prop:pert: Dissertation.CoupledFBSDEJ.HBackwardData.IsPerturbed.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d88387ea724866660000000000000000 (pl-fp-v1:5a26d50e1c8101af930a3a9a12c8a95953e30c9e51890e5dfa5c7f3f8ddd4908)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:33Z):
READING: def HBackwardData.IsPerturbed.mk (constructor of the backward perturbed-equation
predicate).

Paper notion: as for HBackwardData.IsPerturbed: the constructor must take exactly the fields that
say (3.4) holds: the N backward increment identities (with -f' tau + Z' DW + int U' DNt + DM' +
phi tau, f' at node t_i with the tuple's own joint law) and the terminal identity
Y'_N = g(X'_N, Law X'_N) + zeta. A faithful constructor has those fields and nothing that changes
the meaning (no extra hypotheses that cannot be met; no missing equation).
Comparison (verdict recorded 2026-10-19T04:06:41Z):
COMPARISON def HBackwardData.IsPerturbed.mk.
The constructor takes exactly (a) for all i, the backward perturbed relation
Y_{i+1} =ae Y_i - tau (f_i - phi_i) + incrFun_i(Zv_i) + (M_{i+1} - M_i), and (b) the terminal
relation Y_N =ae g + zeta, and returns B.IsPerturbed Q. These are the two halves of (3.4) (see
the structure's comparison); no extra or missing field.
Verdict: faithful with representation choices (those of the structure).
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
Verdict: faithful with representation choices — Same representation choices as HBackwardData.IsPerturbed: stored coefficient values f_i, g tied
to the coefficients by HVecTuple.Follows where used; the cell increment as the F_{t_{i+1}}-
measurable representative of I_i(Z_i, U_i); identities a.e. The constructor's two arguments are
exactly the backward relations of (3.4) and the terminal condition, nothing else.
Disagreements with the author's review (shown 2026-10-19T04:06:50Z): none (agree; the dependence on Follows for the coefficient values at the tuple's own law is the
representation choice I recorded).
