### B:eq:pbwd, B:eq:pfwd, B:prop:pert: Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b0724a125f1da8f40000000000000000 (pl-fp-v1:d27009f292ee284a79354e61726c7fc67d535c943f2a8dc66ee74dd9255dd9a9)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:33Z):
READING: def HVecTuple.IsPerturbedScheme.mk (constructor of the perturbed-scheme predicate).

Paper notion: as for IsPerturbedScheme: the constructor must take the forward perturbed equation
(3.3) and the backward perturbed equation (3.4) (and whatever membership/measurability fields the
structure carries) for the same tuple and the same perturbation data; nothing extra that changes
the meaning.
Comparison (verdict recorded 2026-10-19T04:06:42Z):
COMPARISON def HVecTuple.IsPerturbedScheme.mk.
The constructor takes (a) for all forward coordinates a, (Theta'.fwd a).IsPerturbed (pert.fwd a),
and (b) for all backward coordinates c, (Theta'.bwd c).IsPerturbed (pert.bwd c), and returns
Theta'.IsPerturbedScheme pert: exactly the two families of relations of (3.3)-(3.4), nothing
extra or missing.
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
Verdict: faithful with representation choices — Same representation choices as HVecTuple.IsPerturbedScheme: coordinatewise relations, stored
coefficient values tied by Follows where used, cell increments through the L^2 cell step's
representative. The constructor's arguments are exactly the forward and backward perturbed
relations.
Disagreements with the author's review (shown 2026-10-19T04:06:50Z): none (agree; the dependence on Follows for the coefficient values at the tuple's own law is the
representation choice I recorded).
