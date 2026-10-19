### B:eq:pbwd, B:eq:pfwd, B:prop:pert: Dissertation.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 8ed0f3676afce08f0000000000000000 (pl-fp-v1:d87c0e196211225d2937aa7057740876ac0c0bd6b44f60562bfb1cbb932ff8cc)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:22Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:33Z):
READING: def HVecTuple.IsPerturbedScheme (the perturbed scheme (3.3)-(3.4) for a tuple
Theta' = (X', Y', Z', U', M')).

Paper notion: Theta' in S_pi solves, for i = 0..N-1, the forward perturbed equation (3.3) with
data (chi, gamma, eta) and the backward perturbed equation (3.4) with data phi and terminal defect
zeta; coefficients along Theta' at node t_i and law mu'_i = Law(X'_i, Y'_i, Z'_i, U'_i); data
F_{t_i}-measurable square-integrable; zeta F_T-measurable square-integrable. A faithful Lean
definition: the conjunction of the forward and backward predicates (and possibly S_pi
membership/measurability of the data), for the same tuple and the same data; initial value free.
Comparison (verdict recorded 2026-10-19T04:06:42Z):
COMPARISON def HVecTuple.IsPerturbedScheme.
Lean: structure with fwd: every forward coordinate a satisfies HForwardData.IsPerturbed with the
defects pert.fwd a, and bwd: every backward coordinate c satisfies HBackwardData.IsPerturbed with
pert.bwd c. HVecTuple gives S_pi membership; HVecPert carries the adaptedness and square
integrability of chi, (gamma, eta), phi, zeta.
Paper: Theta' in S_pi solves (3.3)-(3.4) for i = 0..N-1 with the per-step data and terminal
defect. The conjunction over coordinates is the vector equation (the increment of coordinate a of
X is b'_a tau + (sigma'_{a.} + gamma_{a.}) DW + int (h'_a + eta_a) DNt + chi_a tau). Coefficients along
Theta' at its own joint law: via Follows, assumed together in Prop 3.5.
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
Verdict: faithful with representation choices — Representation choices: (1) the vector perturbed scheme is the conjunction of the coordinate
relations (forward coordinate a with defects (chi_a, (gamma_{a.}, eta_a)), backward coordinate c
with (phi_c, zeta_c)); (2) the coefficient values are stored fields tied to the coefficients at
the tuple's own joint law by Follows, which Proposition 3.5's statement assumes; (3) cell
increments through the L^2 cell step's representative; (4) data measurability in HVecPert,
S_pi membership in HVecTuple.
Disagreements with the author's review (shown 2026-10-19T04:06:50Z): none (agree; the dependence on Follows for the coefficient values at the tuple's own law is the
representation choice I recorded).
