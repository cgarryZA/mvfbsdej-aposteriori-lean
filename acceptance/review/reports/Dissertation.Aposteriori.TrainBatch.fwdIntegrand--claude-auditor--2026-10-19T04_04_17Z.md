### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.fwdIntegrand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash e77d9442410b55192997f2e00d3e5f13 (pl-fp-v1:ec0b723cf3f32bc6a5b60231aefa63154bdd222b3adc91718766913622195fa1)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:04:17Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:47Z):
# Reading: def TrainBatch.fwdIntegrand — the forward noise part of one Euler step

Paper: in the forward-Euler step and in C_i^X (3.CX), the stochastic part of step i is
  sigmahat_i DeltaW_i + int_E hhat_i(e) DeltaNtilde_i(de),
with sigmahat_i = sigma(t_i, Xhat_i, Yhat_i, Zhat_i, Uhat_i, muhat_i) in R^{n x d} and
hhat_i = h(t_i, ..., muhat_i) in L^2(nu; R^n), at the same-batch empirical law (training). In the
scalar single-mark benchmark: sigmahat_i DeltaW_i + hhat_i DeltaNtilde_i with
sigma = sigma_0 - beta_1 Z, h = h_0 - beta_1 U.

A faithful Lean definition: for each node i < N and particle k, the forward integrand(s) sigma,
h evaluated at the batch's interior tuple and the same-batch law, and (if this def is the
combined increment) their pairing with the particle's own DeltaW_i and DeltaNtilde_i. If it is a
free coefficient field ("the integrand as a function of state and law"), arbitrary values are
fine (no property is used by the training bound). It must use the same law as the forward
propagation (so that C^X vanishes for forward-simulated batches).
Comparison (verdict recorded 2026-10-19T03:47:56Z):
# Comparison: def TrainBatch.fwdIntegrand vs reading r12

Lean: fwdIntegrand b i a omega = integrandCoordEquiv (sigma(t_i, Theta_i^(b), muhat_i),
h(t_i, Theta_i^(b), muhat_i)) a = (sigma_{a.}, h_a) in R^d (+)_2 L^2(nu): the a-th row of the
diffusion matrix and the a-th coordinate of the L^2(nu;R^n) jump coefficient (integrandCoordEquiv_apply:
(rowsEquiv sigma a, lpCoord a h)), both at t_i = i T/N, the particle's interior tuple and the
same-batch empirical law. Paired with the particle's increment functional, incr_i(sigma_{a.}, h_a)
= sigma_{a.} . DeltaW_i + int h_a dDeltaNtilde_i is the a-th coordinate of the forward noise term in
the paper's instance. Used by both IsForwardSimulated.step and resX (same law). Matches; the only
choice is the per-coordinate packaging of (sigma, h).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choice: the forward integrand is stored per forward coordinate a as the pair
(sigma_{a.}, h_a) in R^d (+)_2 L^2(nu) via the isometric equivalence integrandCoordEquiv
(rows of sigma; coordinates of h in L^2(nu;R^n)); the stochastic integral against the cell's
increments is supplied by the batch's increment functional. This is a bijective isometric
re-coordinatisation of (sigma, h) and gives the a-th coordinate of sigma DeltaW + int h dNtilde
for the paper's linear increment; harmless.
Disagreements with the author's review (shown 2026-10-19T04:04:07Z): none
