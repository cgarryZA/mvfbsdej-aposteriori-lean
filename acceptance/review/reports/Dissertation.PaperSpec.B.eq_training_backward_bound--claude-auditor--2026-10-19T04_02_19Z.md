### B:sec8:training-bound, B:eq:training-backward-bound: Dissertation.PaperSpec.B.eq_training_backward_bound
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba15c6d1009958f9e83 (pl-fp-v1:f16cfc975b5811f417b04da3f5e7c51b4395930380efae3228a3732fb4ae8140)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:02:19Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:33:38Z):
# Reading: spec eq_training_backward_bound — (8.1) at the same-batch empirical laws

Paper (body.tex 1572-1603, §8.2.1 "Neural solver"): FBSNN on the linear benchmark of §7.1.1,
uniform grid pi = {t_i = i tau}, tau = T/N, horizon T>0. Candidate: forward-Euler state Xhat
driven by the network outputs (Yhat, Zhat, Uhat); Mhat = 0 for scoring. McKean–Vlasov terms
evaluated at the *training-batch* empirical law: muhat_i (interior tuple, i<N), rhohat_N (law of
Xhat_N). The per-step backward defect, summed in the loss L, is

  rho_j = Yhat_{j+1} - Yhat_j + fhat_j tau - Zhat_j DeltaW_j - int_E Uhat_j DeltaNtilde_j,
  fhat_j = f(t_j, Xhat_j, Yhat_j, Zhat_j, Uhat_j, muhat_j)  (same-batch law),

and the cumulative backward residual (3.CY) with Mhat = 0, evaluated at the same-batch laws,
telescopes to C_i^Y = sum_{j<=i} rho_j.

Claim (8.1): for every i in {0,...,N-1} ("uniformly in i"),
  E|C_i^Y|^2 <= N * sum_{j=0}^{N-1} E|rho_j|^2  =  T * sum_{j=0}^{N-1} tau^{-1} E|rho_j|^2.
Both the inequality and the equality (N = T/tau) are part of the clause. The argument is
Cauchy–Schwarz: |sum_{j<=i} rho_j|^2 <= (i+1) sum_{j<=i} |rho_j|^2 <= N sum_{j<N} |rho_j|^2.

What a faithful formal statement must contain:
* Setting: a grid with N>=1 steps, tau = T/N (T>0); a training batch / candidate with values
  Y in R^m (or the benchmark dimension), increments DeltaW, compensated-Poisson integrals,
  driver f evaluated at the same-batch empirical laws muhat_j (not the population law, not the
  pilot law). "E" is the expectation the loss uses: in training the batch mean (empirical
  average over the B particles); a population reading over a probability space is also
  acceptable if square-integrability of the rho_j (candidate in S_pi) is assumed or built in,
  since with Bochner junk values (non-integrable => 0) the inequality could fail.
* C_i^Y defined as in (3.CY) (Yhat_{i+1} - Yhat_0 + sum_{j<=i}(fhat_j tau - Zhat_j DeltaW_j -
  int Uhat_j dNtilde_j) - Mhat_{i+1}, with Mhat=0) — or directly as sum_{j<=i} rho_j, a mild
  representation choice since the telescoping is stated in the paper as the defining relation.
* Quantifiers: for all batches/candidates (arbitrary network outputs; no optimality
  assumed), for all N, T, for all i < N: the inequality, and the equality with T tau^{-1}.
* No constant other than N (resp. T); no hypothesis on the coefficients is needed (pure
  Cauchy–Schwarz), so a statement for arbitrary coefficients f is broader-but-harmless; the
  printed claim is the linear-benchmark instance.
* Must not narrow to i = N-1 only, nor drop the equality, nor evaluate f at a law other than
  the same-batch empirical law.
Comparison (verdict recorded 2026-10-19T03:45:57Z):
# Comparison: spec eq_training_backward_bound vs reading r01

Lean (PaperSpec/B/Sec8Train.lean:34-49), definitions in Aposteriori/TrainingBatch.lean.

Item by item:
* Grid: N >= 1 ([NeZero N]), tau = T/N appears as `T / N`; nodes t_i = gridPt T N i = i T/N. OK.
* Batch: B >= 1 ([NeZero B]) particles; X, Y on nodes Fin (N+1); per backward coordinate c and
  step i the integrand pair (Z_{c.}, U_c) in R^d (+)_2 L^2(nu); `incr b i w` the realised
  increment functional. Mhat = 0 is built into resY. OK.
* Same-batch law: `driver` = C.f (gridPt T N i) (nodeState b i omega) (lawHat i omega) with
  lawHat i omega = P2.empirical of the B node states at the same omega, (1/B) sum delta. The
  terminal law is not involved in (8.1). OK.
* rho_j = `defect` = Y_{j+1} - Y_j + (T/N) f_j - I_j(Z_j, U_j): matches. C_i^Y = `resY` =
  Y_{i+1} - Y_0 + sum_{j in Iic i} ((T/N) f_j - I_j(Z_j,U_j)) — (3.CY) with Mhat = 0, defined
  as in the paper (the telescoping C^Y = sum rho is a proved lemma, resY_eq_sum_defect). OK.
* "E": (1/B) sum_b of the lintegral against an arbitrary measure mu on Omega, of the squared
  Euclidean norm written as sum over coordinates c. At mu = Measure.dirac omega_0 this is the
  batch mean of the realised batch — the paper's training expectation; at a probability P it is
  the population expectation of the batch average. Values in [0, infinity], so no Bochner junk.
* Conclusion: for every i : Fin N (i = 0..N-1, "uniformly in i"), LHS <= ofReal N * (sum over
  j : Fin N of the averaged E|rho_j|^2): matches; and, for 0 < T, N * S = T * (tau^{-1} * S),
  i.e. N sum_j E|rho_j|^2 = T sum_j tau^{-1} E|rho_j|^2 (tau^{-1} pulled out of the sum): matches
  (T > 0 is standing in the paper).
* Hypothesis added: AEMeasurable of every defect for mu. Satisfied at the printed instance
  (Dirac mass: proved `aemeasurable_dirac`, used in the witness) and for genuine random
  variables; it is the measurability needed for lintegral additivity. Harmless.
* Generality: arbitrary Omega, E, sigma-finite countably generated nu, dimensions n, m, d,
  arbitrary coefficients C (no property used), arbitrary measure mu, and an arbitrary (not
  necessarily linear) increment functional incr. All broader than the printed linear-benchmark
  FBSNN batch; the printed claim is the instance mu = Measure.dirac omega_0 (one realised batch),
  incr b i omega (z,u) = <z, DeltaW_i^(b)> + int u dDeltaNtilde_i^(b), C = the linear benchmark,
  n = m = d = 1 (or general).
* Representation: TupleH carries the max of the channel norms (so W_2 on P2(TupleH) differs from
  the paper's by a factor <= 2); irrelevant here since coefficients are arbitrary functions and
  no Lipschitz property is used.
* Witness `sec8_training_bound_hypotheses`: a one-particle zero batch on one step with the
  benchmark at sigma_0 = h_0 = 0, nu = delta_0 — degenerate, but the only hypothesis of (8.1) is
  measurability, which every Dirac-mass instance satisfies, so non-vacuity is clear.

Verdict: broader (arbitrary measure, increment functional and coefficients), with the printed
claim as a recorded instance; no narrowing.
Witness: —
Verdict: broader — Broader than the printed (8.1): the expectation is (1/B) sum_b of a [0,inf]-valued integral
against an arbitrary measure mu on Omega, the step increment is an arbitrary functional
`incr b i omega : R^d (+)_2 L^2(nu) -> R`, and the coefficients and dimensions are arbitrary.
Instantiation giving the printed claim: mu = Measure.dirac omega_0 at the realised training
batch (so E is the batch mean, and the AEMeasurable hypothesis holds by `aemeasurable_dirac`),
incr b i omega (z,u) = <z, DeltaW_i^(b)(omega)> + int u dDeltaNtilde_i^(b)(omega), C the linear
benchmark coefficients (n = m = d = 1), T > 0; then the two conjuncts are exactly
E|C_i^Y|^2 <= N sum_j E|rho_j|^2 for every i < N and N sum_j E|rho_j|^2 = T sum_j tau^{-1}
E|rho_j|^2, with f at the same-batch empirical law.
Disagreements with the author's review (shown 2026-10-19T04:02:04Z): Disagreement on the classification, not on the content. The author records "faithful"; the
proposition is broader than the printed (8.1): the expectation is a [0,inf]-valued integral
against an arbitrary measure mu (the printed training expectation is the instance mu = Dirac at
the realised batch, or a probability for the population reading), the realised increment is an
arbitrary functional of the integrand (the author notes "the identities do not use their form"),
and the coefficients are arbitrary. Under the acceptance rules a proposition broader than the
printed claim should be recorded as broader with the instantiation that gives the printed claim
(mu = Measure.dirac omega_0, incr(z,u) = z DeltaW + int u dDeltaNtilde, C = the linear benchmark).
Minor: the witness is degenerate (one particle, one step, sigma_0 = h_0 = 0, nu = delta_0 on R),
which suffices only because the sole hypothesis is a.e. measurability.
