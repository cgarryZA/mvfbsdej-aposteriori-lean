### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.loss
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 1c573cdab736b698b8f5eaebc0390d67 (pl-fp-v1:1f2ae36cca4106c09bc6d10969cef0b3ef04c56efd648ae5353da248073962a5)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:04:52Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:36:22Z):
# Reading: def TrainBatch.loss — the grid-scaled consistency loss L

Paper (body.tex 1578-1583):
  L = E|Yhat_N - g(Xhat_N, rhohat_N)|^2
      + sum_{i=0}^{N-1} tau^{-1} E|Yhat_{i+1} - Yhat_i + fhat_i tau - Zhat_i DeltaW_i
                                 - int_E Uhat_i DeltaNtilde_i|^2,
with fhat_i at the batch empirical law muhat_i, g at rhohat_N, E the batch mean over the
training particles, tau = T/N. The per-step summands are |rho_i|^2 weighted by tau^{-1}; there
is no forward term in L (the forward channel is simulated).

A faithful Lean definition: exactly terminal term + sum_i tau^{-1} * (batch mean of |rho_i|^2),
with the same rho_i (defect) and the same terminal residual as Epi^train uses. Edge case:
tau^{-1} with tau = 0 (N = 0 or T = 0) is junk 0 in Lean; the paper has T > 0, N >= 1. The
weight must be tau^{-1} (not tau, not 1), and the sum over i = 0..N-1.
Comparison (verdict recorded 2026-10-19T03:48:38Z):
# Comparison: def TrainBatch.loss vs reading r16

Lean: loss = (1/B) sum_b ( sum_c E|mismatch_c^(b)|^2 + (ofReal(T/N))^{-1} * sum_{i : Fin N}
sum_c E|defect_{i,c}^(b)|^2 ), E = lintegral against mu, values in [0, infinity].
With the paper's E = batch average of the expectation: L = E|Yhat_N - g(Xhat_N, rhohat_N)|^2 +
sum_{i<N} tau^{-1} E|rho_i|^2, tau = T/N; the same rho_i (defect) and the same terminal mismatch
as in the estimator; weight tau^{-1}, sum over i = 0..N-1; no forward term. Matches.
Edge case: for T <= 0, ofReal(T/N) = 0 and its inverse is infinity in [0, infinity] (not 0); the
paper has T > 0 and the statement using loss (sec8_training_bound) assumes 0 < T, so the junk
value is never reached there.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the training expectation is (1/B) sum_b of a lintegral against a
measure mu on the sample space (batch mean at the Dirac mass of the realised batch); (2) values in
[0, infinity] with tau^{-1} = (ofReal(T/N))^{-1}, which equals the paper's 1/tau for T > 0 (the
only case used; for T <= 0 it is infinity, never reached because the statement assumes 0 < T);
(3) squared Euclidean norms as coordinate sums.
Disagreements with the author's review (shown 2026-10-19T04:04:37Z): Minor: (1) as for the estimator, the expectation is the particle average of a lintegral against an
arbitrary measure mu, the batch mean being the instance mu = Dirac at the realised batch, not the
particle average alone; (2) the review does not record the edge case tau^{-1} =
(ofReal(T/N))^{-1} = infinity for T <= 0 (in [0, infinity], 0^{-1} = infinity), which is harmless
only because every statement using the loss assumes 0 < T. No disagreement on the content.
