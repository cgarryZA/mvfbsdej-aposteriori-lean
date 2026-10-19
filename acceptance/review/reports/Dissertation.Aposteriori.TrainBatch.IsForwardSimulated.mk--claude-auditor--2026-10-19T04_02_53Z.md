### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.IsForwardSimulated.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f3163b77307c7e100000000000000000 (pl-fp-v1:ca440391d1fda4eb2a1bfe4072ee17a8a31b868901426ba4d7f6d8495d3b912c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:02:53Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:28Z):
# Reading: def TrainBatch.IsForwardSimulated.mk — constructor of the forward-simulation predicate

This is the constructor of the predicate IsForwardSimulated (a structure-valued Prop). The paper
notion is that of r03: a batch is forward-simulated when (a) every particle's Xhat_0 equals its
initial sample xi_0 and (b) every particle's Xhat satisfies the forward-Euler recursion
Xhat_{i+1} = Xhat_i + bhat_i tau + sigmahat_i DeltaW_i + int hhat_i DeltaNtilde_i at the
same-batch empirical laws muhat_i, for all i < N.

A faithful constructor takes exactly the proofs of these conditions (one field per condition or
one combined field) and nothing else: no extra field restricting Y, Z, U, the backward channel,
the batch size or the coefficients. Its argument types must be the equalities above for all
particles and all nodes i < N (or the equivalent vanishing of r_0^X and of each forward
per-step residual).
Comparison (verdict recorded 2026-10-19T03:46:42Z):
# Comparison: def TrainBatch.IsForwardSimulated.mk vs reading r04

The constructor takes exactly two arguments: the initial equalities X^(b)_{a,0} = xi_0^(b)_a for
all b, a, omega, and the Euler-step equalities X_{a,i+1} = X_{a,i} + (T/N) drift_a +
incr_i(fwdIntegrand_a) for all b, a, i : Fin N, omega, with drift and forward integrand at the
same-batch empirical law. No further field (nothing on Y, Z, U, the backward channel, B or the
coefficients). Matches the reading (conditions (a) and (b), one field each).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:02:48Z): none
