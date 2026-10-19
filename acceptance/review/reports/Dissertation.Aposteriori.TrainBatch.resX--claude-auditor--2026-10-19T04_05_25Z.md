### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.resX
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 4dbcce270caa15c072b4c2a37d246e50 (pl-fp-v1:2c78cd535d7af1d9a32a20dfe7016bb11814b717e95b91aa2939d41a2f16481b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:05:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:36:59Z):
# Reading: def TrainBatch.resX — the cumulative forward residual C_i^X at the same-batch laws

Paper (B:eq:CX), with interior coefficients at muhat_j (Epi^train):
  C_i^X = Xhat_{i+1} - Xhat_0 - sum_{j=0}^{i} (bhat_j tau + sigmahat_j DeltaW_j
                                                + int_E hhat_j DeltaNtilde_j),   i = 0..N-1,
per particle. (Possibly the Lean "resX" is the per-step forward residual
Xhat_{j+1} - Xhat_j - (bhat_j tau + sigmahat_j DeltaW_j + int hhat_j dNt_j), whose partial sums give
C_i^X; either is acceptable if Epi^train uses the cumulative sum.)

A faithful Lean definition: exactly the expression above (cumulative over j = 0..i, i.e. i+1
steps, ending at Xhat_{i+1}), with the drift, forward integrands and increments of the batch at
the same-batch law, and tau = T/N. For a forward-simulated batch it vanishes identically.
Comparison (verdict recorded 2026-10-19T03:49:14Z):
# Comparison: def TrainBatch.resX vs reading r20

Lean: resX b i a omega = X_{a,i+1} - X_{a,0} - sum_{j in Iic i} ((T/N) drift_{j,a} +
incr_j(fwdIntegrand_{j,a})), i : Fin N: the a-th coordinate of the cumulative forward residual
C_i^X = Xhat_{i+1} - Xhat_0 - sum_{j=0}^{i} (bhat_j tau + sigmahat_j DeltaW_j + int hhat_j dNt_j)
(paper's linear increment), cumulative over j = 0..i ending at Xhat_{i+1}, coefficients at the
same-batch laws, tau = T/N. Vanishes for forward-simulated batches (resX_eq_zero). Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:05:20Z): none
