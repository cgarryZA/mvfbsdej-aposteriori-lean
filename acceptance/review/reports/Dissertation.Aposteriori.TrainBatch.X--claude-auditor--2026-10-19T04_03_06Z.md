### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.X
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 74a4b99afb52a74c0f1eb8a434678af0 (pl-fp-v1:01a8a0618f4dc8775b4c1633371fe3fab12ca203fe52ad7e787d00f115d98b6e)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:03:06Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:38Z):
# Reading: def TrainBatch.X — the candidate's forward state on the batch

Paper: Xhat = (Xhat_i)_{i=0..N} is the candidate's state channel, the forward-Euler state driven
by the network (body.tex 1575-1577); per particle k of the training batch, Xhat_i^(k) in R^n
(R in the scalar linear benchmark on which the FBSNN is run). It is defined at all nodes
i = 0..N (Xhat_N enters the terminal residual and rhohat_N).

A faithful Lean definition: a map (node i in 0..N, particle k) -> R^n (R acceptable for the
scalar benchmark), either a free field of the batch (then IsForwardSimulated must force the
Euler recursion when the paper's "forward-simulated" is assumed) or the Euler recursion itself.
Must be indexed so that node N is available (not only i < N); a total function on Nat with
junk values beyond N is harmless if only i <= N is used.
Comparison (verdict recorded 2026-10-19T03:46:49Z):
# Comparison: def TrainBatch.X vs reading r05

Lean: field X : Fin B -> Fin n -> Fin (N+1) -> Omega -> R, the a-th coordinate of particle b's
forward state at node k (k = 0..N), as a function of the sample point. A free field; the Euler
recursion is imposed by IsForwardSimulated when the paper says "forward-simulated". Node N is
available. R^n is represented by its n coordinates (packaged into EuclideanSpace by xAt), the
standard coordinate representation. Matches the reading.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:02:53Z): none
