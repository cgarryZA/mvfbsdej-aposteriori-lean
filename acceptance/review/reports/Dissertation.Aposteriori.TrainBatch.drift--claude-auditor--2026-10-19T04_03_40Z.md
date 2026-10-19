### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.drift
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 4dbcce270caa15c06218953340b7845d (pl-fp-v1:667fb5ea22e59c211973a382163270f25b99dc8149f64da3bc111931e8d3b949)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:03:40Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:16Z):
# Reading: def TrainBatch.drift — the forward drift coefficient b

Paper: b : [0,T] x H x P_2(H) -> R^n, deterministic jointly Borel (§2.3); along the candidate,
bhat_i = b(t_i, Xhat_i, Yhat_i, Zhat_i, Uhat_i, muhat_i) with, in training, muhat_i the batch
empirical law of the interior tuple at node i (body.tex 1576-1590). On the linear benchmark
b = abar G^+G E X - beta_1 G^T Y; the McKean–Vlasov term E X is the batch particle mean.

A faithful Lean definition: either a field of the batch giving the coefficient as a function of
(time or node, interior state point, law) — arbitrary deterministic coefficient, in which case
the training bound is stated for arbitrary b (broader; harmless since no property of b is used)
— or the benchmark drift. Its law argument must be fed the same-batch empirical law (or a
statistic of it, e.g. the batch mean, for the state-law benchmark) when evaluated along the
batch. Being a free field is fine; it must not be evaluated at a law other than muhat_i in the
forward recursion and in C^X.
Comparison (verdict recorded 2026-10-19T03:47:24Z):
# Comparison: def TrainBatch.drift vs reading r09

Lean: drift b i a omega = C.b (gridPt T N i) (nodeState b i omega) (lawHat i omega) a — the a-th
coordinate of bhat_i = b(t_i, Theta_i^(b), muhat_i) with t_i = i T/N, the particle's interior
tuple and the same-batch empirical tuple law. The coefficient b is an arbitrary field of Coeffs
(time, point of H, P2 law) -> R^n, so statements quantified over C cover the linear benchmark
drift as an instance. It is the evaluation used both in the forward recursion
(IsForwardSimulated.step) and in resX. Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:03:35Z): none
