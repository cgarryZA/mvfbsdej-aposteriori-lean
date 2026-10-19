### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.terminal
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f5467f190aa187c3b032d659f5b5f30c (pl-fp-v1:1744f62374756c11392f38cd7408507c2323b76d8de1ba35e54526bd5e1fc61f)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:05:42Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:15Z):
# Reading: def TrainBatch.terminal — the terminal datum g (at the batch terminal law)

Paper: g : R^n x P_2(R^n) -> R^m deterministic Borel (§2.3); in training it is evaluated at
(Xhat_N, rhohat_N), rhohat_N the batch empirical law of Xhat_N (body.tex 1580-1590). On the
linear benchmark g = G X + Gbar G E X (E X the batch mean of Xhat_N).

A faithful Lean definition: the terminal coefficient as a function of (terminal state point,
terminal law) (a free field: the bounds use no property of g), or its evaluation
g(Xhat_N^(k), rhohat_N) per particle. Its law argument must be the empirical law of Xhat at node
N of the same batch; it must be the same evaluation in L and in Epi^train.
Comparison (verdict recorded 2026-10-19T03:49:26Z):
# Comparison: def TrainBatch.terminal vs reading r22

Lean: terminal b c omega = C.g (xAt b (Fin.last N) omega) (lawHatT omega) c — the c-th coordinate
of g(Xhat_N^(b), rhohat_N), at the particle's terminal state and the batch empirical law of the
terminal forward states; g an arbitrary Coeffs field (R^n x P2(R^n) -> R^m). Used through
mismatch identically in loss and estimator. Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:05:31Z): none
