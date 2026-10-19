### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.mismatch
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f5467f190aa187c3a26186defaea3113 (pl-fp-v1:e5cdcb6ea050a07aaee19987f159f7a0c8ca9f326f4964f3ce65f53ec08eb373)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:05:06Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:36:31Z):
# Reading: def TrainBatch.mismatch — a boundary mismatch of the batch candidate

Paper: the boundary residuals of Definition (B:def:Epi), at the training-batch laws:
  terminal mismatch  r_T^Y = Yhat_N - g(Xhat_N, rhohat_N)  (the "common terminal term" shared by
  L and Epi^train, body.tex 1580, 1599), and initial mismatch r_0^X = Xhat_0 - xi_0 (= 0 for
  forward-simulated candidates).
The name most plausibly denotes the terminal mismatch.

A faithful Lean definition (terminal reading): per particle, Yhat_N - g(Xhat_N, rhohat_N), with g
the model's terminal datum evaluated at the batch's own terminal state and the batch empirical
terminal law (not the population law, not node N-1); the same quantity must appear squared and
batch-averaged in both L and Epi^train. (Initial reading: Xhat_0 - xi_0 per particle, xi_0 the
particle's initial sample.) Sign convention irrelevant under the square.
Comparison (verdict recorded 2026-10-19T03:48:44Z):
# Comparison: def TrainBatch.mismatch vs reading r17

Lean: mismatch b c omega = Y^(b)_{c,N}(omega) - terminal_c, terminal = C.g (xAt b (Fin.last N)
omega) (lawHatT omega) c — the c-th coordinate of r_T^Y = Yhat_N - g(Xhat_N, rhohat_N), at the
particle's own terminal state and the batch empirical terminal law. This is the terminal reading
of my r17. It appears squared and batch-averaged in both loss and estimator. Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:04:52Z): none
