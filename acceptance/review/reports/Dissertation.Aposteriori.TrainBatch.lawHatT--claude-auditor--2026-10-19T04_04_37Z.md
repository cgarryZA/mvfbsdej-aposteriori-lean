### B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.lawHatT
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 56bbe2796a109b33e46f30a63cbc4f2d (pl-fp-v1:e237d521dda68b481ea387632bd7d33deb2b2b713fb0b641f055fde5925ceed0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:04:37Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:36:13Z):
# Reading: def TrainBatch.lawHatT — rhohat_N, the training-batch empirical terminal law

Paper (body.tex 1580-1584): "rhohat_N is the training-batch empirical law of Xhat_N":
rhohat_N = (1/B) sum_k delta_{Xhat_N^(k)} in P_2(R^n); g is evaluated at (Xhat_N, rhohat_N) in
both the loss's terminal term and Epi^train's terminal residual r_T^Y.

A faithful Lean definition: the uniform average of Dirac masses at the batch's terminal states
(nonempty batch; probability measure on R^n), or the statistic of it the terminal datum uses
(for the linear benchmark g = G X + Gbar G E X, only the batch mean of Xhat_N). It must be the
law of Xhat at node N (not N-1, not the interior law), the same object in L and in Epi^train.
Same edge case as lawHat: empty batch must be excluded.
Comparison (verdict recorded 2026-10-19T03:48:25Z):
# Comparison: def TrainBatch.lawHatT vs reading r15

Lean: lawHatT omega = P2.empirical (fun b => xAt b (Fin.last N) omega) =
(1/B) sum_b delta_{Xhat_N^(b)(omega)} in P2(R^n) (probability measure by [NeZero B], finite
second moment): the batch empirical law of the forward states at the terminal node N (Fin.last N),
at the same omega. Used by `terminal` (g's law argument), hence identically in the loss and in the
estimator through `mismatch`. Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:04:25Z): none
