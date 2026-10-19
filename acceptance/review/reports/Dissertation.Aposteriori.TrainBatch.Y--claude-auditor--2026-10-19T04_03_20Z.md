### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.Y
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 1d224b5482c47d8c8004b7ad690906af (pl-fp-v1:b19a36e2f82b50c84d217095ec42ce17da2489b6a594324f244f6c404ccf5b36)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:03:20Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:47Z):
# Reading: def TrainBatch.Y — the candidate's value channel on the batch

Paper: Yhat_i, i = 0..N, the network's value output along the particle's state,
Yhat_i = Y_net(t_i, Xhat_i) (body.tex 1575-1583), in R^m (R in the scalar benchmark). Node N
is needed (terminal residual Yhat_N - g(Xhat_N, rhohat_N), and Yhat_{i+1} in rho_i for i=N-1).

A faithful Lean definition: a map (node i in 0..N, particle k) -> R^m (R acceptable), either a
free field (arbitrary network output: the bounds (8.1) and Epi^train <= max(1,T)L hold for any
outputs, so no constraint is needed) or a composition with a network map of (t, x). Must be
available at node N. No optimality or regularity assumption should be built in.
Comparison (verdict recorded 2026-10-19T03:46:56Z):
# Comparison: def TrainBatch.Y vs reading r06

Lean: field Y : Fin B -> Fin m -> Fin (N+1) -> Omega -> R, the c-th coordinate of particle b's
backward value at node k = 0..N. Free (arbitrary network output), available at node N (used by
mismatch and by defect at step N-1). No optimality or regularity built in. Coordinates of R^m as
Fin m -> R, packaged by toLp 2 in nodeState. Matches the reading.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:03:07Z): none
