### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.xAt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 21016ffb617b039a6ae5442e724a8f2f (pl-fp-v1:f18d357e51f2302f447e3429481849f8eda7bb9d6c536e5e105d15d36e17d7ca)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:05:53Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:23Z):
# Reading: def TrainBatch.xAt — the batch's state values at a node (helper)

Paper: the McKean–Vlasov terms use the batch values of Xhat at a node (for muhat_i, rhohat_N, the
particle mean of Xhat_i, Xhat_N). "xAt i" plausibly is the family (Xhat_i^(k))_k of the batch at
node i (or a particle's state at node i), i = 0..N.

A faithful Lean definition: for node i (0..N), the vector/family of Xhat_i over the particles
(or of one particle), taken from the same candidate channel X used in the residuals; available
at node N for the terminal law. Any re-indexing must match (node i of the candidate = t_i).
Comparison (verdict recorded 2026-10-19T03:49:33Z):
# Comparison: def TrainBatch.xAt vs reading r23

Lean: xAt b k omega = toLp 2 (fun a => X b a k omega) in EuclideanSpace R (Fin n): one particle's
forward state at node k = 0..N, packaged from the coordinates of the X field (Euclidean norm on
R^n). Used for the interior tuple (node i = castSucc i) and for the terminal law (Fin.last N).
Matches the "one particle's state at node i" reading; the batch family is fun b => xAt b k omega.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:05:42Z): none
