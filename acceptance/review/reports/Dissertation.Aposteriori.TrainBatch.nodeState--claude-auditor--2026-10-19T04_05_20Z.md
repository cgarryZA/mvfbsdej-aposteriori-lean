### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.nodeState
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 16fe29c0fe15932d935b6e11854d78d0 (pl-fp-v1:40a06e0411a40d257e85cfd9326721fba1564e618ba526252fba3a286a524661)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:05:20Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:36:49Z):
# Reading: def TrainBatch.nodeState — the interior tuple at a node

Paper: the coefficients are evaluated at the interior tuple theta_i = (Xhat_i, Yhat_i, Zhat_i,
Uhat_i) in H = R^n x R^m x R^{m x d} x L^2(nu;R^m) (§2.3; body.tex 554-556), per particle; muhat_i
is the empirical law of these tuples over the batch.

A faithful Lean definition: for particle k and node i (< N), the tuple of the four candidate
values at that node, as a point of (a representation of) H — e.g. a product type or a
structure with four components; in the scalar single-mark benchmark R x R x R x R (U as its
single-mark value) is acceptable. It must use the same node index i for all four components
(not Y_{i+1} etc.) and must include Z and U (full-tuple law dependence); for the state-law
benchmark only the X-component matters for the law.
Comparison (verdict recorded 2026-10-19T03:49:04Z):
# Comparison: def TrainBatch.nodeState vs reading r19

Lean: nodeState b i omega = (xAt b i omega, (Y_{c,i})_c, (integrandCoordEquiv.symm (Z_{c,i})_c).fst,
(... ).snd) in TupleH = R^n x R^m x R^{m x d} x L^2(nu;R^m): the four candidate channels at node i
(castSucc i = node i for X and Y; step i for the integrands), the integrands rebuilt from the
per-coordinate pairs by the inverse of the isometric equivalence integrandCoordEquiv. Same node
index for all four; Z and U both included (full-tuple law). Matches.
Representation: TupleH carries the maximum of the four channel norms rather than the paper's
Hilbert norm (documented in Coefficients.lean: within a factor 2); this affects only W_2 and
Lipschitz-type assumptions, not the point itself, and none of the training-bound claims use a
norm on H.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the jump and Brownian integrands are rebuilt from the batch's packed
per-coordinate pairs through integrandCoordEquiv.symm, an isometric linear equivalence, so the
point is the paper's (Zhat_i, Uhat_i); (2) the target TupleH is the product type with the maximum
of the channel norms instead of the Hilbert norm (equivalent within a factor 2); the tuple itself
is the same point, and the claims that use nodeState (the training bounds) use no norm on H.
Disagreements with the author's review (shown 2026-10-19T04:05:15Z): none
