### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 821cf4bec1f33f0a0000000000000000 (pl-fp-v1:881c04955d0eda3608457bc8e9483355e8a86cce0d975f9be95367ee3867d2fa)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:05:15Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:36:39Z):
# Reading: def TrainBatch.mk — the constructor of the training-batch structure

This is the constructor of TrainBatch; its type lists the data of a batch. Per the reading of
TrainBatch (r02): a grid (N, T or tau), a finite nonempty particle set, per-particle initial
samples, per-particle per-node driving increments (Brownian, compensated Poisson / jump
integral), candidate channels Xhat, Yhat, Zhat, Uhat per particle and node (free network
outputs), and the coefficients b, sigma, h, f, g (with law arguments).

A faithful constructor: its fields are these data with the right index ranges and types; any
constraint fields (e.g. nonemptiness of the batch, T > 0, N >= 1) are harmless if they hold in
the paper's setting (B = 2048, N = 40, T = 1); a field that constrains the network outputs or
the coefficients beyond the paper (e.g. requiring zero defects, specific values) would narrow
the claims. The constructor must be inhabitable by a genuine batch (otherwise everything
quantified over batches is vacuous).
Comparison (verdict recorded 2026-10-19T03:48:53Z):
# Comparison: def TrainBatch.mk vs reading r18

The constructor takes the four data fields X, Y, (Z,U) per backward coordinate, and the
increment functional, with the index ranges of r02/c02 (nodes 0..N for X, Y; steps 0..N-1 for
the integrands and increments) and no constraint fields at all. Grid, coefficients and initial
samples are external parameters of the derived definitions (packaging), B >= 1 is imposed at
use sites by [NeZero B]. Nothing restricts the network outputs or coefficients; the constructor
is trivially inhabitable by any genuine batch (e.g. the witness zeroBatch, or a batch with the
linear increment functional). The same representation choices as TrainBatch apply (packed
(Z_{c.}, U_c), increment as an arbitrary functional).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices (those of TrainBatch): the constructor's arguments are the candidate
values X, Y, the packed per-coordinate integrands (Z_{c.}, U_c) in R^d (+)_2 L^2(nu) (isometric
re-coordinatisation of (Z, U)), and the increment as an arbitrary functional w |-> I_i w (the
paper's instance is z.DeltaW + int u dDeltaNtilde); grid, coefficients, initial samples and B >= 1
are supplied at use sites. No constraint fields, so nothing narrows the class of batches, and the
constructor is inhabited by every paper batch.
Disagreements with the author's review (shown 2026-10-19T04:05:06Z): none
