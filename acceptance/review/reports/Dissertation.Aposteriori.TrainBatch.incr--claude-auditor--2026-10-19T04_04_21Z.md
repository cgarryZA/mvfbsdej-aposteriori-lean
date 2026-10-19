### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.incr
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 29888bbafff43c0d0892986ec3df37e9 (pl-fp-v1:bd0572c442a49cd1c5f434a3d2fd1ae50dc717aeaa1b83d3f880ff2f561b94a4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:04:21Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:56Z):
# Reading: def TrainBatch.incr — the driving-noise increments / backward martingale increment

Paper: Definition (B:def:incr-adm): DeltaW_i = W_{t_{i+1}} - W_{t_i} and
DeltaNtilde_i(de) = Ntilde((t_i,t_{i+1}], de); in the training batch each particle k carries its
own increments DeltaW_i^(k), DeltaNtilde_i^(k) (independent driving noise per particle). They enter
rho_j through - Zhat_j DeltaW_j - int Uhat_j DeltaNtilde_j and the forward step through
sigmahat_i DeltaW_i + int hhat_i DeltaNtilde_i.

A faithful Lean definition: the per-particle, per-node increments (Brownian in R^d, Poisson as a
compensated random measure increment or, for the single mark, a scalar compensated count
increment), or — if "incr" is the backward martingale increment — the value
Zhat_j DeltaW_j + int Uhat_j DeltaNtilde_j for node j < N. Since the bounds (8.1) and
Epi^train <= max(1,T)L are deterministic Cauchy–Schwarz/algebraic facts valid for any values,
free (arbitrary real) increments are acceptable as a representation; the same increment must
appear in the loss's defect and in the estimator's C^Y (no mismatch between the two).
Comparison (verdict recorded 2026-10-19T03:48:09Z):
# Comparison: def TrainBatch.incr vs reading r13

Lean: field incr : Fin B -> Fin N -> Omega -> (R^d (+)_2 L^2(nu) -> R): for particle b and step i,
the realised increment as a functional w = (z, u) |-> I_i^(b) w. The paper's instance is the
linear functional (z, u) |-> z . DeltaW_i^(b) + int_E u dDeltaNtilde_i^(b) built from the particle's
own Brownian and compensated-Poisson increments. The Lean field is an arbitrary function (no
linearity, no distributional property), which generalises; the same functional is applied in the
defect (to (Z_{c.}, U_c)), in resY, in the forward step and in resX (to (sigma_{a.}, h_a)), so the
loss and the estimator see the same increments. The training bounds are algebraic (no isometry
used), so the generalisation is harmless. Matches the reading's "free increments acceptable".
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choice: the driving noise of a particle over a step is represented by its action
w = (z,u) |-> I_i w on integrands, as an arbitrary real functional, instead of explicit DeltaW_i in
R^d and a compensated-Poisson increment. The paper's batch is the instance I_i(z,u) = z.DeltaW_i +
int u dDeltaNtilde_i; the same functional is used consistently in the defect, the residuals and
the forward step, and the claims using it need no property of the increments (Cauchy-Schwarz
and algebra only), so statements over all batches only become broader.
Disagreements with the author's review (shown 2026-10-19T04:04:17Z): none
