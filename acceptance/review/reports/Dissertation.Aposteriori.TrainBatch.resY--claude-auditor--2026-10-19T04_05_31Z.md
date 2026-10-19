### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.resY
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 373bea195632aeacffce2d24729b49e9 (pl-fp-v1:7a8262b9f1f9440efe2cd8cb4122850518ef04cfe8c09c4826935ebe70b55e75)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:05:31Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:08Z):
# Reading: def TrainBatch.resY — the cumulative backward residual C_i^Y at the same-batch laws

Paper (B:eq:CY) with Mhat = 0 and the driver at muhat_j:
  C_i^Y = Yhat_{i+1} - Yhat_0 + sum_{j=0}^{i} (fhat_j tau - Zhat_j DeltaW_j
                                                - int_E Uhat_j DeltaNtilde_j) - Mhat_{i+1},
i = 0..N-1, per particle; by telescoping C_i^Y = sum_{j<=i} rho_j with rho_j the per-step defect
(body.tex 1590-1591).

A faithful Lean definition: either the (B:eq:CY) expression with Mhat = 0, or the partial sum
sum_{j=0}^{i} rho_j of the same defects the loss L sums (equal by telescoping; a representation
choice). It must run over j = 0..i (i+1 terms), use the same-batch law in f, and the batch's own
increments. If the Lean includes a general Mhat field, scoring sets it to 0.
Comparison (verdict recorded 2026-10-19T03:49:21Z):
# Comparison: def TrainBatch.resY vs reading r21

Lean: resY b i c omega = Y_{c,i+1} - Y_{c,0} + sum_{j in Iic i} ((T/N) driver_{j,c} -
incr_j(Z_{c.,j}, U_{c,j})): the c-th coordinate of (B:eq:CY) with Mhat = 0,
C_i^Y = Yhat_{i+1} - Yhat_0 + sum_{j=0}^{i} (fhat_j tau - Zhat_j DeltaW_j - int Uhat_j dNt_j), f at the
same-batch law, the batch's own increments, j = 0..i. Defined in the paper's form; the
telescoping identity C_i^Y = sum_{j<=i} rho_j is the proved lemma resY_eq_sum_defect. Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:05:25Z): none
