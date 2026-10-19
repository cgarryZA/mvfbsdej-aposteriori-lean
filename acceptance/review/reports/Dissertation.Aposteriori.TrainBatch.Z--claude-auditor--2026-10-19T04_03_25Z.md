### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.Z
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash b887b7016067841da30ed0258ce29157 (pl-fp-v1:eaf8a1dad837ac69c3d099ae8e5782bea08cf7dcad532a8a22315cfc13b77294)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:03:25Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:34:57Z):
# Reading: def TrainBatch.Z — the candidate's Brownian integrand on the batch

Paper: Zhat_i, i = 0..N-1, the network's Z output along the particle's state,
Zhat_i = Z_net(t_i, Xhat_i), in R^{m x d} (R in the scalar benchmark). It enters the backward
per-step defect through Zhat_i DeltaW_i and the coefficients (b, sigma, h, f) through the
interior tuple (Xhat_i, Yhat_i, Zhat_i, Uhat_i) and its batch empirical law muhat_i.

A faithful Lean definition: a map (node i < N, particle k) -> R^{m x d} (R acceptable for the
scalar benchmark; junk at i >= N harmless), a free field (arbitrary output). It must enter both
the martingale term Zhat_i DeltaW_i and the coefficient arguments / interior law. The jump
integrand Uhat must be represented somewhere too (a separate field, or folded into a jump
increment term); if U is absent altogether, the jump channel is lost.
Comparison (verdict recorded 2026-10-19T03:47:08Z):
# Comparison: def TrainBatch.Z vs reading r07

Lean: field Z : Fin B -> Fin m -> Fin N -> Omega -> R^d (+)_2 L^2(nu): for particle b, backward
coordinate c and step i, the pair (Z_{c.,i}, U_{c,i}) — the c-th row of the Brownian integrand
and the c-th component of the jump integrand. Steps 0..N-1 only. Free field.
Against the reading: the Brownian integrand Zhat_i in R^{m x d} and the jump integrand Uhat_i in
L^2(nu; R^m) are both present, re-coordinatised per backward coordinate; nodeState rebuilds
(Z_i, U_i) in R^{m x d} x L^2(nu;R^m) through integrandCoordEquiv.symm, a linear isometric
equivalence (rows of the array; coordinates of L^2(nu;R^m)), so the coefficient arguments and
the empirical law muhat_i see the paper's (Z, U). The martingale term of the defect is
incr_i(Z_{c.,i}, U_{c,i}) = Z_{c.} . DeltaW + int U_c dDeltaNtilde in the paper's instance, i.e. the
c-th coordinate of Z DeltaW + int U dNtilde. So Z enters both places as required, and U is not
lost.
Verdict: faithful with representation choices (Z and U packed into one per-coordinate field).
Witness: —
Verdict: faithful with representation choices — Representation choice: the field stores, per backward coordinate c, the pair (Z_{c.}, U_c) in
R^d (+)_2 L^2(nu) instead of separate Z in R^{m x d} and U in L^2(nu;R^m). This is the isometric
re-coordinatisation integrandCoordEquiv : R^{m x d} (+)_2 L^2(nu;R^m) = (R^d (+)_2 L^2(nu))^m
(rows of Z, coordinates of U), used by nodeState to rebuild the paper's (Z_i, U_i) for the
coefficients and the empirical law, and paired with the increment functional coordinatewise in
the defect, which is the c-th coordinate of Z DeltaW + int U dNtilde. Harmless: a bijective
isometric repackaging.
Disagreements with the author's review (shown 2026-10-19T04:03:20Z): none
