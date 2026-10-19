### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.defect
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 373bea195632aeac842244260be5b2a8 (pl-fp-v1:befea180e22431e26d37ccf1af78cd2cc11aaeb1a696523588b8575fa897ea71)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:03:35Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:06Z):
# Reading: def TrainBatch.defect — the per-step backward defect rho_j

Paper (body.tex 1578-1591): rho_j is "the per-step backward defect summed by L",
  rho_j = Yhat_{j+1} - Yhat_j + fhat_j tau - Zhat_j DeltaW_j - int_E Uhat_j DeltaNtilde_j,
for j = 0..N-1, per particle, with fhat_j = f(t_j, Xhat_j, Yhat_j, Zhat_j, Uhat_j, muhat_j) at the
training-batch empirical law muhat_j of the interior tuple at node j. With Mhat = 0 the
cumulative backward residual (3.CY) telescopes to C_i^Y = sum_{j<=i} rho_j.

A faithful Lean definition: for each node j < N and particle k, exactly the expression above
(signs: +Y_{j+1} - Y_j + f tau - Z DeltaW - jump integral), with the driver at the same-batch law
and the batch's own increments; tau = T/N. In the scalar single-mark benchmark the jump
integral is Uhat_j * DeltaNtilde_j (or an L^2(nu) pairing in general). It must not include an
Mhat increment (Mhat = 0) unless Mhat is a field set to 0 in scoring; it must not evaluate f at
the population or pilot law.
Comparison (verdict recorded 2026-10-19T03:47:17Z):
# Comparison: def TrainBatch.defect vs reading r08

Lean: defect b i c omega = Y_{c,i+1} - Y_{c,i} + (T/N) * driver_{c} - incr_i(Z_{c.,i}, U_{c,i}),
with driver = C.f (gridPt T N i) (nodeState b i omega) (lawHat i omega) c, i.e. f at t_i, at the
particle's interior tuple, at the same-batch empirical law. This is the c-th coordinate of
rho_i = Yhat_{i+1} - Yhat_i + fhat_i tau - Zhat_i DeltaW_i - int Uhat_i DeltaNtilde_i (for the
paper's linear increment functional). Signs, tau = T/N, the node indices (i.succ = i+1,
i.castSucc = i) and the absence of an Mhat term all match. Squared norms are formed elsewhere as
sums over c, which is the Euclidean norm on R^m.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:03:25Z): none
