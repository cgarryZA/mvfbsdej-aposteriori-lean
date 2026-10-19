### B:eq:training-backward-bound, B:sec8:training-bound: Dissertation.Aposteriori.TrainBatch.driver
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 373bea195632aeac2fd791156719c826 (pl-fp-v1:f639cf6224c0fd77d729351e3e2b127d359f909478d4a5b7140592bf8d8ea565)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:03:52Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:22Z):
# Reading: def TrainBatch.driver — the backward generator f

Paper: f : [0,T] x H x P_2(H) -> R^m, deterministic jointly Borel (§2.3); along the candidate,
fhat_j = f(t_j, Xhat_j, Yhat_j, Zhat_j, Uhat_j, muhat_j), in training at the batch empirical law
muhat_j of the interior tuple at node j (body.tex 1580-1590). On the linear benchmark
f = beta_2 G X + cbar G E X, E X the batch particle mean.

A faithful Lean definition: a coefficient (field) taking (time/node, interior state point, law)
to R^m (R for the scalar benchmark), evaluated along the batch at the same-batch empirical law.
An arbitrary f is fine (the bounds use no property of f). It must enter rho_j as + fhat_j tau.
Comparison (verdict recorded 2026-10-19T03:47:29Z):
# Comparison: def TrainBatch.driver vs reading r10

Lean: driver b i c omega = C.f (gridPt T N i) (nodeState b i omega) (lawHat i omega) c — the c-th
coordinate of fhat_i = f(t_i, Theta_i^(b), muhat_i) at t_i = i T/N, the particle's interior tuple
and the same-batch empirical law; f an arbitrary Coeffs field (covers the benchmark). It enters
defect and resY as + (T/N) * driver. Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T04:03:40Z): none
