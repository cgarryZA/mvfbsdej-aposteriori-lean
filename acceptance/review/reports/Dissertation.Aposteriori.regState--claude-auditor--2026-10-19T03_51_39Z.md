### B:abstract, B:def:Reg, B:discussion, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:zfeedback, B:thm:cont: Dissertation.Aposteriori.regState
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9b90b4f0f77c14f0e7022d71f79af02c (pl-fp-v1:37c53ac1e70d3b39700da7f0b876df4aafe41a17b1938d775e0a55ddde043315)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:39Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def regState

Paper notion: the state part of R(tau) (B:eq:Reg):
  max_{0<=i<=N-1} sup_{t in [t_i,t_{i+1}]} ( E|X_t - X_{t_i}|^2 + E|Y_t - Y_{t_i}|^2 ),
tau = T/N, t_i = i tau. Single sup over t of the sum (body §8.1.1: "a single supremum over t of the
sum of the X- and Y-terms").
Faithful Lean definition: this quantity with the closed cell [t_i,t_{i+1}] (t_{i+1} included),
max over i in {0..N-1}, Euclidean norms. Separate sups (sup X-term + sup Y-term) would differ
(>=, <= 2x). Edge: sSup of unbounded set junk 0 in R -- bounded for X,Y in S^2; empty max at N=0
gives 0 (irrelevant). An ENNReal formulation is acceptable.
Comparison (verdict recorded 2026-10-19T03:46:22Z):
# Comparison: def regState (Reg.lean:56-62)

Lean: sup_{i in range N} sup_{t in Icc t_i t_{i+1}} (lintegral ||stateVec X t - stateVec X t_i||^2 dP
+ lintegral ||stateVec Y t - stateVec Y t_i||^2 dP), t_i = i T/N, in [0, inf].
Against my reading: max_{0<=i<=N-1} sup_{t in [t_i,t_{i+1}]} (E|X_t - X_{t_i}|^2 + E|Y_t -
Y_{t_i}|^2): single sup over the closed cell of the sum, Euclidean norms (stateVec), max over
i < N. Matches exactly; ENNReal avoids the sSup junk; N = 0 gives 0 (empty max), irrelevant.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:51:32Z): none
