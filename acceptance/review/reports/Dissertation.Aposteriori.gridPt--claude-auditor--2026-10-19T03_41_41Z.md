### B:abstract, B:app:inv-admiss, B:app:wp, B:ass:offdiag, B:conv:nodewise, B:cor:uniq, B:def:Dc, B:def:Epi, B:def:Reg, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:eq:training-backward-bound, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:joint-admiss, B:rem:lawplugin, B:rem:nodewise, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec8:training-bound, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:subsec:benchmark-protocol, B:subsec:fulllaw, B:tab:certcard, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.Aposteriori.gridPt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ec0979baedac5e59e16cf05cacc9e0f7 (pl-fp-v1:90d3fea519fff99ba5261ba6407cc3aae0146bb9c3dfbecb9f8982a715dedf18)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:41Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:28:52Z):
Reading of def:Dissertation.Aposteriori.gridPt.

Paper notion: the nodes of the uniform grid pi = {t_i := i tau}_{i=0}^N, tau := T/N
(§3 opening, body.tex l.326; intro 0 = t_0 < ... < t_N = T). Used by the coefficient
evaluations psi_i = psi(t_i, ...), the increments Delta W_i = W_{t_{i+1}} - W_{t_i},
Delta N~_i = N~((t_i,t_{i+1}], .), the filtration F_{t_i}.

Faithful Lean definition: gridPt (T, N, i) = i * (T/N) (equivalently i*T/N), real-valued,
for i = 0..N; t_0 = 0, t_N = T, t_{i+1} - t_i = tau = T/N.
Edge cases to check: N = 0 (paper requires N >= 1; Lean T/0 = 0 gives all nodes 0, junk but
harmless if propositions require N >= 1 or tau > 0); i > N (nodes beyond T: harmless if
only i <= N is used); T > 0 assumed by the paper. Must be the uniform grid (not an
arbitrary partition) since the paper fixes the uniform grid.
Comparison (verdict recorded 2026-10-19T03:33:09Z):
Comparison for def:Dissertation.Aposteriori.gridPt (Dissertation/Aposteriori/Grid.lean:35-36).
Lean: gridPt T N i = (i : ℝ) * (T / N).
Against my reading: t_i = i tau, tau = T/N: exact match, uniform grid, t_0 = 0, t_N = T for
N >= 1. Edge cases: N = 0 gives T/0 = 0 and every node 0 (the paper requires N >= 1; any
proposition must carry N >= 1 or tau > 0, and the junk value cannot create a false
instance of a printed claim on its own); i > N gives nodes past T, unused by the scheme
(indices i <= N). No other choice.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:41:35Z): No disagreement. Addition: the author's review does not mention the junk values; at N = 0 the
Lean gives T/0 = 0 (all nodes 0) and nodes past T for i > N, both outside the paper's range
(N ≥ 1, i ≤ N), which the propositions exclude (NeZero N, Fin indices).
