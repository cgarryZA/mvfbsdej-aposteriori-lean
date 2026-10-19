### B:abstract, B:def:incr-adm, B:lem:kw, B:rem:finiteinf, B:sec3:kw-unique, B:sec8:lsmc-identities, B:sec:scheme: Dissertation.Aposteriori.gridDW
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 58e686f20f263f72aab8e628aee06da7 (pl-fp-v1:13295d7adaed301bd82d4c4b61148e1bc398b4433ef31b469ab1821e5ef2a5e0)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:38Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:30Z):
# Reading (locked): def gridDW

Paper notion: Definition 3.3: DeltaW_i := W_{t_{i+1}} - W_{t_i}, i=0..N-1, on the uniform grid
t_i = i tau, tau = T/N; W the d-dimensional standing Brownian motion (independent of N, Brownian
w.r.t. the enlarged filtration).
Faithful Lean definition: omega |-> W(t_{i+1},omega) - W(t_i,omega) in R^d (EuclideanSpace or
Fin d -> R), with t_i = i*T/N (so t_N = T). Edge cases: for i >= N (outside the range) any value is
irrelevant if never used; division T/N at N=0 gives 0 in Lean (all t_i = 0, DeltaW = 0) -- harmless
if N >= 1 is assumed where it matters. Must use the genuine standing Brownian motion, not a
generic process.
Comparison (verdict recorded 2026-10-19T03:45:44Z):
# Comparison: def gridDW (Dissertation/Aposteriori/Def33.lean:72-75)

Lean: gridDW D tau i j omega := (D.W.W j).W (gridNode tau (i+1)) omega - (D.W.W j).W (gridNode tau i)
omega, gridNode tau i = i * tau.
Against my reading: DeltaW_i = W_{t_{i+1}} - W_{t_i} of the standing d-dim Brownian motion
(D.W, a MultidimBrownianMotion of the Levy driver), coordinate j, grid t_i = i tau. Matches. The
grid is parametrised by tau (> 0 at the use sites, via levyL2GridDriversEnl's htau) rather than by
T/N; with T = N tau the nodes coincide (gridPt T N i = i T/N elsewhere). Coordinatewise real
values instead of an R^d vector: a representation. i : N unbounded: values for i >= N unused.
W is Brownian for the enlarged filtration (isBrownianFiltration_enlJoint).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:51:32Z): none
