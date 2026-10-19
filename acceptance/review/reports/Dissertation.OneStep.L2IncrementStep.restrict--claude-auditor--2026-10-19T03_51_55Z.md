### B:abstract, B:def:incr-adm, B:lem:kw, B:rem:finiteinf, B:sec3:kw-unique, B:sec8:lsmc-identities, B:sec:scheme: Dissertation.OneStep.L2IncrementStep.restrict
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 4eb471c31fc97661eb07b069798a6f56 (pl-fp-v1:607ded70333968118ca4d6b9936daf371473e591c5340f68e057bd51acc064d4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:51:55Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:31Z):
# Reading (locked): def OneStep.L2IncrementStep.restrict

Paper notion (implementation name). "L2IncrementStep" presumably packages one step's driving
increments as maps on L^2 spaces satisfying the increment identities of Definition 3.3 (conditional
mean zero, Brownian isometry tau I_d, jump isometry tau int a a'^T dnu, Brownian-Poisson
orthogonality) for F_{t_i}-measurable square-integrable integrands. "restrict" presumably restricts
such a step to a subclass: (a) to integrands in a closed subspace (e.g. the feature span V_J, where
§8.1.5 says the covariance-completed increments satisfy Definition 3.3's identities "for integrands
in V_J" w.r.t. the full Levy measure), or (b) to a smaller sigma-algebra / sub-filtration.
Faithful Lean definition: the restricted object must keep the same increment maps (same DeltaW_i,
same jump integral) and assert the Definition 3.3 identities exactly for the restricted class; it
must not change the measure nu, tau, or the conditioning sigma-algebra F_{t_i} except as the
restriction says. Any statement using a restricted step must only claim what holds on the
restricted class (paper: "for integrands in V_J"; Remark 6.6 "applies within the feature span on
which the increment isometries hold").
Comparison (verdict recorded 2026-10-19T03:47:34Z):
# Comparison: def OneStep.L2IncrementStep.restrict (L2IncrementStep.lean:271-278)

Lean: for S : L2IncrementStep mu H m m' tau (I : lpMeas H m -> L^2(mu) continuous linear with
||I U||^2 = tau ||U||^2, I U orthogonal to square-integrable m-measurable reals, I U m'-measurable)
and a linear isometry e : H' ->_li H, S.restrict e : L2IncrementStep mu H' m m' tau with
I := S.I o lpMeasCompL e (U |-> I(e o U)); the three properties are inherited (norm via
norm_lpMeasCompL).
Against my reading (option (a)): restriction of a step's integrand domain to an isometrically
embedded subspace, keeping the same increment map, the same tau, the same sigma-algebras m (=F_{t_i})
and m' (=F_{t_{i+1}}), and the Definition 3.3 identities on the restricted class only. Matches:
nothing but the integrand domain changes; used with jumpIntegrand to obtain the jump component
int a DeltaNt_i (gridJump). The structure L2IncrementStep encodes the Definition 3.3 identities in
L^2 form (isometry, orthogonality to the past = conditional mean zero, adaptedness); restriction
preserves them exactly on the subspace.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:51:46Z): none
