# Readings at the current passages

Reviewer: `claude-auditor`, a model of the same family as the author of the statements.
Each entry reads a declaration beside every passage of the manuscript that names it, as
the passages are now, with what changed since the earlier reading; its marker records the
digest of every passage read.

* `APosteriori.PaperSpec.app_rank_floor` (`B:app:rank-closure`, `B:app:rank-floor`). First
  (blind) reading. B:app:rank-closure (appendices.tex 196-199): Assumption 2.5 supplies beta1 > 0
  when n > m (Case A) and alpha, beta2 > 0 when m > n (Case B). B:app:rank-floor (208-218) sets
  mu_star = beta1, min{alpha, beta2}, max{beta1, min{alpha, beta2}} for n > m, m > n, n = m, and
  says Case B is invoked only with alpha > 0. The proposition assumes exactly the sign and rank
  conditions of Assumption 2.5, writes mu_star as the display's case split, and concludes mu_star >
  0, alpha > 0 when n < m, and alpha > 0 when n = m with beta1 <= min{alpha, beta2}. Representation
  choices: dimensions are bare naturals, G abstracted away (injectivity is another clause); Case B
  "invoked" at n = m is read as min{alpha, beta2} being the larger floor, ties included, covering
  any tie-break and Lemma A.1's branch beta1 = 0. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_rank_floor ed839d34f480cba1dbe292bc88ca3149 by=claude-auditor source=B:app:rank-closure@71c1b2a9e946ed308b62ee1c469298c6a7e3e9d6635e2effab5b051fcf4ed736 source=B:app:rank-floor@beb5cf947bc9e78723967922824b245708f96914a2065bf2d50284401cbd0518 -->

* `APosteriori.PaperSpec.fig_mmart_conditional_energy` (`B:fig:mmart`). First (blind) reading.
  B:fig:mmart (body.tex 1919-1924) defines v_i(x) = E[|Delta M_i|^2 | X_i = x], in closed form from
  the one-step characteristic function, and says the conditional energy varies periodically with the
  state. For every exact discrete solution of the sec. 8.1.3 benchmark with k != 0, the proposition
  states E[|Delta M_i|^2 | X_i] = v_i(X_i) a.s., with v_i the energy of the closed-form increment at
  frozen state x; v_i(x) = (eps^2/2)(|Psi_{i+1}|^2 E|R_i|^2 - Re(e^{2ikx} Psi_{i+1}^2 E[R_i^2]));
  period pi/k; and non-constancy iff eps != 0 and E[R_i^2] != 0. Representation choices: general nu
  and h0 in L^2(nu) on the enlarged filtration; remainder moments left as integrals; "varies" as
  that characterisation. Read for every parameter the sentence is false: E[R_i^2] = 0 (one mark, k
  h0 = pi, k^2 sigma0^2 = 4 nu(E)) makes v_i constant; the plotted parameters are not printed.
  Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.fig_mmart_conditional_energy ed839d34f480cba16adbbd51ca2f9262 by=claude-auditor source=B:fig:mmart@09fe6e287e9559f3cbed523813cbb513ed927bc801bc7a02db9428de71dea6f5 -->

* `APosteriori.PaperSpec.sec6_discrete_martingale_vanishes` (`B:sec6:martingale-vanishes`). First
  (blind) reading. B:sec6:martingale-vanishes (body.tex 924-926) says, after Proposition 6.6, that
  E|M^pi_N|^2 vanishes as tau -> 0. The proposition carries exactly the hypotheses of Proposition
  6.6 as its own statement does: joint Borel coefficients (sec. 2.3), Assumptions 2.2-2.5 with G of
  full rank, Assumption 6.4, the initially enlarged Brownian-Poisson basis, and a continuous
  solution in S with initial datum xi0. It concludes: for every eps > 0 some N0 gives sum_c
  E|M^pi_{c,N}|^2 <= eps for all N >= N0 and every exact discrete solution started at xi0.
  Representation choices: tau -> 0 along tau = T/N; the continuous solution assumed (the paper takes
  its existence from the companion well-posedness paper); uniformity over discrete solutions, which
  for small tau are unique. "No continuous counterpart" is Definition 6.1's remark, not this
  clause's content. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec6_discrete_martingale_vanishes ed839d34f480cba1f594d9d295f83aed by=claude-auditor source=B:sec6:martingale-vanishes@d61776f7ad9411190913ac5f7057ae1ca821829777b8fb752ca1cd3a69ffb995 -->

* `APosteriori.PaperSpec.sec8_benchmark_state_law` (`B:sec8:linear-benchmark`). First (blind)
  reading. B:sec8:linear-benchmark (body.tex 1171-1185) prints b = abar G+G EX - beta1 G* Y, sigma =
  sigma0 - beta1 G* Z, h(e) = h0 - beta1 G* U(e), f = beta2 GX + cbar G EX, g = GX + Gbar G EX, and
  says the mean field enters only through EX, so the benchmark is the state-law specialisation of
  sec. 2.3 (interior law restricted to Law(X)). The proposition states, for every G, scalars and
  floors, that the benchmark's coefficients are the lift, reading the interior law at its
  X-marginal, of explicit state-law coefficients using the law only through its barycentre, as g
  does. Representation choices: EX as the barycentre (in the benchmark, the X-channel of the
  tuple-law mean); G+G as the projector onto (ker G)^perp, identified with the pseudoinverse in
  another clause; general nu and h0 in L^2(nu); no rank hypothesis, the identity holding for every
  G. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_state_law ed839d34f480cba1b32db6042a5c5351 by=claude-auditor source=B:sec8:linear-benchmark@76fef5c1b5d8b46d18700f67b9c14aaac995133bd10f40fdc2aa9a675b68b3d2 -->

* `APosteriori.SolutionS` (`B:sec2:solution-class`). B:sec2:solution-class (body.tex
  193-205) defines S^2(R^j) as the cadlag adapted V with sup_{t<=T} E|V_t|^2 < inf, H^2_W and H^2_N
  as the predictable integrands of finite energy, and a square-integrable solution as one of (1.1)
  lying in their product. SolutionS is PaperWeakSolution (X, Y adapted on [0,T], every path
  right-continuous on [0,T), left limits a.s.; Z predictable, U marked predictable, both of finite
  energy and zero off [0,T]; both identities of (1.1) on one full-measure set) plus X_supE and
  Y_supE, the supremum over [0,T] of E|.|^2, not E sup. The passage text and the declaration are
  unchanged since the earlier independent reading, whose representation choices stand: coordinate
  families, cadlag as right-continuity plus a.s. left limits, the measurability and energy fields
  with a representative gamma of h that the standing assumptions supply, and the filtration as a
  parameter. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.SolutionS 327523dba68d2a760000000000000000 by=claude-auditor source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->

* `APosteriori.SolutionSEnl` (`B:eq:mvfbsdej`, `B:sec2:solution-class`). B:eq:mvfbsdej
  (body.tex 7-21) was widened from the display to its whole sentence: a Brownian motion W and an
  independent compensated Poisson random measure with sigma-finite intensity dt nu(de); Theta_t the
  full tuple with law mu_t; the jump coefficient at the predictable tuple Theta_s^- and its law.
  B:sec2:solution-class (193-205) is unchanged. SolutionSEnl is SolutionS over enlJoint, the usual
  augmentation of the driver's joint filtration enlarged at time 0 by a sigma-algebra independent of
  it, which is the basis of section 2.1. The driver is a LevyDriver, whose W and N generate
  independent sigma-algebras, with [SigmaFinite nu]; b, sigma, f are evaluated at lawP2 of the full
  tuple, and jump_rep reads h at (X_{s-}, Y_{s-}, Z_s, U_s) and its law. The added lines state
  nothing the declaration lacks. Representation choices are those of SolutionS. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-auditor source=B:eq:mvfbsdej@d2ae5e5d4a320c35ac935e8967b2ff2e0a0f43dfaf7904ee274389660c17f9f0 source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->

* `APosteriori.TrainBatch` (`B:sec3:zero-M-scoring`). B:sec3:zero-M-scoring (body.tex
  592-593) says a solver output without an orthogonal-martingale component is scored with M-hat = 0,
  the remaining backward variation appearing in C_i^Y. TrainBatch, the training batch of section
  8.2.1, carries forward and backward states, the integrands (Z_{c.}, U_c) and the realised
  increment functional of each particle, and no martingale field, so every residual built from it
  scores M-hat = 0 (resY has no M-hat_{i+1} term). The passage is unchanged and was first read
  beside this declaration by the author; this is its first independent reading at that text. It
  covers the training batch; the split-sample solvers state the convention elsewhere, as the scope
  note records. The earlier representation choices stand: grid, coefficients and initial data as
  parameters, the network not represented, an arbitrary increment functional used consistently, B >=
  1 imposed at each use. Verdict: faithful with representation choices.
  <!-- retired def-review: APosteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-auditor source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

* `APosteriori.TrainBatch.estimator` (`B:sec3:zero-M-scoring`). B:sec3:zero-M-scoring
  (body.tex 592-593): a solver output with no orthogonal-martingale component is scored with M-hat =
  0, any remaining backward variation appearing in C_i^Y. TrainBatch.estimator is the four-term
  estimator of Definition 3.9 at the same-batch laws, averaged over the particles: initial residual
  plus terminal mismatch, then the maxima over i < N of the averaged E|C_i^X|^2 and E|C_i^Y|^2, with
  C_i^Y the path resY, which has no M-hat term. So the estimator scores the batch at M-hat = 0. The
  passage text is the one the author read; this is the first independent reading beside it, and the
  declaration matches the reading of section 8.2.1 recorded earlier. Representation choices stand:
  expectation as a [0, inf]-valued integral against any measure mu (the batch mean at a Dirac mass),
  squared norms as coordinate sums, the maximum as Finset.sup, equal to it for N >= 1. Verdict:
  faithful with representation choices.
  <!-- retired def-review: APosteriori.TrainBatch.estimator 3e960ac35210e4e305c01fea95192647 by=claude-auditor source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

* `APosteriori.TrainBatch.loss` (`B:sec9:heldout-loss`). B:sec9:heldout-loss (body.tex
  2203-2205) says the held-out loss L contains the terminal residual and the local backward defects
  but no forward defects, and is the consistency loss of section 8.2.1 re-evaluated on a held-out
  batch (lines 2194-2196). TrainBatch.loss is (1/B) sum_b (sum_c E|e_c|^2 + tau^{-1} sum_i sum_c
  E|rho_{i,c}|^2): the terminal mismatch Y_N - g(X_N, rho-hat_N) and the per-step backward defects
  at the batch's own empirical laws, with no forward term. A held-out batch is one instance of the
  batch parameter. The passage is the one the author read; this is its first independent reading,
  and it agrees with the earlier reading of section 8.2.1. Representation choices stand: expectation
  as a [0, inf]-valued integral against any measure mu, tau^{-1} as the inverse of ofReal(T/N)
  (infinite for T <= 0, which no use reaches), squared norms as coordinate sums. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-auditor source=B:sec9:heldout-loss@ded25ce12d0c90484cc7570d9f7885922b1712fa09ef8945ab03a8170318603a -->

* `APosteriori.TrainBatch.resY` (`B:sec3:zero-M-scoring`). B:sec3:zero-M-scoring
  (body.tex 592-593) scores a solver output with no orthogonal martingale at M-hat = 0 and says the
  remaining backward variation then appears in C_i^Y. TrainBatch.resY is the c-th coordinate of
  (3.7) at M-hat = 0 for one particle: Y_{i+1} - Y_0 + sum_{j <= i} (tau f(t_j, Theta_j, mu-hat_j) -
  I_j(Z_j, U_j)), with the driver at the same-batch law, the batch's own increments, j running over
  0..i. That is exactly the path in which the remaining backward variation is collected;
  resY_eq_sum_defect identifies it with the cumulative per-step defects. The passage text is the one
  the author read; this is its first independent reading, and the declaration is the one found
  faithful beside section 8.2.1 earlier. The increment functional is the batch's own field, a choice
  of TrainBatch rather than of this definition. Verdict: faithful.
  <!-- retired def-review: APosteriori.TrainBatch.resY 1275ab6da93c29cd925ccd0771570010 by=claude-auditor source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

* `APosteriori.auxBwdStep` (`B:sec7:aux-tuple`). B:sec7:aux-tuple (body.tex 987-1006)
  defines the auxiliary tuple of (7.1) with Delta Ybar_i = -fc_i tau + Zc_i Delta W_i + int_E Uc_i
  Delta Ntilde_i, fc_i being f at t_i along the sampled tuple (X_{t_i}, Y_{t_i}, Zc_i, Uc_i) at its
  law, with Zc_i, Uc_i the conditional cell averages of B:def:Reg. auxBwdStep c j is tau evalF -
  incr_j(Zc_{c.,j}, Uc_{c,j}) for sampledCand: f at gridPt T N j, at the sampled node state and its
  own law, and the L^2 cell increment z.DeltaW + int u dNtilde of the pair (row c of Zc_j,
  coordinate c of Uc_j). It is minus the printed increment, and auxSampled subtracts it. The passage
  is unchanged; this is its first independent reading, and it agrees with the earlier one.
  Representation choices stand: the sign, the coordinatewise encoding, and the increment as an L^2
  representative whose zero branch this integrand never takes. Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.auxBwdStep 8cdb2eed8b69cc96a9272a7405bc3de0 by=claude-auditor source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->

* `APosteriori.auxFwdStep` (`B:sec7:aux-tuple`). B:sec7:aux-tuple (body.tex 987-1006)
  gives Delta Xbar_i = bc_i tau + sigmac_i Delta W_i + int_E hc_i Delta Ntilde_i, with the
  coefficients at t_i along the sampled tuple at its law, not along the auxiliary tuple. auxFwdStep
  a j is tau evalB + incr_j(evalS) for sampledCand: b and the pair (row a of sigma, coordinate a of
  h) at gridPt T N j, at the sampled node state and lawP2 of it, with incr_j the L^2 cell increment
  z.DeltaW + int u dNtilde. There is no feedback through Xbar. The passage is unchanged; this is its
  first independent reading, and it confirms the earlier one. Representation choices stand: the
  coordinatewise encoding through the isometry integrandCoordEquiv, and the increment as an L^2
  representative that is zero for an integrand not square integrable or not F_{t_j}-measurable,
  where the printed step is undefined too. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.auxFwdStep ca93831a246dca8d14ef52c223df83b6 by=claude-auditor source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->

* `APosteriori.auxSampled` (`B:sec7:aux-tuple`). B:sec7:aux-tuple (body.tex 987-1006)
  defines Thetabar by Zbar = Zc, Ubar = Uc, Mbar = 0, Xbar_0 = Xc_0, Ybar_0 = Yc_0 and the
  increments (7.1), the coefficients read along the sampled tuple at its law; mu-bar_i is the law of
  its interior tuple. auxSampled is the candidate over the grid drivers of the enlarged filtration
  with X a k = Xc_{a,0} + sum_{j<k} auxFwdStep a j, Y c k = Yc_{c,0} - sum_{j<k} auxBwdStep c j, the
  integrands of sampledCand (conditional cell averages) and M = 0; its law is lawP2 of its node
  state, as for any candidate, and no terminal condition is imposed. The passage is unchanged; the
  latest independent reading compared the declaration with Lemma B.1 and this same construction, and
  the verdict stands. Representation choices: coordinatewise storage, the L^2 cell increments, and
  the proof arguments hI and hJ, on which the value does not depend. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.auxSampled 99d8076223e5269d0720d603e2c97f64 by=claude-auditor source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->

* `APosteriori.benchCoeffs` (`B:sec8:benchmark-coefficients`, `B:tab:setup`).
  B:sec8:benchmark-coefficients (body.tex 1171-1178) prints b = abar G^+G EX - beta1 G^T Y, sigma =
  sigma0 - beta1 G^T Z, h(e) = h0 - beta1 G^T U(e), f = beta2 GX + cbar G EX, g = GX + Gbar G EX,
  over T = 1 with one mark. benchCoeffs has these five maps: G^+G is kerPerpProj, the orthogonal
  projection onto (ker G)^perp; G^T the Euclidean adjoints; EX the X-channel of the mean of the
  tuple law, and in g the barycentre of the terminal law. B:tab:setup (1263-1278) prints values (T =
  1, X_0 ~ N(0,1), beta1 = beta2 = 1, sigma0 = h0 = 0.5, nu(E) = 1, three rank regimes), instances
  of the free parameters and horizon. Both passages are unchanged; this is their first independent
  reading. Representation choices stand: Frobenius matrix channels, h0 any element of L^2(nu; R^n),
  the law read only through its X-mean. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.benchCoeffs b488f235b1b4b5d3609884ab063da8cf by=claude-auditor source=B:sec8:benchmark-coefficients@fe72f69bc0915ae204a840966e820f6f6e2a0af49ee9f3bf6a34fcded9d2ee46 source=B:tab:setup@76fe58c3f54983a9c86d6b8f2739d01f8d8b2d6e2523acbb71b61a02329db8d1 -->

* `APosteriori.gridPt` (`B:eq:dbwd`, `B:eq:dfwd`). B:eq:dfwd and B:eq:dbwd now pin the
  whole section 3 preamble and the sentence of (3.1)-(3.2) (body.tex 326-353) instead of the display
  alone. For gridPt the relevant text is "Fix the uniform grid pi := {t_i := i tau}_{i=0}^N, tau :=
  T/N" (line 326) and the node evaluation psi_i = psi(t_i, ...) (lines 345-353). gridPt T N i = i *
  (T/N) is that node: t_0 = 0, t_N = T for N >= 1 (gridPt_self), t_{i+1} - t_i = T/N. The added
  lines (the candidate and exact solution with the fifth channel M, the Sigma_i, max_i, Delta
  notation, Bochner conditional expectations, and the coefficient convention) concern other
  declarations and ask nothing more of the node. Junk values at N = 0 (all nodes 0) and for i > N
  (nodes beyond T) lie outside the printed range, which every use excludes. The verdict of the
  earlier reading stands. Verdict: faithful.
  <!-- def-review: APosteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-auditor source=B:eq:dbwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e source=B:eq:dfwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e -->

* `APosteriori.levyL2GridDriversEnl` (`B:eq:dbwd`, `B:eq:dfwd`). B:eq:dfwd and
  B:eq:dbwd now pin body.tex 326-353, the section 3 preamble with (3.1)-(3.2), instead of the
  display alone. For the drivers this passage requires the uniform grid t_i = i tau, tau = T/N, the
  increments Delta W_i and Delta Ntilde_i over (t_i, t_{i+1}] applied to F_{t_i}-measurable
  square-integrable integrands, on the enlarged basis of section 2.1. levyL2GridDriversEnl has node
  sigma-algebras enlJoint at gridNode tau i = i tau (gridPt T N i at tau = T/N), step tau, and as
  increment the L^2 extension of the cell map z.DeltaW + int u dNtilde to every square-integrable
  F_{t_i}-measurable integrand in R^d (+)_2 L^2(nu). The added lines (the fifth channel M, the
  notation, Bochner conditional expectations, the node coefficient convention) concern the
  candidates and the scheme, not the drivers, and change nothing here. Representation choices stand:
  the grid given by (tau, number of steps), scalar increments per output coordinate. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-auditor source=B:eq:dbwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e source=B:eq:dfwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e -->

* `APosteriori.sampledCand` (`B:sec7:aux-tuple`). B:sec7:aux-tuple (body.tex 987-1006)
  recalls the sampled continuous solution Xc_i = X_{t_i}, Yc_i = Y_{t_i} with the grid projections
  Zc_i, Uc_i of B:def:Reg (the conditional cell averages tau^{-1} E_i int Z ds, tau^{-1} E_i int U
  ds), its law mu-check_i, and the coefficients along it at that law. sampledCand is the candidate
  over the grid drivers of the enlarged filtration with X a i = X_a(gridPt T N i), Y c i =
  Y_c(gridPt T N i), Z c i the pair (row c of Zc_i, coordinate c of Uc_i) from zCell and uCell, and
  M = 0; nodeState_sampledCand identifies its node state with sampledTuple, so evalB, evalS, evalF
  read the coefficients at Thetac_i and its law. The passage is unchanged; this first independent
  reading of it agrees with the earlier one beside Lemma B.1. Representation choice: the integrand
  channel stored per backward coordinate through the isometry integrandCoordEquiv. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.sampledCand e1caf3e223d1a1dc3eb835069423bf0a by=claude-auditor source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->

* `APosteriori.sampledTuple` (`B:sec7:aux-tuple`). B:sec7:aux-tuple (body.tex 987-1006)
  writes Thetac_i := (Xc_i, Yc_i, Zc_i, Uc_i) with Xc_i = X_{t_i}, Yc_i = Y_{t_i} and Zc_i, Uc_i the
  grid projections of B:def:Reg, and mu-check_i := Law(Thetac_i). sampledTuple i is the point
  (stateVec X t_i, stateVec Y t_i, zCell i, uCell i) of the tuple space R^n x R^m x R^{m x d} x
  L^2(nu; R^m), with t_i = gridPt T N i and zCell, uCell the conditional cell averages over [t_i,
  t_{i+1}] given F_{t_i}; X and Y are sampled at the node, not at left limits. Its law is taken
  where it is used (lawP2 of the whole tuple). The passage is unchanged; this is its first
  independent reading, and it agrees with the earlier one. Indices i >= N lie outside the printed
  range and no use reaches them. Verdict: faithful.
  <!-- def-review: APosteriori.sampledTuple 3663911781d8edaf2c7b9d0f0f70a40b by=claude-auditor source=B:sec7:aux-tuple@38255683f6eae16db97e9bc51bcc42d967988c567a48c0985d0758cd7b3d5d5e -->

* `APosteriori.CoupledFBSDEJ.HVecCand` (`B:sec3:Spi`). B:sec3:Spi (body.tex 437-456) defines
  S^2(pi), H^2_W(pi), H^2_N(pi) as F_{t_i}-adapted sequences of finite second moment (V_i for i <=
  N; Z_i, U_i for i < N), M^2(pi) as the admissible M in S^2(pi) with M_0 = 0 (Definition 3.3), and
  S_pi as their product. HVecCand carries X, Y, M on Fin (N+1) and the integrands on Fin N, each
  square integrable and strongly measurable for the node sigma-algebra, M_0 = 0 a.e., E[Delta M_i |
  F_i] = 0 and orthogonality of Delta M_i to the increment I_i U of every square-integrable
  F_i-measurable integrand, which on finitely many nodes is max_i E|V_i|^2 < inf. The norm (451-455)
  is Dpi. The passage is unchanged; this is its first independent reading. Representation choices
  stand: coordinatewise states, (Z_{c.}, U_c) in R^d (+)_2 L^2(nu) per backward coordinate,
  admissibility as unconditional orthogonality (equivalent for the Levy increment step), abstract
  drivers whose instance is the enlarged-basis grid. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand 02853f9d3b6e75680000000000000000 by=claude-auditor source=B:sec3:Spi@f0c12060c44e02bfafc1a9e6decca72d6529acaefba23c3de3196d63e65695c5 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi` (`B:eq:Dpi`, `B:sec3:Spi`). B:eq:Dpi now pins body.tex
  23-48: the grid with tau = T/N, the exact Euler solution with its Kunita-Watanabe martingale, the
  candidate (square-integrable, adapted, admissible M, X, Y, M on i <= N and Z, U on i < N, not
  required to solve the scheme), and (1.2). B:sec3:Spi (437-456, unchanged) gives the S_pi norm with
  max_i E|M_i|^2 = E|M_N|^2 by martingality. Dpi of two HVecCand is max over Fin (N+1) of E|dX_k|^2
  and of E|dY_k|^2, plus sum_i D.tau sum_c E||dZ_{c,i}||^2 (equal to E|dZ_i|_F^2 + E||dU_i||^2 by
  Dpi_eq_fst_add_snd), plus E|dM_N|^2: (1.2), and the S_pi norm of the difference, whose M term
  reduces to E|dM_N|^2 since a difference of admissible martingales is admissible. The added lines
  describe the two arguments, which HVecCand meets. Representation choices stand: coordinate sums,
  the joint integrand norm, the drivers' tau (T/N in every statement), the second argument any
  candidate, the exact solution being an instance. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-auditor source=B:eq:Dpi@ca54852da50f9b964ec324161970fd3b4d9c94316a8208373dcc2ebd257ded32 source=B:sec3:Spi@f0c12060c44e02bfafc1a9e6decca72d6529acaefba23c3de3196d63e65695c5 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:def:Epi`, `B:eq:intro-epi`,
  `B:sec3:candidate-evaluation`, `B:sec9:heldout-loss`). B:def:Epi (body.tex 574-586) and (1.3)
  define Epi = E|X_0 - xi_0|^2 + E|Y_N - g(X_N, Law X_N)|^2 + max_{i<N} E|C_i^X|^2 + max_{i<N}
  E|C_i^Y|^2 with the cumulative paths (3.6)-(3.7); B:sec3:candidate-evaluation (569-572) makes it a
  function of any candidate in S_pi, coefficients read along it at its own law; B:sec9:heldout-loss
  (2203-2205) says it holds the cumulative defects of both equations. HVecCand.Epi has these four
  terms over Fin N, resX and resY summing j = 0..i with the printed signs and M_{i+1}, coefficients
  at gridPt T N j, the node state and its law, and no scheme hypothesis. The pin of B:eq:intro-epi
  widened to its sentence (50-56): the residual is determined by the candidate and the model data,
  C^X, C^Y being its accumulated defects, nothing new. Representation choices stand: coordinate
  sums, node times from (T, N) with the drivers' tau equal to T/N, junk branches of lawP2 and incr
  unreachable under the standing hypotheses. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:eq:intro-epi@cc34a5faed942e1ddb1fb77307609e7939a0112c04d5b3fb49f90db29b316388 source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 source=B:sec9:heldout-loss@ded25ce12d0c90484cc7570d9f7885922b1712fa09ef8945ab03a8170318603a -->

* `APosteriori.CoupledFBSDEJ.HVecCand.toTuple` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 569-572) defines the estimator for any candidate in S_pi,
  whether or not it satisfies the scheme, with the coefficients evaluated along the candidate at its
  own law mu-hat_i = Law(X_i, Y_i, Z_i, U_i). toTuple turns any HVecCand into an HVecTuple carrying
  the same X, Y, Z (with U) and M, with their measurability, M_0 = 0, martingale and orthogonality
  fields, and with the coefficient-value fields b, s, f, g set to 0; no scheme hypothesis is
  involved. evalB, evalS, evalF, evalG of toTuple read C at gridPt T N i, at nodeState (built from
  X, Y and the integrands only) and at lawP2 of it, so the evaluation is along the candidate at its
  own law, as printed. The passage is unchanged; this is its first independent reading.
  Representation choice as before: the zero coefficient fields are placeholders that no evaluation
  of the estimator reads. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-auditor source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->

* `APosteriori.CoupledFBSDEJ.HVecPert` (`B:sec3:perturbation-norm`). B:sec3:perturbation-norm
  (body.tex 505-512) ends the sentence of the perturbed scheme (3.3)-(3.4), fixes delta at the
  ordered pair (Theta^pi_i, Theta'_i), and measures the perturbation data chi_i, gamma_i, eta_i,
  phi_i by the norm P; the data are those of lines 499-503, F_{t_i}-measurable and square
  integrable, with terminal defect zeta in L^2(F_T). HVecPert holds, per forward coordinate a, the
  drift defects chi_{a,i} and the integrand defects (row a of gamma_i, coordinate a of eta_i) in R^d
  (+)_2 L^2(nu), and per backward coordinate c the driver defects phi_{c,i} and the terminal defect
  zeta_c, each square integrable and measurable for the node sigma-algebra (zeta for the last node,
  F_T at tau = T/N). The delta convention concerns the statement using the data. The passage is
  unchanged; this is its first independent reading. Representation choices stand: coordinatewise
  storage, the isometric pairing of gamma and eta, abstract drivers instantiated at the Levy grid.
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-auditor source=B:sec3:perturbation-norm@070132269d48675bcbf3affa4bed9b12639dd698a1f078cb3b1a2d7f2c7c073c -->

* `APosteriori.CoupledFBSDEJ.HVecPert.normSq` (`B:sec3:perturbation-norm`).
  B:sec3:perturbation-norm (body.tex 505-512) defines P := sum_{i=0}^{N-1} tau E[|chi_i|^2 +
  |gamma_i|_F^2 + ||eta_i||_{L^2(nu)}^2 + |phi_i|^2], with no terminal term. HVecPert.normSq is
  sum_{i : Fin N} D.tau * (pchi i + pgamma i + pphi i), where pchi i and pphi i are the coordinate
  sums of E|chi_{a,i}|^2 and E|phi_{c,i}|^2, and pgamma i = sum_a E||(gamma_{a.,i}, eta_{a,i})||^2
  in R^d (+)_2 L^2(nu), which is E|gamma_i|_F^2 + E||eta_i||^2. The index range is 0..N-1, the
  weight is the drivers' tau (T/N at the paper's drivers), and zeta is left out, as in the printed
  P; the statements add E|zeta|^2 separately where they need it. All data are square integrable
  fields, so the Bochner expectations carry no junk value. The passage is unchanged; this is its
  first independent reading, and it confirms the earlier one. Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-auditor source=B:sec3:perturbation-norm@070132269d48675bcbf3affa4bed9b12639dd698a1f078cb3b1a2d7f2c7c073c -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.Follows` (`B:eq:dbwd`, `B:eq:dfwd`, `B:eq:pbwd`,
  `B:eq:pfwd`). B:eq:dfwd and B:eq:dbwd (body.tex 326-353) were widened to the sentence, now pinning
  the node evaluations psi_i = psi(t_i, X_i, Y_i, Z_i, U_i, mu_i), h_i(e) = h(t_i, ..., e, mu_i),
  mu_i = Law(X_i, Y_i, Z_i, U_i), and Y_N = g(X_N, Law X_N); B:eq:pfwd and B:eq:pbwd (493-505) now
  pin b'_i, sigma'_i, h'_i, f'_i and mu'_i evaluated along Theta' and Y'_N = g(X'_N, Law X'_N) +
  zeta. Follows equates, for every i < N and coordinate, the stored drift, forward integrand (row a
  of sigma, coordinate a of h) and driver with C at gridPt T N i, the node state and its own law
  lawP2 (the image law, the node state being square integrable), and the terminal value with g(X_N,
  Law X_N). The added text is the evaluation the earlier reading already used. Choices unchanged:
  coordinatewise fields, equalities everywhere, T a parameter matched to tau = T/N by the
  statements. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-auditor source=B:eq:dbwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e source=B:eq:dfwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e source=B:eq:pbwd@752d91dd23c6a68d28f11ad8a3ee5a4e5fef2945d975d46e5d6d5a1622d413ec source=B:eq:pfwd@752d91dd23c6a68d28f11ad8a3ee5a4e5fef2945d975d46e5d6d5a1622d413ec -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme` (`B:eq:pbwd`, `B:eq:pfwd`). B:eq:pfwd and
  B:eq:pbwd (body.tex 493-505) were widened to the sentence: Theta' in S_pi solves (3.3)-(3.4) for i
  = 0,...,N-1 with F_{t_i}-measurable square-integrable chi_i, gamma_i, eta_i, phi_i and terminal
  defect zeta in L^2(Omega, F_T; R^m), the coefficients and mu'_i evaluated along Theta'.
  IsPerturbedScheme asks every forward coordinate a for X'_{i+1} = X'_i + tau(b'_i + chi_i) +
  I_i(s'_i + gamma_i) a.s., gamma_{a,i} being the pair (row a of gamma_i, coordinate a of eta_i),
  and every backward coordinate for the relation with -tau(f'_i - phi_i) and Y'_N = g + zeta a.s.
  HVecPert carries the adaptedness and square integrability of the data, zeta at the last node;
  HVecTuple is S_pi. The evaluation along Theta' at its own law is Follows, assumed beside it in
  Proposition 3.5, as recorded earlier; no initial condition is printed or imposed. Verdict
  unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 27273a8711f3bddb0000000000000000 by=claude-auditor source=B:eq:pbwd@752d91dd23c6a68d28f11ad8a3ee5a4e5fef2945d975d46e5d6d5a1622d413ec source=B:eq:pfwd@752d91dd23c6a68d28f11ad8a3ee5a4e5fef2945d975d46e5d6d5a1622d413ec -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme` (`B:eq:dbwd`, `B:eq:dfwd`). B:eq:dfwd and
  B:eq:dbwd (body.tex 326-353) were widened from the display to the section 3 preamble and the
  sentence: grid t_i = i tau, tau = T/N, the five channels with M the orthogonal martingale, Delta
  A_i = A_{i+1} - A_i, Bochner conditional expectations, the scheme (3.1)-(3.2) with X_0 = xi_0 and
  Y_N = g(X_N, Law X_N), and the node evaluations. IsScheme is the coordinatewise conjunction of
  X_{i+1} = X_i + tau b_i + I_i(s_i) and Y_{i+1} = Y_i - tau f_i + I_i(Z_i) + (M_{i+1} - M_i) a.s.
  for i < N, with Y_N = g a.s.; the admissible M (M_0 = 0, conditional mean zero, orthogonal to the
  increments) lies in the halves. As recorded earlier, X_0 = xi_0 and the identification of the
  stored coefficients with the node evaluations are not in IsScheme: DiscreteSolution and the
  statements add both. The widened text adds nothing it misses. Verdict unchanged. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-auditor source=B:eq:dbwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e source=B:eq:dfwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalB` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 569-572) defines the estimator for any candidate in S_pi,
  solving the scheme or not, with b-hat_i, sigma-hat_i, h-hat_i, f-hat_i evaluated along the
  candidate at its own law mu-hat_i = Law(X-hat_i, Y-hat_i, Z-hat_i, U-hat_i). evalB i a omega is
  coordinate a of C.b(gridPt T N i, nodeState i omega, lawP2 (nodeState i)): the drift at the node
  t_i, at the tuple's own node state (X_i, Y_i, Z_i, U_i) and the law of that whole state on H, the
  image law since the node state is square integrable. It reads only the state, so for a candidate
  taken through HVecCand.toTuple (zero coefficient fields) it is b-hat_i with no scheme hypothesis,
  as the estimator uses it. The passage text is unchanged since its earlier reading; the choices
  stand: coordinate a, and T a parameter matched to tau = T/N by the statements. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-auditor source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalF` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 569-572) defines the estimator for any candidate in S_pi,
  solving the scheme or not, with b-hat_i, sigma-hat_i, h-hat_i, f-hat_i evaluated along the
  candidate at its own law mu-hat_i = Law(X-hat_i, Y-hat_i, Z-hat_i, U-hat_i). evalF i c omega is
  coordinate c of C.f(gridPt T N i, nodeState i omega, lawP2 (nodeState i)): the driver at the node
  t_i, at the tuple's own node state (X_i, Y_i, Z_i, U_i), M excluded, and the law of that whole
  state on H, the image law since the node state is square integrable. It reads only the state, so
  for a candidate taken through HVecCand.toTuple (zero coefficient fields) it is f-hat_i with no
  scheme hypothesis, as C^Y of the estimator uses it. The passage text is unchanged since its
  earlier reading; the choices stand: coordinate c, and T a parameter matched to tau = T/N by the
  statements. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-auditor source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalS` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 569-572) defines the estimator for any candidate in S_pi,
  solving the scheme or not, with b-hat_i, sigma-hat_i, h-hat_i, f-hat_i evaluated along the
  candidate at its own law mu-hat_i = Law(X-hat_i, Y-hat_i, Z-hat_i, U-hat_i). evalS i a omega is
  coordinate a, under integrandCoordEquiv, of (sigma, h)(gridPt T N i, nodeState i omega, lawP2
  (nodeState i)): the pair (row a of sigma-hat_i, coordinate a of h-hat_i) in R^d (+)_2 L^2(nu),
  whose cell increment is coordinate a of sigma-hat_i Delta W_i + int h-hat_i Delta N~_i in C^X.
  Node t_i, the tuple's own node state and the law of that whole state on H (image law, the state
  being square integrable). It reads only the state, so through HVecCand.toTuple it needs no scheme
  hypothesis. The passage text is unchanged since its earlier reading; the choices stand:
  coordinatewise pair through a linear isometry, T a parameter matched to tau = T/N. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-auditor source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.nodeState` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 569-572) evaluates b-hat_i, sigma-hat_i, h-hat_i, f-hat_i
  along any candidate in S_pi, solving the scheme or not, at its own law mu-hat_i = Law(X-hat_i,
  Y-hat_i, Z-hat_i, U-hat_i): the point argument and the law are those of the node tuple (X_i, Y_i,
  Z_i, U_i), M excluded. nodeState i omega is (xAt i, yAt i, (zuAt i).1, (zuAt i).2) in TupleH = R^n
  x R^m x R^{m x d} x L^2(nu; R^m), all four channels at the same node i < N and the same omega,
  with (Z_i, U_i) reassembled from the per-coordinate integrands by the inverse of the linear
  isometry integrandCoordEquiv. It is defined for every tuple, so a candidate needs no scheme
  hypothesis. The passage text is unchanged since its earlier reading; the choices stand: TupleH
  carries the maximum of the channel norms, which affects neither the point nor its law; Z_i as
  EuclideanSpace on index pairs. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-auditor source=B:sec3:candidate-evaluation@4a29663d9e8600e80717a85c651482faf6479b41180ce45930316660d6f49469 -->

* `MVFBSDEJ.Law.lawP2` (`B:sec2:basis`, `B:sec2:difference-notation`). B:sec2:basis (body.tex
  131-153) writes mu_t = Law(Theta_t) for the solution tuple and mu_s^- for the predictable tuple
  Theta_s^- (lines 151-153); B:sec2:difference-notation (218-243) takes pairs of D_t with their own
  laws and the induced terminal laws rho = Law(X_T), rho' = Law(X'_T) of X_T, X'_T in L^2(Omega,
  F_T; R^n) (lines 238-239). lawP2 P Theta is the image measure P.map Theta, as an element of P_2,
  whenever Theta is square integrable, and the Dirac mass at the origin otherwise; it depends only
  on the a.e. class. The uses these passages define (tuples of D_t, terminal states) are at
  square-integrable arguments, so the fallback is not reached; in continuous time it can occur only
  on a dt-null set of times, where the paper reads law flows dt-a.e. Both passage texts are
  unchanged since the earlier reading; the choices (total map with a fallback, a.e.-class law)
  stand. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-auditor source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

* `APosteriori.PaperSpec.ContinuousSolution` (`B:eq:mvfbsdej`, `B:sec2:solution-class`).
  B:eq:mvfbsdej (body.tex 7-21) was widened from the display to its sentence: W and an independent
  compensated Poisson random measure with sigma-finite intensity dt nu(de); Theta_t = (X_t, Y_t,
  Z_t, U_t) with law mu_t; h at the predictable tuple Theta_s^- and its law. B:sec2:solution-class
  (193-205), unchanged, asks for a solution in S, with sup_t E|V_t|^2 finite for X, Y.
  ContinuousSolution is: some gamma gives SolutionSEnl, over enlJoint of a LevyDriver (W, N
  independent, nu sigma-finite): X, Y adapted, right-continuous with a.s. left limits, sup_t E|.|^2
  finite; Z predictable, U marked predictable, finite energy; both identities of (1.1) on one
  full-measure set, with b, sigma, f at (Theta_s, Law Theta_s), g at (X_T, Law X_T), and gamma
  representing h(s, Theta_s^-, ., mu_s^-) dt-a.e. The widened text adds nothing it lacks; choices
  unchanged: existential gamma, coefficient-process measurability and energy (implied by the
  standing assumptions), coordinates. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-auditor source=B:eq:mvfbsdej@d2ae5e5d4a320c35ac935e8967b2ff2e0a0f43dfaf7904ee274389660c17f9f0 source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->

* `APosteriori.PaperSpec.DiscreteSolution` (`B:eq:dbwd`, `B:eq:dfwd`). B:eq:dfwd and B:eq:dbwd
  (body.tex 326-353) were widened to the section 3 preamble and the sentence: grid t_i = i tau, tau
  = T/N; five channels with M the orthogonal martingale; Delta A_i = A_{i+1} - A_i; Bochner
  conditional expectations; (3.1)-(3.2) with X_0 = xi_0 and Y_N = g(X_N, Law X_N); coefficients at
  the nodes at the solution's own law mu_i. DiscreteSolution is IsScheme and Follows C T and X_{a,0}
  = xi_0_a a.s. for every a, for an HVecTuple over levyL2GridDriversEnl with step T/N, whose node
  sigma-algebras are enlJoint at i T/N: S_pi with admissible M (M_0 = 0, conditional mean zero,
  orthogonal to every increment I_i U), the Euler relations a.s., the node evaluations and the
  initial condition. The widened text is what the earlier reading compared against; choices
  unchanged: coordinatewise halves, stored coefficient values tied by Follows, unconditional
  orthogonality equivalent to the printed conditional one. Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 519db5cc57109103c5cbb4ad21be4b05 by=claude-auditor source=B:eq:dbwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e source=B:eq:dfwd@d28e15ef655bf96670d161516d36672d215bbe25aad91924d13cce1f3aec475e -->

* `MVFBSDEJ.WellPosedness.Enlarged.enlJoint` (`B:sec2:basis`). B:sec2:basis (body.tex 131-153)
  takes the filtration (F_t) to be the usual augmentation of the one generated by W, N and an
  independent initial sigma-algebra F_0, which carries a candidate's auxiliary randomness (lines
  137-139), and imposes Assumptions 2.2-2.5 on this enlarged basis (line 144). enlJoint G0 D hG0 is
  the right-continuous version of initJoint (t -> F^{W,N}_t joined with G0), frozen before time 0
  and augmented at each time by the P-null sets of the ambient sigma-algebra: the usual
  augmentation, the order of the two operations being immaterial. The independence of G0 from the
  driver is not part of the definition; the statements take it as the hypothesis hind0, as the
  earlier reading required. The passage text is unchanged since the earlier reading; the choices
  stand: real time index frozen before 0, null sets of the ambient sigma-algebra, Poisson generators
  all measurable sets of (-inf, t] x E. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-auditor source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->

* `MVFBSDEJ.WellPosedness.Enlarged.initJoint` (`B:sec2:basis`). B:sec2:basis (body.tex 131-153)
  takes the filtration (F_t) to be the usual augmentation of the one generated by W, N and an
  independent initial sigma-algebra F_0, which carries a candidate's auxiliary randomness (lines
  137-139). initJoint G0 D hG0 is the pointwise join t -> D.filtration t with G0, D.filtration being
  the joint natural filtration of the d Brownian coordinates and the Poisson random measure: the
  un-augmented generated filtration, containing G0 at every time and only driver information up to
  t. The usual augmentation is taken in enlJoint; the independence of G0 from the driver is the
  hypothesis hind0 of the statements, not part of the definition. The passage text is unchanged
  since the earlier reading; the choices stand: real time index, G0 an arbitrary sub-sigma-algebra
  whose independence the statements assume, augmentation deferred to enlJoint. Verdict: faithful
  with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-auditor source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->

* `MVFBSDEJ.WellPosedness.Spec.Assumption23` (`B:ass:lip`, `B:sec2:difference-notation`).
  B:ass:lip (body.tex 258-270) asks for one L >= 0 with, for dt-a.e. t in [0,T] and every pair of
  D_t, a.s. |db| + |dsigma|_F + ||dh|| + |df| <= L(|dX| + |dY| + |dZ|_F + ||dU|| + W_2(mu, mu')),
  and, for all X_T, X'_T in L^2(Omega, F_T; R^n), a.s. |dg_T| <= L(|dX_T| + W_2(rho, rho')).
  B:sec2:difference-notation (218-243) fixes delta at pairs of D_t, the induced terminal laws, and
  one null set of times for all pairs. Assumption23 is 0 <= L, LipInterior (for a.e. t in [0,T],
  outside the pair quantifiers, LipInteriorAt over pairs of diagonalInputs with the Hilbert-norm
  w2H) and LipTerminal (F_T-strongly measurable square-integrable inputs, their lawP2 laws, W_2 on
  P_2(R^n)), with the same L. Both passage texts are unchanged since the earlier reading; the
  choices stand: L a parameter with its sign a field, L^2 elements represented by strongly
  measurable maps. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-auditor source=B:ass:lip@b8f8011d64ebc530c32dbccf91a17ab0a565b6b0fd7c12eda5bada97aff51ffd source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

* `MVFBSDEJ.WellPosedness.Spec.Assumption25` (`B:ass:mono`, `B:sec2:difference-notation`).
  B:ass:mono (body.tex 284-303) asks for E<dg_T, G dX_T> >= alpha E|G dX_T|^2 for all X_T, X'_T in
  L^2(Omega, F_T; R^n), the interior inequality (2.7) in expectation for dt-a.e. t and all pairs of
  D_t, and alpha, beta1, beta2 >= 0, alpha + beta1 > 0, beta1 + beta2 > 0, beta1 > 0 if m < n,
  alpha, beta2 > 0 if m > n. B:sec2:difference-notation (218-243) supplies delta at pairs of D_t and
  the induced terminal laws. Assumption25 has the terminal inequality over F_T-strongly measurable
  square-integrable inputs with lawP2 laws, interior: for a.e. t, Mono27At (pairing27 over pairs of
  diagonalInputs, G^T applied to dY, dZ, dU and G to dX), and Constants with exactly the printed
  conditions. Both passage texts are unchanged since the earlier reading; the choices stand: G and
  the constants as parameters, integrability of both pairings required explicitly (automatic under
  Assumption 2.3). Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-auditor source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

* `MVFBSDEJ.WellPosedness.Spec.JointBorel` (`B:sec2:coefficients`). B:sec2:coefficients
  (body.tex 169-188) gives b, sigma, h, f on [0,T] x H x P_2(H), with values in R^n, R^{n x d},
  L^2(nu; R^n), R^m, and g on R^n x P_2(R^n) into R^m, and says that, as in the well-posedness
  paper, all five are deterministic jointly Borel functions of their displayed arguments (line 180).
  JointBorel asks each of (t, theta, mu) -> psi(t, theta, mu), psi in {b, sigma, h, f}, to be
  measurable from the Borel sigma-algebra of the product topology on [0,T] x H x P_2(H), P_2(H) with
  the Hilbert-norm W_2 topology, to the Borel sets of its target (h into L^2(nu; R^n)), and (x, rho)
  -> g(x, rho) likewise on R^n x P_2(R^n) with W_2. The topology of H is the product topology, that
  of its Hilbert norm. Exactly joint Borel measurability. The passage text is unchanged since the
  earlier reading. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-auditor source=B:sec2:coefficients@0b7ed02c73dfd949eaa2125c1c830964befcaf18377a54e9605b08877e0e0934 -->

* `MVFBSDEJ.WellPosedness.Spec.LipInteriorAt` (`B:sec2:difference-notation`).
  B:sec2:difference-notation (body.tex 218-243) evaluates interior coefficient differences between
  pairs of D_t, their laws coupled by the synchronous realisation of Lemma 2.6, and defines delta
  Theta channelwise (dX, dY, dZ, dU), delta psi = psi(t, Theta, mu) - psi(t, Theta', mu') for psi in
  {b, sigma, f} and delta h(e) likewise. LipInteriorAt at time t quantifies over two elements of
  diagonalInputs (strongly F_t-measurable square-integrable maps with their own laws lawP2) and
  asks, a.s., that |db| + |dsigma| + ||dh||_{L^2(nu)} + |df|, the coefficients evaluated at t, be at
  most L times the four channel norms of the difference plus w2H of the two laws, the bound
  Assumption 2.3 imposes at t; the synchronous coupling enters through Lemma 2.6, not the
  definition. The Frobenius norms are the Euclidean norms on index pairs. The passage text is
  unchanged since the earlier reading. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-auditor source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

* `MVFBSDEJ.WellPosedness.Spec.LipTerminal` (`B:sec2:difference-notation`).
  B:sec2:difference-notation (body.tex 218-243), lines 238-243: for X_T, X'_T in L^2(Omega, F_T;
  R^n) with the induced terminal laws rho = Law(X_T), rho' = Law(X'_T), delta X_T = X_T - X'_T and
  delta g_T = g(X_T, rho) - g(X'_T, rho'). LipTerminal quantifies over strongly F_T-measurable
  square-integrable XT, XT' and asks, a.s., ||g(XT, lawP2 XT) - g(XT', lawP2 XT')|| <= L(||XT -
  XT'|| + w2P(lawP2 XT, lawP2 XT')): the differences of this notation, with the induced laws as
  image laws (the arguments being square integrable) and W_2 on P_2(R^n) for the Euclidean norm, in
  the terminal bound (2.6) of Assumption 2.3. The passage text is unchanged since the earlier
  reading; nothing in it is missing from the definition. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-auditor source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

* `MVFBSDEJ.WellPosedness.Spec.Mono27At` (`B:sec2:difference-notation`).
  B:sec2:difference-notation (body.tex 218-243) evaluates interior coefficient differences between
  pairs of D_t and defines delta Theta channelwise, delta psi = psi(t, Theta, mu) - psi(t, Theta',
  mu') and delta h(e) = h(t, Theta, e, mu) - h(t, Theta', e, mu'). Mono27At at time t quantifies
  over two elements of diagonalInputs (strongly F_t-measurable square-integrable maps with their own
  laws) and asks that omega -> pairing27 at the two inputs be integrable and its expectation be at
  most -beta1 E[|G^T dY|^2 + |G^T dZ|_F^2 + ||G^T dU||^2] - beta2 E|G dX|^2, the coefficients at t:
  inequality (2.7) at t in this notation, which Assumption25 imposes for a.e. t. The passage text is
  unchanged since the earlier reading; the choice stands: integrability of the pairing is required
  explicitly, which the printed expectation presupposes and which holds under the Lipschitz bound
  for L^2 inputs. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-auditor source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

* `MVFBSDEJ.WellPosedness.Spec.pairing27` (`B:sec2:difference-notation`).
  B:sec2:difference-notation (body.tex 218-243) says that a lower-case theta denotes a point of H
  and an upper-case Theta a random tuple (lines 219-221), and defines delta Theta channelwise, delta
  psi = psi(t, Theta, mu) - psi(t, Theta', mu') for psi in {b, sigma, f} and delta h(e) = h(t,
  Theta, e, mu) - h(t, Theta', e, mu'). pairing27 G C t theta theta' mu mu' is <db, G^T dY> +
  <dsigma, G^T dZ>_F + <-df, G dX> + int_E <dh(e), G^T dU(e)> nu(de) at two points of H and two
  laws, with these differences at time t; G^T dZ acts column by column and the Frobenius pairing is
  the Euclidean inner product on index pairs; the jump term uses representatives of the L^2(nu)
  classes, the integral not depending on them. Mono27At composes it with the random inputs. The
  passage text is unchanged since the earlier reading. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-auditor source=B:sec2:difference-notation@c743b38a38a8c5a60c7b73d3b5ac6aaebbfb9eb48d86f49961f356260e171c90 -->

* `MVFBSDEJ.WellPosedness.System.Coeffs` (`B:sec2:coefficients`). B:sec2:coefficients (body.tex
  169-188) lets the interior coefficients depend on the law of the full tuple on H = R^n x R^m x
  R^{m x d} x L^2(nu; R^m) and lists b, sigma, h, f : [0,T] x H x P_2(H) -> R^n, R^{n x d}, L^2(nu;
  R^n), R^m and g : R^n x P_2(R^n) -> R^m, deterministic and jointly Borel, h read pointwise through
  a representative. Coeffs has exactly these five fields, no sample argument: b, sigma (Euclidean on
  index pairs: Frobenius), h (an L^2(nu; R^n) class, the pointwise reading a representative) and f
  of time, a point of TupleH and a law in P2 TupleH; g of a point and a law on R^n. Joint Borel
  measurability is the separate JointBorel, which the statements assume. The passage text is
  unchanged since the earlier reading; choices stand: real time, TupleH's max norm (same P_2 set), h
  as an L^2 class. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-auditor source=B:sec2:coefficients@0b7ed02c73dfd949eaa2125c1c830964befcaf18377a54e9605b08877e0e0934 -->

* `MVFBSDEJ.WellPosedness.System.TupleH` (`B:sec2:basis`). B:sec2:basis (body.tex 131-153) names
  TupleH for the values of a solution (lines 146-151): X_t in R^n, Y_t in R^m, Z_t in R^{m x d}, U_t
  in L^2(nu; R^m), Theta_t = (X_t, Y_t, Z_t, U_t) with law mu_t, L^2(nu; R^m) being separable for a
  countably generated, sigma-finite mark space (lines 134-135). TupleH is the iterated product of
  EuclideanSpace on Fin n, Fin m, Fin m x Fin d (Frobenius norm) and Lp (EuclideanSpace (Fin m)) 2
  nu, the R^m-valued a.e.-class space. The passage text is unchanged since its earlier (author)
  reading; it fixes no norm on H. The representation choices of the earlier report stand: the
  maximum of the channel norms instead of the Hilbert norm of section 2.3 (within a factor 2, same
  Borel sets and P_2), and the product sigma-algebra with Borel L^2, equal to Borel(H) under the
  passage's countable generation. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-auditor source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->

* `MVFBSDEJ.WellPosedness.System.leftLimProc` (`B:sec2:basis`). B:sec2:basis (body.tex 131-153)
  names leftLimProc for Theta_s^- = (X_{s-}, Y_{s-}, Z_s, U_s) (line 152): the left limits of the
  cadlag state and value, the integrands unchanged. leftLimProc X i s omega is Mathlib's
  Function.leftLim of the path r -> X_i(r, omega) at s: the limit along r < s where it exists,
  X_i(s, omega) otherwise. The passage text is unchanged since its earlier (author) reading and adds
  nothing beyond the left limit the earlier report compared against. The representation choices
  stand: the fallback value where no left limit exists is reached only on the null set of paths a
  cadlag solution excludes, and at s = 0 the value depends on the process for r < 0 rather than a
  convention X_{0-} = X_0, a single Lebesgue-null time harmless in the dt-a.e. identities where
  Theta^- enters. Applied to X and Y only, with Z_s, U_s unchanged, as printed. Verdict: faithful
  with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-auditor source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->

* `MVFBSDEJ.WellPosedness.System.tupleAt` (`B:sec2:basis`). B:sec2:basis (body.tex 131-153)
  names tupleAt for Theta_t = (X_t, Y_t, Z_t, U_t) with law mu_t (line 151), valued in R^n, R^m,
  R^{m x d}, L^2(nu; R^m) (lines 146-150), and, with left-limited X and Y, for Theta_s^- (line 152).
  tupleAt nu X Y Z U s omega is the point of TupleH with the coordinate vectors of X_s and Y_s, the
  entries of Z_s as a Euclidean vector over index pairs (Frobenius norm), and the L^2(nu; R^m) class
  uLift of e -> (U_{k,s}(omega, e))_k. The passage text is unchanged since its earlier (author)
  reading and asks no more than the earlier report checked. Its representation choices stand: the
  maximum norm of TupleH (not affecting the point or its law), Z as a vector over index pairs, and
  uLift's value 0 off L^2(nu), reached only on a dt x dP-null set for U in the solution class.
  Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-auditor source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->

* `LevyStochCalc.Driver.LevyDriver` (`B:sec2:basis`). B:sec2:basis (body.tex 131-153) names
  LevyDriver for the pair of lines 131-136: a d-dimensional Brownian motion W and a Poisson random
  measure N on [0,T] x E independent of W, with intensity dt nu(de) over a sigma-finite, countably
  generated mark space, and the compensated measure N - dt nu. LevyDriver P d nu bundles a
  d-dimensional Brownian motion (independent components), a Poisson random measure with intensity
  Lebesgue on [0, infinity) times nu (nu sigma-finite as an instance), and the independence of the
  all-time sigma-algebras of W and N. The passage text is unchanged since its earlier (author)
  reading and asks what the earlier report compared: the structure carries no extra data or
  restriction. The countable generation of E is an instance hypothesis of the statements, the
  compensated measure enters through the compensated integrals built on N, and only [0,T] of the
  time axis is used; none of this is a departure. Verdict: faithful.
  <!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-auditor source=B:sec2:basis@48a34954a4825f35c33d1e4d23384dae768090787f73d0c40c04ce3d3b6acabc -->

* `MVFBSDEJ.PaperSpec.ass_G` (`B:app:rank-closure`, `B:ass:G`, `B:tab:rankgeom`). B:ass:G
  (Assumption 2.4) is unchanged since the earlier reading: for G of full rank, s_min(G) > 0, the
  operator-norm bounds for G and G*, |x|^2 <= c_G|Gx|^2 (m >= n), |y|^2 <= c_G|G*y|^2 (n >= m), and,
  for G* injective, the Frobenius and L^2(nu) extensions, all of which ass_G states for every m, n
  >= 1 and G with rank min(m, n). Two passages are new. B:app:rank-closure (appendices.tex 196-199)
  uses Assumption 2.4 for G* injective when n > m, G injective when m > n, and both at m = n;
  B:tab:rankgeom (body.tex 1805-1807) says both kernels are trivial when m = n. Each follows from
  the two bounds of ass_G (G*y = 0 forces |y|^2 <= 0), at m = n from both together. The Case A/B and
  Assumption 2.5 parts of the first passage are other clauses (lem_rankdich, app_rank_floor), the
  table's perturbation rows numerical output. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: MVFBSDEJ.PaperSpec.ass_G ed839d34f480cba1be3399b151b019fa by=claude-auditor source=B:app:rank-closure@71c1b2a9e946ed308b62ee1c469298c6a7e3e9d6635e2effab5b051fcf4ed736 source=B:ass:G@8bd91d0b8d3411cd0d2bbfe7cd89552e32224723565d47817c30ddb36476595f source=B:tab:rankgeom@6dd5e6b730f1165b5603f3187542349f3d7b0e35e2811d7ba383d330fcfa47dc -->

* `APosteriori.PaperSpec.app_inventory_admissible` (`B:app:inv-admiss`, `B:ass:offdiag`,
  `B:conv:nodewise`, `B:ssec:lqinv`). B:app:inv-admiss (appendices.tex 1067-1106) states that the
  inventory benchmark satisfies Assumptions 2.2-2.5 with G = 1, beta1 = 0, beta2 = min{Q, Qbar},
  alpha = min(Q_T, Qbar_T), under cost positivity alone, over law-consistent inputs, admissible at n
  = m through the G-injective branch; B:ssec:lqinv (body.tex 1698-1700) that the model lies in the
  beta1 = 0, G-injective branch. Both passages are read here for the first time. The proposition,
  over any filtration and any n, d with G the identity (n = d = 1 an instance), assumes only R, Q,
  Qbar, Q_T, Qbar_T > 0 (kappa, abar, sigma0, h0 free) and concludes joint Borel measurability,
  Assumptions 2.2, 2.3 (explicit L), 2.5 with exactly these constants over the diagonal inputs (its
  Constants field the admissibility), Convention 3.1 on every grid (B:conv:nodewise), C.1
  (B:ass:offdiag) and time regularity. The full rank of G = 1 (c_G = 1) is immediate and not
  restated. Verdict: faithful.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba18109451ad06b2889 by=claude-auditor source=B:app:inv-admiss@46da45298d5cfef544df9c96169fc65100e9c066a48a64067932c469b97cd338 source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.app_inventory_beta1_forced` (`B:app:inv-admiss`, `B:ssec:lqinv`). Both
  pins widened from a label line to the whole text: B:app:inv-admiss to appendices.tex 1067-1106,
  B:ssec:lqinv to body.tex 1663-1714. For this clause they require line 1096 ("The additive noise
  leaves no dZ, dU on the left, so beta1 = 0 is forced") and lines 1698-1700 (the model lies in the
  beta1 = 0 branch): any constants with which the inventory model satisfies Assumption 2.5 have
  beta1 = 0. The proposition states exactly that: if 0 < n, 0 < d, 0 < T and Assumption25 holds for
  inventoryCoeffs with G = 1 and some alpha, beta1, beta2, then beta1 = 0. The rest of the widened
  text belongs to other clauses. Representation choice, the earlier report's broadening: the vector
  system with G = I_n, arbitrary parameters, any sigma-finite nu including 0, any filtration; n = d
  = 1 at the paper's cost-positive parameters gives the printed claim. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_beta1_forced ed839d34f480cba1dbcd5c9bc4f08a12 by=claude-auditor source=B:app:inv-admiss@46da45298d5cfef544df9c96169fc65100e9c066a48a64067932c469b97cd338 source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.app_inventory_pairing` (`B:app:inv-admiss`). B:app:inv-admiss now pins
  all of Appendix D.2 (appendices.tex 1067-1106) instead of its heading line. For this clause it
  requires lines 1070-1094: with G = 1, law-consistent inputs (xbar = E[dX], ybar = E[dY]) and
  constant sigma0, h0, the differences db = -kappa dX - abar xbar - dY/R and -df = kappa dY + abar
  ybar - Q(dX - xbar) - Qbar xbar; the kappa- and abar-cross terms cancel; and E[db dY + (-df) dX] =
  -Q E|dX - xbar|^2 - (1/R) E|dY - ybar|^2 - Qbar xbar^2 - (1/R) ybar^2. The proposition states this
  identity for every probability space, all square-integrable x = dX, y = dY with their means, and
  all real parameters; its right-hand side is free of kappa and abar, which is the two
  cancellations. I checked the algebra. The rest of the widened passage is other clauses; the
  verdict of the earlier reading stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_pairing ed839d34f480cba153320cf01165ca13 by=claude-auditor source=B:app:inv-admiss@46da45298d5cfef544df9c96169fc65100e9c066a48a64067932c469b97cd338 -->

* `APosteriori.PaperSpec.app_inventory_reported_constants` (`B:app:inv-admiss`). B:app:inv-admiss
  now pins all of Appendix D.2 (appendices.tex 1067-1106) instead of its heading line; the earlier
  reading had compared against the same sentences. This clause carries lines 1097-1099 (the
  reliability estimate uses the G-injective branch of Lemma A.1, whose floor min(alpha, beta2) does
  not involve beta1) and 1105-1106 (the canonical parameters give beta2 = min{1.0, 0.8} = 0.8 and
  alpha = min{0.9, 0.7} = 0.7). The proposition states min 1 (4/5) = 4/5, min (9/10) (7/10) = 7/10,
  the floor min (7/10) (4/5) = 7/10, and the injectivity of G = 1 on R^1. The representation choices
  of the earlier report stand: closed arithmetic, tied to the model only through the sibling clause
  app_inventory_admissible (beta1 = 0, beta2 = min{Q, Qbar}, alpha = min(Q_T, Qbar_T) as Assumption
  2.5 constants, admissible); the branch rendered as injectivity of G; the floor value implied, not
  printed. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_reported_constants ed839d34f480cba1e8fe76fadd5ce22c by=claude-auditor source=B:app:inv-admiss@46da45298d5cfef544df9c96169fc65100e9c066a48a64067932c469b97cd338 -->

* `APosteriori.PaperSpec.app_inventory_without_adjoint` (`B:app:inv-admiss`). B:app:inv-admiss
  now pins all of Appendix D.2 (appendices.tex 1067-1106) instead of its heading line. This clause
  is lines 1102-1103: the adjoint term cancels the forward crowding cross term, and without it an
  additional restriction on abar would be required. The proposition takes the scalar inventory
  coefficients with the driver lacking -abar m_Y(mu) and, for T, R, Qbar > 0 and abar^2 >= 4 Qbar/R,
  denies Assumption 2.5 with G = 1 for every alpha, beta1, beta2. At deterministic diagonal inputs
  the pairing is -(Qbar xbar^2 + abar xbar ybar + ybar^2/R), which vanishes at some nonzero point
  once abar^2 >= 4 Qbar/R, while admissible constants make the right side negative there. The hash
  moved only by the recorded import change. Representation choice, the earlier broadening: failure
  throughout that region, the printed necessity being its instance at one such abar (witness R = 1,
  Qbar = 4/5, abar = 2). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_without_adjoint ed839d34f480cba146d481453f40eb5f by=claude-auditor source=B:app:inv-admiss@46da45298d5cfef544df9c96169fc65100e9c066a48a64067932c469b97cd338 -->

* `APosteriori.PaperSpec.app_wp_complete` (`B:app:wp`). B:app:wp now pins Appendix A.3 (i)-(iii)
  up to Lemma A.2 (appendices.tex 379-625) instead of its label line; the earlier reading had read
  this clause's sentence, lines 582-585, whose text is unchanged: the admissibility constraints on M
  (conditional mean zero, the two conditional orthogonalities) are closed in the finite product of
  L^2 spaces, so S_pi, with the stability norm of lines 383-386, is complete. The proposition states
  both halves: an L^2 limit, node by node, of admissible martingales (M_0 = 0, E[dM_i | F_i] = 0,
  orthogonal to every I_i U) is admissible, and every Dpi-Cauchy sequence of candidates converges in
  Dpi to a candidate, Dpi being that squared norm. Representation choice, the earlier report's
  broadening: any grid drivers with a complete integrand space H; the paper's basis is the instance
  with the Levy grid drivers and H = R^d x L^2(nu). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_complete ed839d34f480cba1d8fad6b019e51ced by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 -->

* `APosteriori.PaperSpec.app_wp_finite_continuation` (`B:app:wp-steps`). B:app:wp-steps
  (appendices.tex 678-680) is a new entry pinning the closing sentence of Appendix A.3, the text the
  earlier reading quoted: iterating Lemma A.2 from E_0 in steps of c_star reaches E_1 in
  ceil(1/c_star) steps (this clause); "proving Proposition 3.7 with tau_0 = tau_wp" is the sibling
  clause app_wp_tau_wp. The proposition states, for every c > 0 and predicate WP with WP 0 and the
  step of Lemma A.2 (WP lam implies WP (lam + c') for lam in [0, 1], c' in (0, min(c, 1 - lam)]): WP
  1, WP at lam_i = min(1, i c) for i <= ceil(1/c), each increment in (0, c], and lam at ceil(1/c)
  equal to 1, the step count included. Representation choice, the earlier report's broadening: an
  abstract predicate and step, the printed claim being the instance WP = well-posedness of E_lam for
  every source and c = c_star. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_finite_continuation ed839d34f480cba1eb70df0815c207ec by=claude-auditor source=B:app:wp-steps@310e4c0401ee004804b76df7d5624c73bb9ecf9dc70b1bdde3ecbf25f4344c54 -->

* `APosteriori.PaperSpec.app_wp_full_tuple_complete` (`B:app:wp`). B:app:wp now pins Appendix A.3
  (i)-(iii) up to Lemma A.2 (appendices.tex 379-625) instead of its label line. This clause is lines
  582-585, whose text the earlier reading read: the admissibility constraints on M are closed, so
  S_pi, with the stability norm of lines 383-386 (E|M_N|^2 in the martingale channel), is complete.
  The proposition states that every sequence of candidates (adapted, square-integrable X, Y,
  integrands, admissible M with M_0 = 0) that is Cauchy for Dpi, that squared norm of the
  difference, converges in Dpi to a candidate of the same class, admissibility kept in the limit.
  Representation choices, as in the earlier report: abstract grid drivers with an isometric
  increment step and any Hilbert integrand space, the paper's basis being the Levy grid drivers with
  H = R^d x L^2(nu), where the unconditional orthogonality to I_i U is the printed conditional one.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_full_tuple_complete ed839d34f480cba1b6342a1646cc54e5 by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 -->

* `APosteriori.PaperSpec.app_wp_homotopy` (`B:app:wp`). B:app:wp now pins Appendix A.3 (i)-(iii)
  up to Lemma A.2 (appendices.tex 379-625) instead of its label line. This clause is step (i), lines
  387-428, whose text the earlier reading read: for the convex homotopy (1 - lam) G_lin + lam G_sch,
  G_lin = (-beta1 G* y, -beta1 G* z, -beta1 G* u, beta2 G x, G x), the Lipschitz bound holds with L'
  = max{L, beta1||G||, beta2||G||, ||G||}, the monotonicity with the same beta1, beta2, and terminal
  coercivity with alpha_* = min{1, alpha}, uniformly in lam. The proposition assumes the standing
  assumptions and Convention 3.1 for the scheme and concludes, for every lam in [0, 1], joint Borel
  measurability, Assumption 2.3 with L', Assumption 2.5 with (min 1 alpha, beta1, beta2) including
  admissibility, and Convention 3.1 with L'. That each E_lam has at most one solution (lines
  427-428) is the uniform stability of the sibling clause lem_contstep. The verdict stands. Verdict:
  faithful.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_homotopy ed839d34f480cba1875ce71299ffc4e6 by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 -->

* `APosteriori.PaperSpec.app_wp_linear_base` (`B:app:wp`). B:app:wp now pins Appendix A.3
  (i)-(iii) up to Lemma A.2 (appendices.tex 379-625) instead of its label line. This clause is step
  (ii), lines 430-580, whose text the earlier reading read: the linear endpoint E_0 is well posed
  for every square-integrable adapted source, with ||Theta||^2 <= C(E|xi_0|^2 + E|zeta|^2 + P), C =
  C(T, ||G||, beta1, beta2) uniform in tau and N, under tau||G||sqrt(beta1 beta2) <= 1 and the Young
  split's tau <= 1. The proposition fixes K(||G||, beta1, beta2, T) > 0 before basis and grid and
  gives, on every grid meeting both mesh conditions, existence and uniqueness (Dpi = 0) for every
  source and F_0-measurable datum, with that bound on every solution. Representation choice, the
  earlier report's broadening: any G and beta1, beta2 >= 0, no tau*_stab; the printed case is G of
  full rank with Assumption 2.5's constants and tau < tau_wp. Verdict: faithful with representation
  choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.app_wp_linear_base ed839d34f480cba1fc48c83f5b696d23 by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 -->

* `APosteriori.PaperSpec.app_wp_matrix_riccati` (`B:app:wp`). B:app:wp now pins Appendix A.3
  (i)-(iii) up to Lemma A.2 (appendices.tex 379-625) instead of its label line. This clause reads
  step (ii), lines 430-466, whose text the earlier reading read: the recursion P_N = G, P_i = (I +
  beta1 tau P_{i+1} G*)^{-1}(P_{i+1} + beta2 tau G), valid in every rank case; the inverted block
  has eigenvalues >= 1 and exists unconditionally; and sup_i ||P_i|| <= K_P (max{||G||,
  sqrt(beta2/beta1)} for beta1 > 0, (1 + beta2 T)||G|| for beta1 = 0) under tau||G||sqrt(beta1
  beta2) <= 1. The proposition states, for every G, beta1, beta2 >= 0, T > 0 and N, the matrices of
  that recursion with P_{i+1}G* positive semidefinite, the block positive definite with spectrum in
  [1, infinity), and the K_P bound in the Euclidean operator norm under exactly that mesh condition;
  no mesh restriction enters the block's positivity, as printed. The earlier verdict stands.
  Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_matrix_riccati ed839d34f480cba17253ff258baa4fe3 by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 -->

* `APosteriori.PaperSpec.app_wp_scalar_map` (`B:app:wp`). B:app:wp now pins Appendix A.3
  (i)-(iii) up to Lemma A.2 (appendices.tex 379-625) instead of its label line. This clause is lines
  467-472, whose text the earlier reading read: the scalar map x -> (x + beta2 tau sigma_k)/(1 +
  beta1 tau sigma_k x) is increasing on [0, infinity) precisely when beta1 beta2 tau^2 sigma_k^2 <=
  1, and under that condition leaves [0, K_P] invariant, lying below the identity above its fixed
  point sqrt(beta2/beta1) <= K_P. The proposition states, for beta1, beta2, sigma >= 0 and tau > 0,
  MonotoneOn on [0, infinity) iff beta1 beta2 tau^2 sigma^2 <= 1 (non-decreasing, under which <= 1
  is exact), and, under that condition, invariance of [0, K] for every K >= 0 with beta2 <= beta1
  K^2, which K_P satisfies when beta1 > 0. I rechecked the derivative and the endpoint condition.
  The earlier verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_map ed839d34f480cba1a02f4417108ce698 by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 -->

* `APosteriori.PaperSpec.app_wp_scalar_riccati` (`B:app:wp`). B:app:wp now pins Appendix A.3
  (i)-(iii) up to Lemma A.2 (appendices.tex 379-625); this clause reads lines 444-472, whose text
  the earlier reading read: one scalar recursion d_i = (d_{i+1} + beta2 tau sigma_k)/(1 + beta1 tau
  sigma_k d_{i+1}), d_N = sigma_k, per singular value; d = 0 along a zero singular value; d >= 0
  with denominators >= 1; and, under tau||G||sqrt(beta1 beta2) <= 1, d <= K_P, independent of tau
  and N. The proposition states, for beta1, beta2, sigma >= 0, T > 0, every N and the recursion with
  tau = T/N: nonnegativity, denominators >= 1, vanishing when sigma = 0, and, under tau sigma
  sqrt(beta1 beta2) <= 1, the bound max{sigma, sqrt(beta2/beta1)} for beta1 > 0, (1 + beta2 T) sigma
  for beta1 = 0. Representation choice, the earlier report's broadening: sigma in place of ||G||;
  sigma_k <= ||G|| gives the printed K_P. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_riccati ed839d34f480cba10a4f4896ece68b28 by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 -->

* `APosteriori.PaperSpec.app_wp_tau_wp` (`B:app:wp`, `B:app:wp-steps`). Two passages. B:app:wp
  now pins appendices.tex 379-625 instead of its label line; here it gives tau*_stab, the threshold
  of Proposition 3.5 with L' = max{L, beta1||G||, beta2||G||, ||G||} and alpha_* = min{1, alpha}
  (lines 425-427), and tau_wp = min{tau*_stab, 1/(||G||sqrt(beta1 beta2)), 1}, the middle entry
  +infinity when beta1 beta2 = 0 (lines 587-592). The new entry B:app:wp-steps (678-680), "proving
  Proposition 3.7 with tau_0 = tau_wp", the earlier reading read. The proposition asserts a valid
  two-source threshold pair exists and, for every such pair, under the standing assumptions, tau_wp
  > 0 (the middle entry dropped by an if when beta1 beta2 = 0) and, on every grid with tau < tau_wp
  where Convention 3.1 holds, an exact discrete solution in S_pi with initial value xi_0. Its text
  is unchanged since the earlier report, whose representation choices stand (any valid threshold,
  Convention 3.1 per grid, the encoding of S_pi, d unconstrained). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_tau_wp ed839d34f480cba1db6d7b731621c219 by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 source=B:app:wp-steps@310e4c0401ee004804b76df7d5624c73bb9ecf9dc70b1bdde3ecbf25f4344c54 -->

* `APosteriori.PaperSpec.eq_training_backward_bound` (`B:eq:training-backward-bound`,
  `B:sec8:training-bound`). Both pins widened. B:eq:training-backward-bound now includes its lead-in
  (body.tex 1589-1598): E^train with the interior coefficients at the same-batch law mu-hat_i and
  the terminal datum at rho-hat_N; rho_j the per-step backward defects of the loss, with C_i^Y =
  sum_{j<=i} rho_j; then (8.1), E|C_i^Y|^2 <= N sum_j E|rho_j|^2 = T sum_j tau^{-1} E|rho_j|^2
  uniformly in i. B:sec8:training-bound (1577-1604) adds the loss, the same-batch laws and E^train
  <= max(1, T) L, the sibling sec8_training_bound. The proposition states, for every batch with a.e.
  measurable defects and every i < N, the inequality for resY, the cumulative residual (3.CY) with M
  = 0 and f read at the empirical tuple law of the batch, and, for T > 0, the equality. The widened
  text adds nothing it lacks. Representation choice, the earlier report's broadening: E a [0,
  infinity]-valued integral against any measure (the batch mean at a Dirac mass), any increment
  functional and coefficients. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.eq_training_backward_bound ed839d34f480cba1b20021521749ecf8 by=claude-auditor source=B:eq:training-backward-bound@a7f8143c7ef3c4f3053f74e4f25a2bec9244c856b240eaf08f57e9f73762c4b3 source=B:sec8:training-bound@9e0701572af3b4767057daccb0d8ba50acbe3ec03e0bef3503b606f994c6ae25 -->

* `APosteriori.PaperSpec.fulllaw_certificate_assumption25` (`B:fig:admiss`,
  `B:rem:fulllaw-dissipation`, `B:ssec:fulllaw-setup`). B:rem:fulllaw-dissipation (appendices.tex
  1141-1166) says the direct construction extends to the full-tuple benchmark through the 4x4 matrix
  M; B:ssec:fulllaw-setup (body.tex 1283-1313, pin widened from the heading to the whole paragraph)
  prints the coefficients b = m_t - beta1 Y, sigma0 - beta1 Z, h0 - beta1 U, f = beta2 X, g = x and
  says Assumption 2.5 holds directly via M; B:fig:admiss (appendices.tex 1220-1226, new) calls
  positive M "admissible" at beta1 = beta2 = nu(E) = c_G = 1, (lambda_Z, lambda_U) varying. The
  proposition, unchanged, gives Assumption 2.5 with alpha = 1 and positive constants for these
  coefficients (statistic of the tuple mean, nu(E)-weighted U-channel) whenever M at c_G = 1 is
  positive definite, for all lambdas, so it covers the figure's admissible region. Representation
  choices kept: finite nu; the reported instance via the witness; the caption's "inadmissible" read
  as failure of the certificate, no converse being stated. Verdict: faithful with representation
  choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.fulllaw_certificate_assumption25 ed839d34f480cba18b44bb63af641258 by=claude-auditor source=B:fig:admiss@c9fd559bb4ea1ef78f5c00c74b2766903cebe36e78e5d62c60f1b8c3383594fa source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca source=B:ssec:fulllaw-setup@9053bc57a78182b6596e615f1105544ab7bce78cd96dd74fdb254a1cadb84ad8 -->

* `APosteriori.PaperSpec.lem_contstep` (`B:app:wp`, `B:lem:contstep`). B:lem:contstep
  (appendices.tex 626-634, unchanged) passes well-posedness for every square-integrable adapted
  source from E_lambda0 to E_lambda0+c for c in (0, min(c_star, 1 - lambda0)], c_star = 1/(2 K_stab
  L_hom) independent of lambda0. B:app:wp, now pinned over lines 379-625 instead of its label, fixes
  what the lemma uses: the homotopy against (-beta1 G^T Y, -beta1 G^T Z, -beta1 G^T U, beta2 GX, GX)
  (387-428), the source norm, L_lin = ||G|| max{1, beta1, beta2} and L_hom = (L + L_lin) sqrt(10
  max{1,T} + 4) (594-605). The proposition, unchanged, has Clam as that interpolation, the printed
  L_lin and L_hom, a K > 0 with D_pi <= K^2 (E|dzeta|^2 + sum_i tau E[|dchi|^2 + |dgamma|^2 +
  ||deta||^2 + |dphi|^2]) uniformly in lambda, and the printed radius. Other clauses hold the rest
  of the passage. Representation choices kept: K and the mesh threshold existential in the
  structural constants; GridWP also quantifies the initial datum. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_contstep ed839d34f480cba106f91dbc419c3f40 by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 source=B:lem:contstep@1290e246296bc15e6dc81410c411e634afe3645ae58a40e4b8b0015a3d8bd047 -->

* `APosteriori.PaperSpec.lem_rankdich` (`B:app:rank-closure`, `B:app:rank-floor`,
  `B:lem:rankdich`). B:lem:rankdich (appendices.tex 201-203, unchanged): for nonnegative alpha,
  beta1, beta2 with alpha + beta1 > 0 and beta1 + beta2 > 0, beta1 > 0 or (beta1 = 0, alpha > 0,
  beta2 > 0), with floors beta1 "in Case A" and min(alpha, beta2) "in Case B". New, read in full:
  B:app:rank-closure (196-199) names Case A and Case B as the rank regimes n > m and m > n, signs
  from Assumption 2.5; B:app:rank-floor (208-218) sets mu_star, max{beta1, min{alpha, beta2}} at n =
  m. The proposition, unchanged, states the dichotomy with each branch's floor positive and 0 < max
  beta1 (min alpha beta2), the square-case mu_star. The new passages make a choice explicit, so the
  verdict moves from faithful to representation: case names dropped, floors read per branch as the
  lemma's "therefore" requires. The rank-regime floors, which need Assumption 2.5's rank clause, are
  app_rank_floor's. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.lem_rankdich ed839d34f480cba1d454fa7ae9fcb024 by=claude-auditor source=B:app:rank-closure@71c1b2a9e946ed308b62ee1c469298c6a7e3e9d6635e2effab5b051fcf4ed736 source=B:app:rank-floor@beb5cf947bc9e78723967922824b245708f96914a2065bf2d50284401cbd0518 source=B:lem:rankdich@35313bff8f72e0046dc1db55f3301a4223124312d53ac44763a5740b5c051c5c -->

* `APosteriori.PaperSpec.prop_benchreg_moduli` (`B:discussion`, `B:prop:benchreg`,
  `B:rem:benchreg-inf`, `B:rem:finiteinf`, `B:rem:zfeedback`). New, read in full: B:discussion
  (body.tex 2213-2220) says the O(tau) rate is verified instance by instance, on the affine
  benchmark (Proposition 8.2) and the weighted infinite-activity benchmark (Remark D.1), and that
  Theorem 6.7 needs no such input. Unchanged: B:prop:benchreg (body.tex 1241-1245, Reg(tau) =
  O(tau)), B:rem:benchreg-inf (appendices.tex 984-1000), B:rem:finiteinf (body.tex 970-980) and
  B:rem:zfeedback (body.tex 956-968). The proposition, unchanged, gives finite constants, fixed
  before N, bounding the state modulus by C tau, the integrand projections by C tau^2 and Reg by C
  tau for any continuous solution of the linear benchmark. It allows any sigma-finite nu and any
  time-constant profile h0 in L^2(nu), in the Remark D.2 range. Both instances the discussion names
  are covered: the single mark, and nu = Lambda e^-2 de with profile h0 e chi(e), in L^2(nu).
  Representation (broader) as before: general dimensions, parameters, nu and profile. Verdict:
  faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.prop_benchreg_moduli ed839d34f480cba134b21a65f1948b94 by=claude-auditor source=B:discussion@a75153c415cbb5271acf70585666450eebe967ee4504d98982ff080b6eeb1d5b source=B:prop:benchreg@0f9fe74f0eeabdb496e3c7db2781a709e64bf234afafc5558e8f111d663f4ec3 source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:rem:zfeedback@b60a2535e8b6840bf3eb9523612cbcdb6457dabe598c1c3b067909ed19907268 -->

* `APosteriori.PaperSpec.prop_pert` (`B:intro:contributions`, `B:prop:pert`). B:prop:pert
  (body.tex 514-527, unchanged): under Assumptions 2.2-2.5, tau_stab > 0 and C_stab depending only
  on L, T, ||G||, c_G, alpha, beta1, beta2 and the rank case bound the S_pi distance between the
  exact discrete solution and a perturbed tuple of (3.3)-(3.4) by C_stab(E|dX_0|^2 + E|zeta|^2 + P)
  for tau < tau_stab. New, read in full: B:intro:contributions (body.tex 109-126), whose item (A)
  says Theorem 4.3 rests on this perturbation-stability estimate, adding nothing to Proposition 3.5.
  The proposition, unchanged, quantifies tau_stab and C_stab first as functions of exactly those
  constants and the rank case, and concludes D_pi <= C_stab times the initial gap, the terminal
  defect and the mesh-weighted defect norm. Representation choices kept: defects coordinatewise with
  (gamma, eta) one integrand, the perturbed scheme with coefficients along Theta' at its own laws,
  Convention 3.1 and joint Borel measurability at the grid, n, m >= 1 and T > 0 explicit. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba14c3c357584d16cb7 by=claude-auditor source=B:intro:contributions@30019b6bb3f1e1b70459b82dd63ba5b34f02b2818b87561023104468a77a88d5 source=B:prop:pert@83da049bf74b949694e862f35fc2f0d7c543ba836eb7173324720d1fbcb96fce -->

* `APosteriori.PaperSpec.prop_wp_exist` (`B:app:wp`, `B:prop:wp-exist`). B:prop:wp-exist
  (body.tex 548-552, unchanged): under Assumptions 2.2-2.5 there is tau_0 > 0 such that for every
  grid with tau < tau_0 the Euler scheme (3.1)-(3.2) has a solution in S_pi. B:app:wp, now pinned
  over appendices.tex 379-625 instead of its label, announces the continuation proof of this
  existence claim (379-381) and says three facts give well-posedness of E_1 in S_pi (391); the steps
  it then sets out are held by other clauses, uniqueness by the well-posedness theorem. The
  proposition, unchanged, gives tau_0 > 0 after the model and, for every N with T/N < tau_0 at which
  Convention 3.1 holds, a tuple in S_pi solving the scheme with coefficients at its own laws and X_0
  = xi0. Representation choices kept: Convention 3.1 at the grid in question, S_pi as coordinatewise
  tuples with admissible M, n, m >= 1 and T > 0 explicit. Verdict: faithful with representation
  choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.prop_wp_exist ed839d34f480cba10cb10b350d73fffe by=claude-auditor source=B:app:wp@21c56270af06d52cc837a9387cbe35a9d56fe3d09d1008502a0c9a0ea2413314 source=B:prop:wp-exist@df04d817ae6b45c588f859a130cc0394ff8524879521dafe40b38a111ab79f2a -->

* `APosteriori.PaperSpec.rem_cont_rate` (`B:abstract`, `B:discussion`, `B:intro:contributions`,
  `B:rem:cont-rate`, `B:rem:zfeedback`, `B:sec:conclusion`). B:rem:cont-rate (body.tex 945-954) and
  B:rem:zfeedback (956-968), unchanged: if omega(tau) = O(tau^1/2) and Reg(tau) = O(tau) as tau ->
  0, then (c E_pi - C tau)_+ <= D_c <= C(E_pi + tau), c from Theorem 6.7, C possibly larger. Four
  passages are new, each read in full: the abstract (aposteriori_master.tex 18-36: O(tau) when the
  time modulus is O(tau^1/2) and the solution has first-order path regularity), contribution (B)
  (body.tex 115-118), the conclusion (2238-2245: "under the coefficient- and path-regularity
  conditions of Remark 6.8") and the discussion (2217-2220: the rate is verified per instance). Each
  restates the remark's two rate hypotheses, which the proposition, unchanged, takes along the grids
  T/N eventually in N, concluding the two-sided bound with Theorem 6.7's c and a larger rate
  constant on all fine enough grids, every candidate. Representation choices kept: rates along
  uniform grids (equivalent for omega, nondecreasing), constants as existential functions, truncated
  subtraction for the positive part. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_cont_rate ed839d34f480cba187fef5dea0650d02 by=claude-auditor source=B:abstract@675ebb1d80b5eafbe0902f4fd35e4cf69e8cfe52c0047eeba52cb2a7285724a9 source=B:discussion@a75153c415cbb5271acf70585666450eebe967ee4504d98982ff080b6eeb1d5b source=B:intro:contributions@30019b6bb3f1e1b70459b82dd63ba5b34f02b2818b87561023104468a77a88d5 source=B:rem:cont-rate@b80375877d587441500c1b965d2d769eeebb33adff66fd48c3b4291b5bd2c7fd source=B:rem:zfeedback@b60a2535e8b6840bf3eb9523612cbcdb6457dabe598c1c3b067909ed19907268 source=B:sec:conclusion@17031c8b632e539592686dd1815055fa04065de0e11e272ae97871a1efa9849a -->

* `APosteriori.PaperSpec.rem_direct_benchmark_mono_floors` (`B:macros:apocert`, `B:macros:mono`,
  `B:rem:direct-benchmark-mono`). B:rem:direct-benchmark-mono (appendices.tex 1113-1137, unchanged)
  gives the computed floors \monoBaseVal, \monoStrongVal, \monoWeakVal for the scalar settings beta1
  = beta2 = \rv{apocert.betaOne}, \rv{apocert.betaStrong}, \rv{apocert.betaWeak} at c_G = nu(E) = 1.
  The two new passages are the macro definitions, read in full: B:macros:apocert (results-macros.tex
  3-8) sets the coupling 0.2 (of Table 10's scalar rows) and beta = 1, 2, 0.3; B:macros:mono
  (figs/aposteriori_mono.tex 1-4) sets the floors 0.95, 1.95, 0.25 (and 0.84, not this clause's).
  The proposition, unchanged, takes the smallest eigenvalue of [[beta + 0.2, -0.1], [-0.1, beta]],
  the remark's matrix at G = 1, abar = cbar = 1/5, and states 0.95 <= lam(1) < 0.96, 1.95 <= lam(2)
  < 1.96, 0.25 <= lam(3/10) < 0.26: the printed values, the floor read as the two-decimal lower
  bound as in Remark D.3. The macros agree with the values the earlier reading resolved, so the
  verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.rem_direct_benchmark_mono_floors ed839d34f480cba1f3401436164f15a3 by=claude-auditor source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 -->

* `APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr` (`B:fig:matched`,
  `B:rem:exact-effectivity`). B:rem:exact-effectivity (body.tex 1224-1239, unchanged): on the scalar
  state-law benchmark, perturbing only Z and U by square-integrable F_{t_i}-measurable integrands
  gives D_pi/E_pi = (1 + beta1^2)^-1 whenever A > 0. New, read in full: B:fig:matched (body.tex
  2035-2040), the Figure 5 caption, whose panel (b) plots the integrand effectivity at N = 160 for
  three feedback coefficients against the population prediction (1 + beta1^2)^-1, the markers of the
  integrand directions overlapping near the common value; the rest describes plotted output. The
  proposition, unchanged, holds on every grid and for every beta1, for any candidate equal to the
  exact discrete solution in X, Y, M with A > 0 (Z and U one integrand), and gives E_pi > 0 and
  D_pi/E_pi = 1/(1 + beta1^2). It thus covers N = 160, each plotted beta1 and each integrand
  direction. Representation (broader) as before: any T, sigma-finite nu with profile h0 in L^2(nu),
  arbitrary parameters. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr ed839d34f480cba18513cc687a8742c2 by=claude-auditor source=B:fig:matched@09e48c59f0f8ff3a6af38e100cd26dcea7835020c56deaefac4e0f33c9ef8939 source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr` (`B:fig:admiss`, `B:macros:fulllaw`,
  `B:macros:mono`, `B:rem:fulllaw-dissipation`, `B:ssec:fulllaw-setup`). B:rem:fulllaw-dissipation
  (appendices.tex 1141-1166, unchanged) gives lambda_min(M) = (38 - sqrt 17)/40 at beta1 = beta2 =
  nu(E) = c_G = 1 and the weights \flLamVal, with two-decimal lower bound \monoFullLawVal. New, read
  in full: B:fig:admiss (appendices.tex 1220-1226) repeats the value, approx 0.8469, with 0.84 its
  lower bound; B:macros:fulllaw (figs/aposteriori_fulllaw.tex 5) sets the weights (0.15, 0.10, 0.08,
  0.06); B:macros:mono (figs/aposteriori_mono.tex 1-4) sets 0.84; B:ssec:fulllaw-setup (body.tex
  1283-1313) says that at these couplings the smallest eigenvalue exceeds 0.84. The proposition,
  unchanged, states that (38 - sqrt 17)/40 is the least element of the real spectrum of the Remark
  D.3 matrix at exactly these parameters and that 0.84 < (38 - sqrt 17)/40, the strict "exceeds" of
  the section. The macro values agree with those the earlier reading resolved, so the verdict
  stands. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr ed839d34f480cba10c6fe7f963a8d0cc by=claude-auditor source=B:fig:admiss@c9fd559bb4ea1ef78f5c00c74b2766903cebe36e78e5d62c60f1b8c3383594fa source=B:macros:fulllaw@179fdc2f393bef515c1d09d2ef90751ab0c364abce77f1f2866e498b4f2ee022 source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca source=B:ssec:fulllaw-setup@9053bc57a78182b6596e615f1105544ab7bce78cd96dd74fdb254a1cadb84ad8 -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum` (`B:fig:admiss`, `B:macros:fulllaw`,
  `B:macros:mono`, `B:rem:fulllaw-dissipation`). B:rem:fulllaw-dissipation (appendices.tex
  1141-1166, unchanged) prints the spectrum {1, 1, (38 - sqrt 17)/40, (38 + sqrt 17)/40} at beta1 =
  beta2 = nu(E) = c_G = 1 and the weights \flLamVal, lambda_min approx 0.8469223594, two-decimal
  lower bound \monoFullLawVal. New, read in full: B:fig:admiss (appendices.tex 1220-1226) repeats
  lambda_min = (38 - sqrt 17)/40 approx 0.8469 with 0.84 its two-decimal lower bound;
  B:macros:fulllaw (figs/aposteriori_fulllaw.tex 5) sets the weights (0.15, 0.10, 0.08, 0.06);
  B:macros:mono (figs/aposteriori_mono.tex 1-4) sets 0.84. The proposition, unchanged, factors the
  characteristic polynomial of the Remark D.3 matrix at exactly these values as (X - 1)^2 (X -
  lambda-) (X - lambda+), bounds |lambda- - 0.8469223594| < 5e-11 (so also approx 0.8469) and states
  0.84 <= lambda- < 0.85. Representation choices kept: multiplicity via the characteristic
  polynomial, minimality implicit (stated in the sibling clause), rounding and floor as windows.
  Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum ed839d34f480cba18ed06de1d6b04c65 by=claude-auditor source=B:fig:admiss@c9fd559bb4ea1ef78f5c00c74b2766903cebe36e78e5d62c60f1b8c3383594fa source=B:macros:fulllaw@179fdc2f393bef515c1d09d2ef90751ab0c364abce77f1f2866e498b4f2ee022 source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a source=B:rem:fulllaw-dissipation@1f0a1502721e19a55ffa094d1de0a8c8480fe8c4ffc6c947ca029484bb5318ca -->

* `APosteriori.PaperSpec.rem_joint_admiss` (`B:ass:offdiag`, `B:conv:nodewise`,
  `B:macros:apocert`, `B:rem:joint-admiss`, `B:sec9:omega-zero`, `B:subsec:benchmark-protocol`,
  `B:tab:certcard`). Unchanged: B:rem:joint-admiss (appendices.tex 1168-1216: alpha = 1, min{beta_i,
  lambda_min} and the printed L give Assumptions 2.3, 2.5, C.1 with L_mu = L and Convention 3.1 for
  every N, omega = 0), B:ass:offdiag (852-861), B:conv:nodewise (body.tex 361-370). Read in full:
  B:subsec:benchmark-protocol (body.tex 1187-1196: beta1 > 0 branch; base, strong, weak, rank
  regimes, sigma0 = 0 each satisfy Assumption 2.5); B:tab:certcard (appendices.tex 1045-1061), whose
  rank-row coupling changed from 0.2 to 0.15; B:macros:apocert (results-macros.tex 3-8: alpha = 1,
  couplings 0.2, beta values); B:sec9:omega-zero (body.tex 1851: omega = 0). The proposition,
  unchanged, gives for the linear benchmark with G of full rank, beta1 > 0, cbar, Gbar >= 0 and the
  determinant condition, any sigma0, h0: lambda_min > 0, all these hypotheses with the printed
  constants, timeModulus = 0. Every reported setting meets its hypotheses; for the rank row at 0.15,
  tab_certcard_rank_geometry checks the unprinted matrices. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_joint_admiss ed839d34f480cba1cd460b718b4909ad by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 source=B:rem:joint-admiss@a14e224bf5726c39e68e5e51fe621ff64f5b7252940aef85b05dce2f499403df source=B:sec9:omega-zero@2951988ebe0c3a5688aed5fec1720171e5541999c0a6f6b80d8bdb14338cb569 source=B:subsec:benchmark-protocol@872a20c4dbcde136bd9eb31e06dc19587762febabcb47b8af2bb4b7961167665 source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->

* `APosteriori.PaperSpec.rem_omega_independent` (`B:rem:omega-verify`, `B:sec9:omega-zero`).
  B:rem:omega-verify (body.tex 886-901, unchanged) says that for time-independent coefficients omega
  = 0, the remainder of Theorem 6.7 then reducing to Reg(tau). New, read in full: B:sec9:omega-zero
  (body.tex 1851), which applies this to the time-homogeneous linear benchmark of section 9.1.4:
  omega = 0, so the computed remainder is Reg(tau) alone. The proposition, unchanged, assumes psi(t,
  theta, mu) = psi(s, theta, mu) for s, t in [0, T] and psi among b, sigma, h, f, and concludes
  timeModulus T C tau = 0 for every tau, the modulus being (6.3) with its growth weight. The
  benchmark's coefficients do not depend on t, so the new sentence is an instance (its
  benchmark-specific form is also rem_joint_admiss's conjunct timeModulus = 0); the substitution
  into the remainder is, as before, not a separate clause. The verdict stands. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_omega_independent ed839d34f480cba14f44509f3ca3fd3a by=claude-auditor source=B:rem:omega-verify@722898540c27188af1c1d17f5f08145d6b9ff785494fb85394697e859bc49326 source=B:sec9:omega-zero@2951988ebe0c3a5688aed5fec1720171e5541999c0a6f6b80d8bdb14338cb569 -->

* `APosteriori.PaperSpec.sec2_additive_branch` (`B:sec2:rsz-reduction`). B:sec2:rsz-reduction is
  now pinned over body.tex 305-308, not its first line; the revision adds "When nu != 0" to the
  additive-jump sentence. Lines 306-308: on the beta1 > 0 branch h is U-dissipative, and with nu
  nonzero an additive jump coefficient h = h(t, x, e) forces the G-injective branch m >= n, alpha,
  beta2 > 0 (the companion well-posedness paper, Remark 2.10). The proposition, unchanged, is that
  remark: under Assumption 2.5 with G of full rank, n, m >= 1, T > 0 and nu nonzero, for a.e. t and
  diagonal inputs differing only in U, E int <dh, G^T dU> dnu <= -beta1 E||G^T dU||^2; h depending
  on t and x only, not on the law, gives beta1 = 0, n <= m, alpha, beta2 > 0; m < n forces beta1 >
  0. The added nu != 0 was already its hypothesis. Lines 305-306 are sec2_nojump_pairing's. Verdict:
  faithful.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec2_additive_branch ed839d34f480cba131d882bae3402686 by=claude-auditor source=B:sec2:rsz-reduction@cef5d6c7489ad834c23fdfac4233c2272566cc42026a7173adfe2f0855a438a4 -->

* `APosteriori.PaperSpec.sec2_nojump_pairing` (`B:sec2:rsz-reduction`). B:sec2:rsz-reduction is
  now pinned over body.tex 305-308 instead of its first line; the clause's sentence (305-306) is
  unchanged: when the jump component is absent, Assumption 2.5 reduces to the monotonicity
  hypothesis H.1(1) of the cited Brownian work. The rest (306-308, now with "When nu != 0") is
  sec2_additive_branch's. The proposition, unchanged, states for every mark space, dimension, G,
  coefficients over nu = 0, time, points and laws that the (2.7) integrand equals <db, G^T dY> +
  <dsigma, G^T dZ>_F + <-df, G dX>: the jump pairing vanishes, leaving the Brownian pairing. I
  record representation rather than faithful, a choice the earlier reading noted without classing:
  the reduction is read as the vanishing of the left-hand jump pairing. The right-hand -beta1 E||G^T
  dU||^2 term, zero because L^2(0) is trivial, is left implicit, and the cited H.1(1) is not
  restated. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec2_nojump_pairing ed839d34f480cba14c48e38f8d5b9deb by=claude-auditor source=B:sec2:rsz-reduction@cef5d6c7489ad834c23fdfac4233c2272566cc42026a7173adfe2f0855a438a4 -->

* `APosteriori.PaperSpec.sec2_predictable_jump` (`B:sec2:progressive`). B:sec2:progressive is now
  pinned over body.tex 223-224 instead of its first line; the text is as the earlier reading quoted
  it. Its second half requires that the jump coefficient, evaluated along the predictable tuple
  Theta^- and the law flow mu^-, be predictable as an L^2(nu)-valued process. The proposition,
  unchanged, assumes the standing joint Borel measurability of the coefficients, a predictable
  H-valued process Theta and a Borel law flow rho into P_2(H) with the W_2 Borel sigma-algebra, and
  concludes that s -> 1_[0,T](s) h(s, Theta_s, rho_s) is predictable for the filtration. The first
  half (progressive measurability of every evaluation along D_t) is sec2_progressive's.
  Representation choices kept: a general predictable tuple and Borel flow in place of Theta^- and
  mu^- (mu^- extended measurably off [0,T]), processes indexed by the reals with the horizon as an
  indicator, any filtration. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_predictable_jump ed839d34f480cba16b26e31f5be9d0e8 by=claude-auditor source=B:sec2:progressive@269eddd002dd42fb8892b20f4a6d477903cbce2cc5333ef621d27dbe83e6b4ab -->

* `APosteriori.PaperSpec.sec2_progressive` (`B:sec2:progressive`). B:sec2:progressive is now
  pinned over body.tex 223-224 instead of its first line; the text is as the earlier reading quoted
  it. Its first half requires every coefficient evaluation along D_t to be progressively measurable;
  the second (the predictable jump coefficient) is sec2_predictable_jump's. The proposition,
  unchanged, states that the standing joint Borel measurability of the coefficients gives
  CoeffRegular: for every tuple of the class ProgTuple, the drift, diffusion and driver processes s
  -> 1_[0,T](s) psi(s, Theta_s, Law Theta_s) are jointly and progressively measurable, with a
  marked-progressive L^2(nu) representative of the jump evaluation. Representation choices kept: the
  class ProgTuple (X, Y adapted right-continuous, Z, U progressive with finite energy), which
  contains the model's tuples of the printed scope; the law argument the tuple's actual law;
  processes on the reals with the horizon as an indicator; any filtration; joint measurability and
  the jump representative as extra conclusions. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec2_progressive ed839d34f480cba1c9dc5757782364d2 by=claude-auditor source=B:sec2:progressive@269eddd002dd42fb8892b20f4a6d477903cbce2cc5333ef621d27dbe83e6b4ab -->

* `APosteriori.PaperSpec.sec2_prp_enlargement` (`B:sec2:prp-enlargement`). B:sec2:prp-enlargement
  is now pinned over body.tex 134-143 instead of an empty region; the text is the one the earlier
  reading quoted (lines 131-144 then). It requires: L^2(nu; R^m) separable for a sigma-finite,
  countably generated mark space (134-135), and the Brownian-Poisson predictable representation
  property kept by the usual augmentation of the filtration of W, N and an independent F_0
  (140-143). The intensity, compensator and augmentation (134-139) are the standing basis, held
  elsewhere. The proposition, unchanged, is the conjunction of separability of L^2(nu; R^j) for
  every j >= 1 under exactly those hypotheses, and, for a d-dimensional Brownian motion and an
  independent Poisson random measure with an independent G0, a representation of every
  square-integrable martingale of the enlarged augmented filtration on [0, T] by predictable
  finite-energy (Z, U), unique up to null energy. The enlarged property is a conclusion, not
  assumed. The verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec2_prp_enlargement ed839d34f480cba187f2154fa59d4c48 by=claude-auditor source=B:sec2:prp-enlargement@188f01c86e8c4f1b152cac8680244480b140d75eafa179a4986b7da1af80c4f5 -->

* `APosteriori.PaperSpec.sec2_reps_flows` (`B:sec2:reps`). B:sec2:reps is now pinned over
  body.tex 156-166 instead of the subsection heading, with the text the earlier reading quoted. It
  requires (159-161, citing Lemma A.1 of the companion well-posedness paper) that the law flows s ->
  mu_s and s -> mu_s^- of a tuple with fixed predictable representatives Z, U are Borel, the
  coefficient identities holding dt-a.e. and independent of the representatives; 162-166 say how
  this is used and claim nothing further. The proposition, unchanged, gives for every tuple of
  CadlagPredTuple (cadlag adapted X, Y, predictable Z, U, integrable) Borel measurability of both
  flows into P_2(H) with its W_2 Borel sigma-algebra, their equality with the image laws of Theta_s
  and Theta_s^- for a.e. s, and mu_s = mu_s^- for a.e. s. Representation choices kept: the canonical
  flow with a default off L^2; the agreement of mu and mu^-, true for cadlag tuples, added;
  representative independence is sec2_reps_invariant's. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_reps_flows ed839d34f480cba11a2b3651abedff76 by=claude-auditor source=B:sec2:reps@715a5212457005391eafa5d3218ce1870f0e8fb08f1e4f083d48bff5c4e4502d -->

* `APosteriori.PaperSpec.sec2_reps_invariant` (`B:sec2:reps`). B:sec2:reps is now pinned over
  body.tex 156-166 instead of the subsection heading; the text is the one the earlier reading quoted
  (155-166 then). It requires (156-161, citing Lemma A.1 of the companion well-posedness paper):
  identities involving the representatives Z, U and the flows mu, mu^- hold dt-a.e., independent of
  the representatives; 162-166 describe use. The proposition, unchanged, takes Z = Z' a.e. for dt x
  dP, U = U' a.e. for dt x dP x nu, and flows rho, rho' representing the laws of the two tuples for
  a.e. s, and concludes rho = rho' for a.e. s and psi(s, Theta_s, rho_s) = psi(s, Theta'_s, rho'_s)
  for dt x dP-a.e. (s, omega), for any map psi. Representation (broader) as before: no
  predictability, cadlag property or Borel measurability is assumed; the printed claim takes psi
  among b, sigma, h, f, and mu^- via left limits. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_reps_invariant ed839d34f480cba1abc25862f5a8ac4f by=claude-auditor source=B:sec2:reps@715a5212457005391eafa5d3218ce1870f0e8fb08f1e4f083d48bff5c4e4502d -->

* `APosteriori.PaperSpec.sec2_single_null_set` (`B:sec2:single-null-set`). B:sec2:single-null-set
  (body.tex 226-227) now pins the whole sentence: for each interior condition stated dt-a.e. there
  is a single null set of times outside which it holds for every admissible pair in D_t. The
  interior dt-a.e. conditions are those of Assumptions 2.3 (Lipschitz) and 2.5 ((2.7)). The
  proposition assumes Assumption23 and Assumption25 for arbitrary space, coefficients and constants
  and gives one measurable Lebesgue-null S with LipInteriorAt and Mono27At at every t in [0,T]
  outside S; both quantify over all pairs of diagonalInputs at t (strongly F_t-measurable, L^2, own
  law), so S does not depend on the pair. One S for both conditions is at least as strong as one per
  condition. The added second line is the clause the earlier reading already checked (it quoted the
  full sentence); verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec2_single_null_set ed839d34f480cba151d6828e4fb7f35c by=claude-auditor source=B:sec2:single-null-set@2a54102fcca9a561e67f951e9e5b9c876876f13567c3da504c9c9efaf9180f91 -->

* `APosteriori.PaperSpec.sec2_state_law_eval` (`B:subsec:fulllaw`). B:subsec:fulllaw (body.tex
  189-191) now pins the whole sentence: the state-law case is recovered by restricting the interior
  law argument to Law(X_s), and every result below then holds with the Wasserstein terms on
  P_2(R^n). This clause carries the first half: for any square-integrable tuple Theta, every t and
  every point theta, the lift ofStateLaw (psi(t,theta,mu) = psi~(t,theta,margX mu), margX the image
  under the projection onto the X channel) read at Law(Theta) equals psi~ read at Law(X), for b,
  sigma, h, f, and g is unchanged. The second half (results with W_2 on P_2(R^n)) is carried by the
  sibling clauses marginal, transfer and mono. The earlier reading already quoted the full sentence;
  the added lines change nothing. Representation choices kept: the state-law system is the lifted
  record; the consequence for equations, schemes and residuals is carried by this identity, not
  separate conjuncts; MemLp avoids the default law. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_eval ed839d34f480cba1b2c7d11aad21179a by=claude-auditor source=B:subsec:fulllaw@86627de03b07972d42767b88acdbb10cec786e3ef1d7aa904db0f50efccea48b -->

* `APosteriori.PaperSpec.sec2_state_law_marginal` (`B:sec8:linear-benchmark`,
  `B:subsec:fulllaw`). Two passages. B:subsec:fulllaw (body.tex 189-191), now the whole sentence:
  restricting the interior law argument to Law(X_s), every result holds with W_2 on P_2(R^n).
  B:sec8:linear-benchmark (body.tex 1171-1185, new): the benchmark coefficients, G^+G the projector,
  couplings through G, and, at 1183-1185, the mean field entering only through E X, so the benchmark
  is the state-law specialisation of §2.3. The proposition states the three facts about the
  X-marginal on which that restriction rests: W_2(margX mu, margX mu') <= W_2(mu, mu') (Euclidean
  against Hilbert-norm W_2), margX Law(Theta) = Law(X) for square-integrable Theta, and margX
  delta_0 = delta_0. The benchmark sentence itself is the sibling clause sec8_benchmark_state_law
  (benchCoeffs = ofStateLaw of barycentre-reading coefficients), as the inventory's scope note says;
  the benchmark passage asks nothing of the marginal that this proposition lacks or contradicts.
  Verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_marginal ed839d34f480cba1eb72b3b4ba22df78 by=claude-auditor source=B:sec8:linear-benchmark@76fef5c1b5d8b46d18700f67b9c14aaac995133bd10f40fdc2aa9a675b68b3d2 source=B:subsec:fulllaw@86627de03b07972d42767b88acdbb10cec786e3ef1d7aa904db0f50efccea48b -->

* `APosteriori.PaperSpec.sec2_state_law_mono` (`B:subsec:fulllaw`). B:subsec:fulllaw (body.tex
  189-191) now pins the whole sentence: restricting the interior law argument to Law(X_s) recovers
  the state-law case, and every result below then holds with W_2 on P_2(R^n). For the monotonicity
  hypotheses this needs the state-law forms to lift with the same constants. The proposition gives,
  on every filtered probability space and for arbitrary state-law coefficients: at every t, Mono27At
  of the lift ofStateLaw iff the state-law (2.7) at (Theta, Law X) over all diagonal inputs, same G,
  beta_1, beta_2; Assumption 2.5 of the lift iff its state-law form, same G, alpha, beta_1, beta_2;
  and, for L >= 0, the state-law Lipschitz bound (W_2 on P_2(R^n)) and (2.7) at every node t_i, i <
  N, give Convention 3.1 for the lift with the same constants. The earlier reading already quoted
  the full sentence; the added lines change nothing. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_mono ed839d34f480cba1032fa5cd7d64e50e by=claude-auditor source=B:subsec:fulllaw@86627de03b07972d42767b88acdbb10cec786e3ef1d7aa904db0f50efccea48b -->

* `APosteriori.PaperSpec.sec2_state_law_transfer` (`B:subsec:fulllaw`). B:subsec:fulllaw
  (body.tex 189-191) now pins the whole sentence: restricting the interior law argument to Law(X_s)
  recovers the state-law case, and every result below then holds with W_2 on P_2(R^n). For the
  non-monotonicity hypotheses this means the state-law forms give the full-tuple ones with the same
  constants. The proposition, for arbitrary state-law coefficients and L, L_mu >= 0, gives for the
  lift ofStateLaw: the origin values of Assumption 2.2 iff those of the state-law maps at delta_0;
  joint Borel measurability from that on [0,T] x H x P_2(R^n); Assumption 2.3 with the same L, and
  LipInteriorAt at every fixed t (hence at the nodes); Assumption C.1 with the same L_mu; and the
  time regularity of Assumption 6.4. Monotonicity is the sibling clause sec2_state_law_mono. The
  earlier reading already quoted the full sentence; the added lines change nothing. Verdict:
  faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_transfer ed839d34f480cba1f1787ba0726ba73d by=claude-auditor source=B:subsec:fulllaw@86627de03b07972d42767b88acdbb10cec786e3ef1d7aa904db0f50efccea48b -->

* `APosteriori.PaperSpec.sec3_kw_unique` (`B:sec3:kw-unique`). B:sec3:kw-unique (body.tex
  354-359) now pins the whole sentence: (3.2) rearranges to Delta Y_i + f_i tau = Z_i Delta W_i +
  int U_i dN~_i + Delta M_i, whose right-hand side is the Kunita-Watanabe decomposition, unique by
  Lemma 3.4. The rearrangement is the algebra of (3.2) (pinned in B:eq:dbwd), and the components of
  a solution in S_pi meet the conditions of the decomposition by Definition 3.3 and the solution
  space. The proposition states the uniqueness on the enlarged basis, every tau > 0, N and cell i:
  two decompositions IsKWDecomp of the same R (Z, U square-integrable and F_{t_i}-measurable, Delta
  M square-integrable, F_{t_{i+1}}-measurable and admissible, the genuine compensated integral)
  agree a.s. in Z, U and Delta M, including the jump slot. It is coordinatewise, an exact
  equivalence for the R^m form; R is arbitrary (no E_i R = 0), which is broader. The earlier reading
  cited 354-359 already; verdict unchanged. Verdict: faithful.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec3_kw_unique ed839d34f480cba160f306a87f854aa6 by=claude-auditor source=B:sec3:kw-unique@b4fb1d264091b0224c45fd7377ab72efc6cbd427c1f83841a676a8dcd007d0ff -->

* `APosteriori.PaperSpec.sec3_orthogonal_witness` (`B:sec:scheme`). B:sec:scheme (body.tex
  482-490) now pins the whole paragraph: the orthogonal component need not vanish on the standing
  basis; for d >= 1, ((Delta W^(1)_i)^2 - tau) e_1 is centred and orthogonal to Delta W_i and the
  compensated-Poisson increments, hence a nonzero admissible increment (Definition 3.3); so
  predictable representation does not eliminate the discrete complement, the M-channel coming from
  the discretisation. The proposition, on the enlarged Levy basis for every tau > 0, N, cell i and
  coordinate j, gives IsAdmissibleIncr of (Delta W^j_i)^2 - tau (conditionally centred, orthogonal
  to every Delta W^j and to int a dN~_i for every square-integrable F_{t_i}-measurable random a),
  energy 2 tau^2, and not a.e. zero. The PRP conclusion combines this with sec2_prp_enlargement; the
  last sentence is exposition (inventory scope note). The added lines were already read earlier
  (482-490). Representation choices kept: scalar coordinate form; tau > 0 arbitrary;
  F_{t_{i+1}}-measurability not a separate conjunct. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec3_orthogonal_witness ed839d34f480cba1538089318be31573 by=claude-auditor source=B:sec:scheme@d5c5f0ade9b3ffde7310ce4c5ac1bf7b11238d6b352281304f60298029425f2b -->

* `APosteriori.PaperSpec.sec6_continuous_wellposed` (`B:sec:contres`). B:sec:contres (body.tex
  820-823) now pins the whole opening sentence of §6: under Assumptions 2.2-2.5 the continuous
  system admits a unique solution Theta in S on the standing Brownian-Poisson basis (companion
  paper, Theorems 3.3 and 3.5), and the error below is measured against it. The proposition, on the
  initially enlarged Levy basis with F_0 independent of the driver, assumes JointBorel (§2.3
  measurability), Assumption22, Assumption23, rank G = min(m,n) (Assumption 2.4) and Assumption25,
  and concludes existence of (X,Y,Z,U) with ContinuousSolution (the solution in S) and uniqueness:
  X, Y indistinguishable on [0,T], Z and U differences of zero energy. The closing clause is the use
  made of Theta (Definition 6.1), not a further assertion. The earlier reading quoted the
  hypotheses; verdict unchanged. Representation choices kept: S through the companion weak-solution
  notion plus sup_t E|.|^2 bounds; uniqueness modulo the identifications of S; n, m, d >= 1 and T >
  0 explicit. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec6_continuous_wellposed ed839d34f480cba13c2db498323fe325 by=claude-auditor source=B:sec:contres@e2e6c7ebc67d3270d03b857f609a012ea9e243310d156a4765ba13e3cbd351af -->

* `APosteriori.PaperSpec.sec8_Mmode` (`B:sec8:Mmode`). B:sec8:Mmode (body.tex 1218-1222) now pins
  all three sentences: the affine exact solution has a centred Y-increment in the span of Delta W_i
  and Delta N~_i, so M^pi = 0; perturbing only that channel gives D_pi = E_pi = E|M^_N|^2; hence
  effectivity 1 for every benchmark with an affine exact solution and no reliability constant below
  1. This unit is the second sentence and the effectivity. The proposition, for any coefficients C,
  any exact discrete solution Theta^pi with M^pi = 0 a.s., and any candidate with the states and
  integrands of Theta^pi and an admissible M, gives D_pi = E_pi = sum_c E|M_{c,N}|^2 (estimator
  initial datum the exact X_0). Hypothesising M^pi = 0 rather than affinity is broader; it is met
  for the linear benchmark (sec8_affine_M_zero) and the full-tuple-law variant (its reference
  statement includes M = 0), the affine benchmarks. Sentences one and three are sibling clauses.
  Verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_Mmode ed839d34f480cba1896e80480260aabd by=claude-auditor source=B:sec8:Mmode@7b8a71dc8133785f2d4c56b52bcaa053ef86f229518334cd67bf627dab7ad848 -->

* `APosteriori.PaperSpec.sec8_affine_M_zero` (`B:sec8:Mmode`). B:sec8:Mmode (body.tex 1218-1222)
  now pins all three sentences; this unit is the first: since Y^pi_{i+1} = P_{i+1} X^pi_{i+1} +
  p_{i+1} with deterministic P_{i+1}, p_{i+1} (the Riccati relation of the exact discrete reference
  of the linear benchmark, lines 1198-1216), the centred one-step increment of Y^pi lies in the span
  of Delta W_i and Delta N~_i, so the Kunita-Watanabe remainder vanishes and M^pi = 0. The
  proposition, on the enlarged basis for n, m >= 1, T > 0, every N, and the benchmark coefficients
  benchCoeffs at any G, abar, cbar, Gbar, beta_1, beta_2 >= 0, sigma_0, h_0, states that every exact
  discrete solution (IsScheme and Follows) has M^pi_k = 0 a.s. at every node and coordinate. The
  affine relation is the reason, not a hypothesis: the statement is about the exact solution itself,
  as required. The other two sentences are sibling clauses. Verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_affine_M_zero ed839d34f480cba1020b95e2a594d96d by=claude-auditor source=B:sec8:Mmode@7b8a71dc8133785f2d4c56b52bcaa053ef86f229518334cd67bf627dab7ad848 -->

* `APosteriori.PaperSpec.sec8_benchmark_pinv` (`B:sec8:linear-benchmark`).
  B:sec8:linear-benchmark (body.tex 1171-1185, new to this reading) defines the benchmark (drift
  abar G^+G E X - beta_1 G* Y, and the other coefficients, T = 1, a single mark) and at 1180 states:
  G^+ is the Moore-Penrose pseudoinverse, so G^+G is the orthogonal projector onto (ker G)^perp. The
  proposition gives, for every real m x n matrix G, existence and uniqueness of an n x m matrix H
  satisfying the four Penrose equations, and for every such H that x -> HGx on Euclidean R^n equals
  kerPerpProj G, the orthogonal (star) projection onto the orthogonal complement of ker G.
  Uniqueness is stated, so G^+ is the Moore-Penrose inverse, not a chosen definition. All G contains
  the benchmark's full-rank G. It also identifies the kerPerpProj G of the benchmark coefficients
  with the printed G^+G. The new passage asks nothing beyond the earlier reading of 1180-1181;
  verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_pinv ed839d34f480cba1336ed9d1fdd27e20 by=claude-auditor source=B:sec8:linear-benchmark@76fef5c1b5d8b46d18700f67b9c14aaac995133bd10f40fdc2aa9a675b68b3d2 -->

* `APosteriori.PaperSpec.sec8_benchmark_projector` (`B:sec8:linear-benchmark`).
  B:sec8:linear-benchmark (body.tex 1171-1185, new to this reading): the mean-field terms are abar
  G^+G E X (drift), cbar G E X (generator) and Gbar G E X (terminal datum); G^+G is the orthogonal
  projector onto (ker G)^perp, and every mean-field coupling factors through G (1180-1181). The
  proposition, for every real G with P = kerPerpProj G (equal to G^+G by sec8_benchmark_pinv), gives
  P o P = P, P* = P, |Px| <= |x| and G(Px) = Gx for every x, and Gx = Gy implies Px = Py. The last
  conjunct makes abar G^+G E X a function of G E X; the generator and terminal terms are functions
  of G E X by their form. Idempotence, self-adjointness and the norm bound are properties of the
  printed orthogonal projector (the bound is the one Appendix D uses). The new passage contains what
  the earlier reading of 1172-1185 covered; verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_projector ed839d34f480cba1409da2bd48e8ef05 by=claude-auditor source=B:sec8:linear-benchmark@76fef5c1b5d8b46d18700f67b9c14aaac995133bd10f40fdc2aa9a675b68b3d2 -->

* `APosteriori.PaperSpec.sec8_contmark_basis` (`B:sec9:offprofile`, `B:ssec:contmark`,
  `B:ssec:matched`, `B:tab:jumpladder`). Four passages. B:ssec:contmark (body.tex 1358-1386, now the
  whole section, earlier pinned at its label): U-fields in the orthonormal cosine basis of
  L^2([0,1],de), perturbation along a basis direction orthogonal to chi = 1 + (sqrt2/2)cos(pi e),
  leaving the component along the exact profile intact. B:ssec:matched (1975-2016, whole section):
  U_perp = phi_2 = sqrt2 cos(2 pi e), orthogonal to chi in L^2(nu). B:sec9:offprofile (1940, new)
  and B:tab:jumpladder (1956-1958, new): every structure but the single mark admits an off-profile
  perturbation. For every Lambda > 0, nu = Lambda de on [0,1], the proposition gives cosBasis j (1,
  then sqrt2 cos(j pi e)) in L^2(nu) with Gram Lambda delta_jk for all j, k (orthonormal at Lambda =
  1), chi = phi_0 + phi_1/2, and phi_j orthogonal to chi for j >= 2: nonzero directions orthogonal
  to the profile, which is the continuous-mark case of the new passages. Verdict unchanged. Verdict:
  faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_contmark_basis ed839d34f480cba1af87957220dcc8ea by=claude-auditor source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:ssec:contmark@b03b713b78a73eadf019ab7f7f5a7c2df86867dc351e118e912b6b13b56e47fb source=B:ssec:matched@10900e84a29900c35b38f8c21620f7aae82c3eb93bc6677dfef95efb9a24ec79 source=B:tab:jumpladder@d9945be15debd2b72d3e12f0214874d20a0064ddcf2c23a28d152264433bd71c -->

* `APosteriori.PaperSpec.sec8_contmark_isometry` (`B:ssec:contmark`). B:ssec:contmark (body.tex
  1358-1386) now pins the whole section instead of its label: E = [0,1], nu = Lambda de, the
  mark-dependent jump coefficient, the reference, the cosine representation and off-profile
  perturbations, closing (1382-1386) with: the contribution of an off-profile error to E_pi is
  determined by the compensated-Poisson isometry E[(int g dN~_i)^2] = tau ||g||^2_{L^2(nu)}. The
  proposition gives, for every sigma-finite nu on R, every Levy driver with intensity nu, T >= 0, N,
  every step i and every g in L^2(nu), that the genuine compensated integral of g over (i tau, (i+1)
  tau] has second moment (T/N) int g^2 dnu. It is broader than the printed setting, which is the
  instance nu = Lambda Lebesgue restricted to [0,1] with g an off-profile cosine direction. The rest
  of the section is carried by sibling clauses. The added text changes nothing; verdict unchanged.
  Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_isometry ed839d34f480cba1189dcb86f1865530 by=claude-auditor source=B:ssec:contmark@b03b713b78a73eadf019ab7f7f5a7c2df86867dc351e118e912b6b13b56e47fb -->

* `APosteriori.PaperSpec.sec8_contmark_reference` (`B:ssec:contmark`). B:ssec:contmark (body.tex
  1358-1386) now pins the whole section. Lines 1358-1375: E = [0,1], nu = Lambda de, h(e) = h_0
  chi(e) - beta_1 U(e), chi = 1 + (sqrt2/2) cos(pi e); the affine coefficient A_i satisfies the
  Riccati recursion of §8.1.1, and the exact jump integrand is U_i(e) = A_{i+1} h_0 chi(e)/(1 +
  beta_1 A_{i+1}). The proposition takes any sigma-finite nu on R (Lambda de on [0,1] an instance),
  the linear benchmark at n = m = 1, G = 1, beta_1, beta_2 >= 0, any abar, cbar, Gbar, sigma_0; the
  jump profile equal to h chi nu-a.e., A_N = 1 and A_i = (A_{i+1} + tau beta_2)/(1 + tau beta_1
  A_{i+1}) (§8.1.1 at G = 1); for every exact discrete solution it gives Y_k = A_k X_k + p_k a.s.
  with p_k constant, and the printed U_i(e) a.s., nu-a.e., at every step. Other sentences are
  sibling clauses. Verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_reference ed839d34f480cba130659932d1d8ff66 by=claude-auditor source=B:ssec:contmark@b03b713b78a73eadf019ab7f7f5a7c2df86867dc351e118e912b6b13b56e47fb -->

* `APosteriori.PaperSpec.sec8_contmark_single_mark` (`B:sec9:offprofile`, `B:ssec:contmark`,
  `B:tab:jumpladder`). Three passages. B:ssec:contmark (body.tex 1358-1386, now the whole section):
  the benchmarks above carry a single jump mark, so U_i has one degree of freedom per step (1358),
  and an off-profile error cannot arise in a single-mark model (1380-1382). B:sec9:offprofile (1940,
  new): every case except the single-mark benchmark admits an off-profile perturbation.
  B:tab:jumpladder (1956-1958, new): a perturbation orthogonal to the driving profile exists only
  where the integrand has more than one degree of freedom. The proposition, for every measurable
  mark space, mark e_0, finite mass c and nonzero profile chi in L^2(c delta_{e_0}), gives that
  every element of L^2(nu) is a multiple of chi (one degree of freedom) and every delta orthogonal
  to chi is zero (no off-profile perturbation): the single-mark exception of all three passages. The
  other structures are sibling clauses. Representation choices kept: Mathlib L^2 classes; scalar
  integrands; deterministic, applied omega-wise; c = 0 vacuous. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_single_mark ed839d34f480cba15917f3d8c4804e68 by=claude-auditor source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:ssec:contmark@b03b713b78a73eadf019ab7f7f5a7c2df86867dc351e118e912b6b13b56e47fb source=B:tab:jumpladder@d9945be15debd2b72d3e12f0214874d20a0064ddcf2c23a28d152264433bd71c -->

* `APosteriori.PaperSpec.sec8_fine_reference` (`B:sec8:fine-reference`,
  `B:sec9:fine-reference-error`). B:sec8:fine-reference (body.tex 1256-1260): the continuous
  solution is approximated by a fine Euler tuple, and on this affine benchmark that reference is
  itself an O(tau_fine) approximation of it. B:sec9:fine-reference-error (1866-1868, new): the fine
  reference is an Euler tuple with its own continuous-time error of order tau_fine = T/N_fine. The
  proposition, for the benchmark coefficients at every admissible parameter set (G full rank, beta_1
  > 0, beta_2 >= 0 and > 0 if m > n, cbar, Gbar >= 0, the determinant condition), any sigma-finite
  nu and h_0 in L^2(nu), any T > 0, F_0-measurable L^2 datum and continuous solution in S, gives
  tau_0 > 0 and finite K with D_c of every exact discrete solution at most K T/N for T/N < tau_0:
  the continuous error of order tau. It is broader than the printed protocol instance (single mark,
  T = 1, reported parameters), which meets its hypotheses. Verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_fine_reference ed839d34f480cba11123e6e44054e0c0 by=claude-auditor source=B:sec8:fine-reference@1f96554f3922e23a811e3a7bb3c942f764dd0396dbb97b87a973e83a2e5c8cbe source=B:sec9:fine-reference-error@baf20605c4b96c5454999be886a82bb051d527a510510a23848a74db982e029b -->

* `APosteriori.PaperSpec.sec8_fulllaw_reference` (`B:ssec:fulllaw-setup`). B:ssec:fulllaw-setup
  (body.tex 1283-1312) now pins the whole section: the scalar variant with drift m_t - beta_1 Y, m_t
  = lambda_X E X + lambda_Y E Y + lambda_Z E Z + lambda_U E int U dnu; its exact discrete solution
  is affine, Y_i = A_i X_i + C_i (scalar Riccati A_i, deterministic feedbacks), with (xbar_i, C_i)
  solving the displayed recursion from xbar_0 = E X_0, C_N = 0. For any finite nu, h_0 in L^2(nu),
  beta_1, beta_2 >= 0, lambdas, sigma_0, and every exact discrete solution of these coefficients
  (correctedFullTupleCoeffs), the proposition gives C with C_N = 0, Y_k = A_k X_k + C_k a.s., Z_i =
  kappa sigma_0, U_i = kappa h_0, M = 0, and the printed recursions with xbar_k = E X_k; its term
  lambda_U kappa int h_0 dnu is lambda_U nu(E) U_i at a single mark. Assumption 2.5 there is a
  sibling clause; verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_fulllaw_reference ed839d34f480cba1c05ee7d770370ab6 by=claude-auditor source=B:ssec:fulllaw-setup@9053bc57a78182b6596e615f1105544ab7bce78cd96dd74fdb254a1cadb84ad8 -->

* `APosteriori.PaperSpec.sec8_infmark_completion` (`B:sec9:second-moments`, `B:ssec:infmark`).
  Two passages. B:ssec:infmark (body.tex 1390-1447, whole section): each cell carries the small
  jumps through a Gaussian increment of covariance tau Sigma(eta), independent across cells and of
  Delta W; for integrands in V_J the completed increments satisfy the identities of Definition 3.3
  for the full measure, for every eta. B:sec9:second-moments (1949-1953): the covariance-completed
  cutoff increments have the required second moments. For tau, Lambda > 0, 0 < eta < 1, the
  proposition takes large-jump increments L with the cut-off conditional moments (Gram on (eta,
  infinity)), W uncorrelated with L, and G ~ N(0, tau Sigma(eta)) independent of the node
  sigma-algebra, L and W; for m-measurable square-integrable V_4 coefficients it gives conditional
  mean zero, orthogonality to W and covariance tau int a b dnu for the full nu. Broader than printed
  (L any such vector); the printed claim is the instance with the cut-off compensated Poisson
  increments. Verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completion ed839d34f480cba143e3bfa58cbda809 by=claude-auditor source=B:sec9:second-moments@03e574d5aca16ffe19cd65705600c7b82f199663acaa231531aa10e0dcf04099 source=B:ssec:infmark@c644f066730889e89cd7b066c17f6b5464e356407d5c3c6dbf058a78e3c86c74 -->

* `APosteriori.PaperSpec.sec8_infmark_cov` (`B:ssec:infmark`). B:ssec:infmark (body.tex
  1390-1447) now pins the whole section: nu = Lambda e^{-2} de on (0,1], the weighted features q_j =
  e phi_j with Gram Lambda I, the exact integrand in V_J, the cutoff eta, and at 1425-1426: the
  small-jump channel (0, eta] contributes the closed-form covariance Sigma(eta) = O(eta) on V_J. The
  proposition gives, for every Lambda > 0, every eta in [0,1] and all indices j, k, |int_{(0,eta]}
  q_j q_k d nu| <= 2 Lambda eta, nu = Lambda e^{-2} de on (0,1]: the entries of Sigma(eta), the
  small-jump restriction of the L^2(nu) Gram, are bounded by an explicit multiple of eta, uniformly
  in j, k, which is stronger than the asymptotic O(eta) on V_4. The integrand is nu-integrable on
  (0, eta], so the bound is not on a default value. The rest of the section is carried by sibling
  clauses. Verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_cov ed839d34f480cba1ac0dfbf04182a931 by=claude-auditor source=B:ssec:infmark@c644f066730889e89cd7b066c17f6b5464e356407d5c3c6dbf058a78e3c86c74 -->

* `APosteriori.PaperSpec.sec8_infmark_gram` (`B:rem:benchreg-inf`, `B:sec9:offprofile`,
  `B:ssec:infmark`, `B:tab:jumpladder`). B:ssec:infmark (body.tex 1390-1447, the pin now covering
  the whole subsection) requires at lines 1400-1405 that q_j(e) = e phi_j(e), phi_j the §8.1.4
  cosine basis, have Gram Lambda I in L^2(nu), nu = Lambda e^-2 de on (0,1]. The proposition states,
  for every Lambda > 0 and all j, k, that q_j is in L^2(nu) and that the integral of q_j q_k against
  nu is Lambda if j = k and 0 otherwise, with nu the density Lambda/e^2 on Ioc 0 1 and phi_0 = 1,
  phi_j = sqrt 2 cos(j pi e); printed Lambda = 1 and J = 4 are instances. The newly attached
  passages (body.tex 1940; Table 7 caption, 1956-1958) and Remark D.1 use only this orthogonality
  and norm identity (q_2, q_3 orthogonal to the profile; ||h||^2 = Lambda times a coefficient norm).
  The widened pin adds other clauses' text, no new requirement here. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_infmark_gram ed839d34f480cba1d2c252fa3d006ef8 by=claude-auditor source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:ssec:infmark@c644f066730889e89cd7b066c17f6b5464e356407d5c3c6dbf058a78e3c86c74 source=B:tab:jumpladder@d9945be15debd2b72d3e12f0214874d20a0064ddcf2c23a28d152264433bd71c -->

* `APosteriori.PaperSpec.sec8_infmark_integrand` (`B:rem:benchreg-inf`, `B:rem:finiteinf`,
  `B:sec9:offprofile`, `B:ssec:infmark`, `B:tab:jumpladder`). B:ssec:infmark lines 1409-1416
  require, for chi_inf(e) = e chi(e) on nu = Lambda e^-2 de over (0,1], the same affine decoupling
  and the exact integrand U_i = A_{i+1} h_0 chi_inf / (1 + beta_1 A_{i+1}) in V_4. The proposition
  takes the Levy-driven scheme with intensity nuInf Lambda (full measure, no cutoff), the benchmark
  at G = 1 with jump floor h chi_inf, the printed Riccati A, and concludes Y_k = A_k X_k + p_k and,
  a.s. and nu-a.e., U_i = kappa_i h chi_inf = kappa_i h q_0 + (kappa_i h / 2) q_1, so U_i lies in
  V_J for every J >= 2. The pin of B:ssec:infmark now spans 1390-1447 (the earlier reading covered
  1388-1416); the added lines belong to other clauses. The new passages (body.tex 1940; Table 7
  caption) need only that U_i lies along q_0 + q_1/2, which is stated. Remarks 6.10 and D.1 are
  unchanged. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_infmark_integrand ed839d34f480cba19c3fef537c158028 by=claude-auditor source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:ssec:infmark@c644f066730889e89cd7b066c17f6b5464e356407d5c3c6dbf058a78e3c86c74 source=B:tab:jumpladder@d9945be15debd2b72d3e12f0214874d20a0064ddcf2c23a28d152264433bd71c -->

* `APosteriori.PaperSpec.sec8_infmark_measure` (`B:rem:benchreg-inf`, `B:rem:finiteinf`,
  `B:ssec:infmark`). B:ssec:infmark lines 1390-1402 require, for nu = Lambda e^-2 de on E = (0,1]
  with Lambda = 1 printed: nu(E) = infinity, the first moment infinite, the second moment Lambda,
  rho^2 nu = Lambda de and multiplication by rho(e) = e an isometry L^2(rho^2 nu) -> L^2(nu). The
  proposition states, for every Lambda > 0, nuInf Lambda univ = top, the first moment as a lintegral
  equal to top, the second as a lintegral equal to Lambda, the measure identity, and the
  squared-norm identity for every measurable real f. Representation choices: E as R with nu carried
  by Ioc 0 1, the isometry as a lintegral identity on measurable functions, and general Lambda > 0
  (printed Lambda = 1 the instance). The pin now covers all of 1390-1447 where the earlier reading
  took 1389-1404; the added lines are other clauses. Remarks 6.10 and D.1 are unchanged. Verdict:
  faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_infmark_measure ed839d34f480cba115afe80e79db79c7 by=claude-auditor source=B:rem:benchreg-inf@6450479f8aff88f3875f21b435b5ec4319ace8a98d2af1febb17358b2aa0484d source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:ssec:infmark@c644f066730889e89cd7b066c17f6b5464e356407d5c3c6dbf058a78e3c86c74 -->

* `APosteriori.PaperSpec.sec8_infmark_offprofile` (`B:ssec:infmark`). B:ssec:infmark lines
  1439-1445 require that discarding the sub-eta marks charges mark-shape errors at the truncated
  Gram Lambda I - Sigma(eta), inflating the off-profile ratio over matched scoring by exactly
  Lambda/(Lambda - Sigma(eta)_22) = 1 + O(eta). For delta U_i = a_i q_j the proposition gives the
  full-measure charge Lambda S and the truncated charge (Lambda - Sigma(eta)_jj) S, positivity of
  the denominator, the factor relating the two ratios against one estimator value, and 1 <= factor
  <= 1 + 4 eta for eta <= 1/4. Representation choices, as recorded earlier: matched scoring as the
  truncated charge against the same estimator value, Sigma(eta)_22 generalised to every index j, and
  O(eta) made explicit. The manuscript text of lines 1388-1447 is unchanged since the earlier
  reading of the whole subsection; only the pin changed, from the label line to lines 1390-1447, so
  the verdict stands. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_offprofile ed839d34f480cba18149ce8ff25ae911 by=claude-auditor source=B:ssec:infmark@c644f066730889e89cd7b066c17f6b5464e356407d5c3c6dbf058a78e3c86c74 -->

* `APosteriori.PaperSpec.sec8_infmark_rate` (`B:macros:infmark`, `B:ssec:infmark`).
  B:ssec:infmark lines 1418-1423 require that, with cutoff eta and nu = Lambda e^-2 de on (0,1], the
  explicitly simulated marks e > eta number on average Lambda(eta^-1 - 1) per unit time per path,
  which is \infRateVal at eta = \infEpsVal, Lambda = \infLambdaVal. B:macros:infmark, newly
  attached, fixes these macros as 1, 10^-3 and 999. The proposition states, for Lambda > 0 and 0 <
  eta <= 1, the integral identity, the mass nu((eta, inf)) = Lambda(eta^-1 - 1), and the expected
  count (t - s) Lambda(eta^-1 - 1) on (s, t] x (eta, inf) for every Poisson random measure of
  intensity dt x nu; and at Lambda = 1, eta = 1/1000 the integral, the formula and the mass equal
  999, matching the macro values. The pin of B:ssec:infmark moved to lines 1390-1447 with the text
  unchanged since the earlier reading; the verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_rate ed839d34f480cba1c0f641df8a27a628 by=claude-auditor source=B:macros:infmark@853a2760c854ca31f3c8580525e4032ee095f201e16ffe0b23f0a965fb147f89 source=B:ssec:infmark@c644f066730889e89cd7b066c17f6b5464e356407d5c3c6dbf058a78e3c86c74 -->

* `APosteriori.PaperSpec.sec8_infmark_truncated_scoring` (`B:ssec:infmark`). B:ssec:infmark lines
  1439-1445 require that discarding the sub-eta marks charges mark-shape errors at the truncated
  Gram Lambda I - Sigma(eta), so that the full-measure Dpi against its Epi has an off-profile ratio
  inflated over matched scoring by exactly Lambda/(Lambda - Sigma(eta)_22). The proposition takes
  matched grid drivers over L^2(nu) and truncated ones over L^2(nu restricted to (eta, inf)), exact
  benchmark solutions over each, and the perturbation U_i + a_i v with v = sum_k w_k q_k; it
  concludes Dpi = Lambda |w|^2 S, the Definition 3.9 estimators (1 + beta_1^2) Lambda |w|^2 S and (1
  + beta_1^2) w^T(Lambda I - Sigma(eta)) w S, and for w = e_j the exact factor. Representation
  choices as recorded earlier: abstract increment families, truncation as the benchmark over nu_eta
  scored on its drivers, general Lambda, eta, j. The text of 1388-1447 is unchanged; only the pin
  widened from the label line. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_truncated_scoring ed839d34f480cba19b9cdb485bc867a0 by=claude-auditor source=B:ssec:infmark@c644f066730889e89cd7b066c17f6b5464e356407d5c3c6dbf058a78e3c86c74 -->

* `APosteriori.PaperSpec.sec8_inventory_continuous` (`B:ssec:lqinv`). B:ssec:lqinv lines
  1694-1698 require that the exact solution of the Hamiltonian system (1682-1688) is affine, Y = P(X
  - m) + Pi m, Z = P sigma_0, U = P h_0, with (P, Pi) solving two scalar Riccati equations. Over
  inventoryCoeffs, which encode that system, the proposition states that P' = 2 kappa P + P^2/R - Q,
  P(T) = Q_T and Pi' = 2(kappa + abar) Pi + Pi^2/R - Qbar, Pi(T) = Qbar_T have solutions on [0, T],
  and that every solution in the companion paper's class has the printed Y for all t a.s. and the
  printed Z, U for a.e. t. I rederived both Riccati equations from the ansatz. The pin widened from
  the label line to lines 1663-1714, with the text unchanged since the earlier reading (shifted one
  line); the added sentences are other clauses. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_continuous ed839d34f480cba194ff56fedfea1066 by=claude-auditor source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.sec8_inventory_continuous_wellposed` (`B:ssec:lqinv`). B:ssec:lqinv
  lines 1694-1698 speak of "the exact solution" of the Hamiltonian system of lines 1682-1688,
  presupposing that the continuous inventory system has exactly one solution for each initial datum;
  lines 1713-1714 defer the verification of Assumptions 2.2-2.5 to Appendix D.2. The proposition,
  with d >= 1, n >= 1, T > 0 and R, Q, Qbar, Q_T, Qbar_T > 0, gives for every square-integrable
  G_0-measurable initial datum a solution of inventoryCoeffs in the companion paper's
  square-integrable class, and uniqueness: X and Y indistinguishable on [0, T], Z and U equal in
  energy. The dimensions n and d and the sigma-finite nu are general, the printed scalar single-mark
  model an instance. The pin widened from the label line to lines 1663-1714 and the text is
  unchanged since the earlier reading, so the verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_continuous_wellposed ed839d34f480cba1988c279e015af7e3 by=claude-auditor source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.sec8_inventory_hamiltonian` (`B:ssec:lqinv`). B:ssec:lqinv lines
  1679-1681 require that the mean-field Pontryagin principle gives the optimal feedback u* = -R^-1 Y
  with the adjoint normalised as p = 2Y; the clause read here is its pointwise core, that the
  control part R u^2 + p u of the Hamiltonian for the objective of lines 1673-1677 is uniquely
  minimised at u* = -y/R. The proposition states, for every R > 0 and every real y and u, the exact
  gap R u^2 + 2yu - (value at -y/R) = R(u + y/R)^2, and that the value at u is at most the value at
  -y/R exactly when u = -y/R: minimiser and uniqueness, with p = 2y. R > 0 is the only hypothesis
  needed. The pin widened from the label line to lines 1663-1714, with the text unchanged since the
  earlier reading; the added sentences are other clauses. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_hamiltonian ed839d34f480cba144a73b67f846b44f by=claude-auditor source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.sec8_inventory_jump_nonzero` (`B:ssec:lqinv`). B:ssec:lqinv lines
  1667-1668 require that the jump integrand is nonzero at every interior node; by lines 1708-1710 it
  is U_i = P_{i+1} h_0. The proposition states, for every exact discrete solution of inventoryCoeffs
  and every i < N, that U_i is a.s. nonzero and its energy sum_c E||U_{c,i}||^2 is positive, given
  R, Q_T > 0, Q, Qbar, Qbar_T >= 0, h_0 nonzero, 1 + kappa tau > 0 and kappa tau < 1 (or <= 1 with Q
  > 0). Representation choices as recorded earlier: n, d, nu general, and the unprinted grid
  condition, which the claim needs (at kappa tau = 2, Q_T = 1, tau Q = 1 one gets P_{N-1} = 0); the
  canonical parameters are not printed, so it removes no printed case. The pin widened from the
  label line to 1663-1714 with the text unchanged since the earlier reading. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_jump_nonzero ed839d34f480cba15665970f17cc2ce4 by=claude-auditor source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.sec8_inventory_optimality` (`B:ssec:lqinv`). B:ssec:lqinv lines
  1665-1666 and 1679-1691 require that the optimality system of the objective of lines 1673-1677 is
  the displayed Hamiltonian system, that the mean-field Pontryagin principle gives the optimal
  feedback u* = -R^-1 Y, and that -abar E[Y] is the mean-field adjoint of -abar m. The proposition
  takes any continuous solution of inventoryCoeffs (driver containing -abar E[Y]) with R, Q, Qbar,
  Q_T, Qbar_T > 0, and every admissible perturbation (du, dx) solving the variation equation, and
  concludes J(u* + du) - J(u*) = J(dx, du) and J(u*) <= J(u* + du) for the printed J. Representation
  choices as recorded earlier: the principle in verification form, controls parametrised as u* + du,
  a jump profile in L^2(nu), the adjoint role encoded by the term's presence. The pin widened from
  the label line to 1663-1714 with the text unchanged; the declaration moved files with identical
  text. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_optimality ed839d34f480cba143fa3354f7e4f605 by=claude-auditor source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.sec8_inventory_reference` (`B:ssec:lqinv`). B:ssec:lqinv lines 1665-1667
  and 1702-1710 require an exact discrete reference: the backward recursions for P_i and Pi_i, the
  forward mean m_{i+1} = m_i(1 - tau(kappa + abar + Pi_i/R)) from m_0 = E X_0, Y_i = P_i(X_i - m_i)
  + Pi_i m_i, Z_i = P_{i+1} sigma_0, U_i = P_{i+1} h_0. Given P, Pi, m satisfying the printed
  recursions, the proposition concludes for every exact discrete solution of inventoryCoeffs:
  positive denominators, E X_k = m_k, the printed Y_k a.s., Z_i and nu-a.e. U_i, and M = 0.
  Representation choices as recorded earlier: n, d, nu and h_0 in L^2(nu) general, costs nonnegative
  with R > 0, and the unprinted grid condition 1 + kappa tau > 0, 1 + (kappa + abar) tau > 0 that
  makes the recursions well defined. The pin widened from the label line to 1663-1714 with the text
  unchanged since the earlier reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_reference ed839d34f480cba1feefa9adc7135751 by=claude-auditor source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.sec8_inventory_wellposed` (`B:ssec:lqinv`). B:ssec:lqinv lines 1665-1667
  and 1702-1710 present "the exact discrete reference" of the scheme for the inventory system,
  presupposing that the scheme has exactly one exact discrete solution for each initial datum. The
  proposition gives, for every square-integrable initial datum measurable for the enlarged
  filtration at time 0, an exact discrete solution of inventoryCoeffs started at it, and that every
  exact solution started a.s. at it agrees a.s. in X, Y, the integrands and M. That this unique
  solution has the printed form is sec8_inventory_reference, applied to it. Representation choices
  as recorded earlier: n, d, nu, h_0 general, costs nonnegative with R > 0, and the unprinted grid
  condition 1 + kappa tau > 0, 1 + (kappa + abar) tau > 0. The pin widened from the label line to
  1663-1714 with the text unchanged since the earlier reading. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_wellposed ed839d34f480cba1f6575acf77700cb1 by=claude-auditor source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.sec8_lsmc_identities` (`B:sec8:lsmc-identities`). B:sec8:lsmc-identities
  (body.tex 1645-1654) requires the identities Y_i = E_i[Y_{i+1}] + f_i tau and Z_i = tau^-1
  E_i[Y_{i+1} DW_i], obtained from Definition 3.3 and the discrete backward equation, and the U
  formula, which is the single-mark clause sec8_lsmc_single_mark. For every exact discrete solution
  (IsScheme, Follows) of any coefficients over any sigma-finite nu, the proposition states at every
  interior node and backward coordinate, a.s., Y_i = E_i[Y_{i+1}] + tau f(t_i, Theta_i, Law
  Theta_i), Z_ij = tau^-1 E_i[Y_{i+1} DW_i^j] for every j, and the weak jump identity E_i[Y_{i+1}
  int a dN~_i] = tau int U_i a dnu for every square-integrable t_i-measurable random profile a.
  Earlier the pin was the single line 1653 while the reading covered the whole passage; the pin is
  now lines 1645-1654, whose text is unchanged since that reading (shifted one line), so the verdict
  stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_lsmc_identities ed839d34f480cba1b2b7783763c4e62e by=claude-auditor source=B:sec8:lsmc-identities@5493fb26f60a30cb318f191ea52b86f0d4db5ab834d929acb2d2e6766167dd4b -->

* `APosteriori.PaperSpec.sec8_lsmc_single_mark` (`B:sec8:lsmc-identities`).
  B:sec8:lsmc-identities (body.tex 1645-1654) requires, in the scalar single-mark benchmark, U_i =
  (tau nu(E))^-1 E_i[Y_{i+1} DN~_i], by the Riesz representation of Lemma 3.4 (lines 1651,
  1653-1654). The proposition takes nu = lam delta_{e_0} with lam > 0 and any tuple solving the
  Euler scheme, with its admissible martingale, and states at every interior node and backward
  coordinate, a.s. and nu-a.e., U_i = (tau nu(univ))^-1 E_i[Y_{i+1} (N((t_i, t_{i+1}] x E) - tau
  nu(univ))], the compensated count of the cell. Any n, m and coefficient values are allowed, the
  printed scalar benchmark an instance; nu-a.e. on one atom means at e_0. Earlier the pin was the
  single line 1653 while the reading covered the whole passage; the pin is now 1645-1654 with the
  text unchanged since that reading, so the verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_lsmc_single_mark ed839d34f480cba1f69f8fb6cab73258 by=claude-auditor source=B:sec8:lsmc-identities@5493fb26f60a30cb318f191ea52b86f0d4db5ab834d929acb2d2e6766167dd4b -->

* `APosteriori.PaperSpec.sec8_nig_asymptotic` (`B:fig:jumpenergy`, `B:ssec:nigmark`).
  B:ssec:nigmark lines 1461-1463 require K_1(z) ~ z^-1 at the origin and hence nu_0(de) ~
  (delta/pi)|e|^-2 de there. The Figure 11 caption (appendices.tex 1004-1008), newly attached,
  requires that the NIG density diverges at the origin and plots its small-|e| asymptote; its mass
  and energy statements are sec8_nig_moments. The proposition states z K_1(z) -> 1 as z -> 0+ and,
  for all alpha, delta > 0, e^2 nu_0-density -> delta/pi as e -> 0, e != 0; a positive limit of e^2
  times the density is the divergence like |e|^-2 and the asymptote. Representation choices as
  recorded earlier: K_1 by its integral representation over t > 0 (correct for z > 0, the only
  arguments used), ~ as ratio limits, density 0 at the excluded origin. The nigmark pin widened from
  the label line to 1451-1498, text unchanged since the earlier reading. Verdict: faithful with
  representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_nig_asymptotic ed839d34f480cba1c1550c9966b42813 by=claude-auditor source=B:fig:jumpenergy@4e0385df47ee250359a2d2d9165da9d2fb8c0292a329523f1d7f2c235be45ab9 source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_nig_cutoff` (`B:ssec:nigmark`). B:ssec:nigmark lines 1471-1475
  require that, since the first absolute moment of nu_0 is infinite, the single-type jump integral
  is the L^2 limit of the compensated integrals over {|e| > eta}, which exists as e lies in
  L^2(nu_0), and that symmetry makes the integral of e over {|e| > eta} vanish for every eta, so
  each truncated integral is already centred. For all alpha, delta > 0 the proposition states that,
  for every eta > 0, e is nu_0-integrable on {|e| > eta} with integral 0, and that the small-jump
  energy, the lintegral of e^2 over {|e| <= eta}, tends to 0 as eta -> 0+; by the isometry this is
  the L^2 convergence of the cutoffs, which sec8_nig_process states for the process itself. nu_0
  uses the genuine K_1. The pin widened from the label line to 1451-1498, text unchanged since the
  earlier reading. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_cutoff ed839d34f480cba1975abf47224aadbf by=claude-auditor source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_nig_exponent` (`B:ssec:nigmark`). B:ssec:nigmark lines 1475-1480
  require that symmetry removes the odd part of the Levy exponent, leaving the integral of (cos(ue)
  - 1) against nu_0 equal to delta(alpha - sqrt(alpha^2 + u^2)), the characteristic exponent of the
  symmetric NIG law, with no finite first moment available (line 1471). For all real u and alpha,
  delta > 0 the proposition states that cos(ue) - 1 is nu_0-integrable, so the Bochner integral is
  genuine, and that its integral equals delta(alpha - sqrt(alpha^2 + u^2)); no first-moment
  hypothesis is assumed. nu_0 is the NIG measure built from K_1 through its integral representation,
  and the printed normalisation delta = alpha is an instance. The pin of B:ssec:nigmark widened from
  the label line to lines 1451-1498 with the text unchanged since the earlier reading; the added
  lines are other clauses, so the verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_exponent ed839d34f480cba13b79c53a0e4afed1 by=claude-auditor source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_nig_independent_types` (`B:ssec:nigmark`). B:ssec:nigmark lines
  1480-1484 require that, because the mark types are disjoint, their Levy exponents add and their
  cell increments are independent, each with the NIG(alpha, 0, 0, delta tau) law in its
  variance-mixture form sqrt(V) xi, the pairs independent across types. For all alpha, delta > 0,
  every J and every Poisson random measure of intensity dt x (count on Fin J x nu_0), the
  proposition states that nu is sigma-finite and that, on every cell (a, b] with 0 <= a < b, the
  compensated integrals of the type features q_j(k, e) = 1_{k=j} e are mutually independent and each
  has the law of sqrt(V) xi under IG(delta(b - a)) x N(0, 1). Mutual independence with these
  marginals is the product of the one-type laws. The pin widened from the label line to 1451-1498
  with the text unchanged since the earlier reading. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_independent_types ed839d34f480cba1c7b8e5fdf1e02641 by=claude-auditor source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_nig_mixture` (`B:ssec:nigmark`). B:ssec:nigmark lines 1481-1484
  require that each type's cell increment has the NIG(alpha, 0, 0, delta tau) law and, in its normal
  variance-mixture representation, is sqrt(V) xi with V inverse-Gaussian and xi standard normal,
  independent. For all alpha, delta, tau > 0 the proposition states that the inverse-Gaussian law
  with parameter a = delta tau (density a/sqrt(2 pi v^3) exp(a alpha - a^2/(2v) - alpha^2 v/2) on v
  > 0) is a probability measure, that its Laplace transform at u^2/2 is exp(delta tau(alpha -
  sqrt(alpha^2 + u^2))), and that under the product of this law with N(0, 1) the characteristic
  function of sqrt(v) x is that exponential, the NIG(alpha, 0, 0, delta tau) characteristic
  function; independence is carried by the product law. The pin widened from the label line to
  1451-1498 with the text unchanged since the earlier reading. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_mixture ed839d34f480cba181a9d7e0522a1942 by=claude-auditor source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_nig_moments` (`B:fig:jumpenergy`, `B:macros:nigmark`,
  `B:ssec:nigmark`). B:ssec:nigmark (body.tex 1451-1498) now pins the whole subsection; its moment
  display (1464-1467) requires, for nu_0 = (delta alpha/pi) K_1(alpha|e|)/|e| de on R\{0}: infinite
  mass, infinite first absolute moment, and second moment delta/alpha. The declaration states, for
  all alpha, delta > 0, sigma-finiteness, nu_0{0} = 0 with nu_0(R) = infinity (so nu_0(R\{0}) =
  infinity), the lintegral of |e| equal to infinity, and the lintegral of e^2 equal to delta/alpha,
  with K_1 by its integral representation. B:fig:jumpenergy (appendices.tex 1004-1008) asks infinite
  mass and finite quadratic energy; the density's divergence and asymptote belong to
  sec8_nig_asymptotic. B:macros:nigmark line 8 prints the type energy 1, the value delta/alpha at
  delta = alpha. The widened pin and the two new passages add no requirement the declaration lacks;
  the earlier faithful verdict stands. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_nig_moments ed839d34f480cba1cfcde84c8ae19b9e by=claude-auditor source=B:fig:jumpenergy@4e0385df47ee250359a2d2d9165da9d2fb8c0292a329523f1d7f2c235be45ab9 source=B:macros:nigmark@735e8e9b660b90ea0c4b94926619b9130389171c5429bd36096947235255f89b source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_nig_process` (`B:ssec:nigmark`). B:ssec:nigmark now pins the whole
  subsection (body.tex 1451-1498). For one type, lines 1471-1475 require the cell jump integral to
  be the L^2 limit, as eta -> 0, of the compensated integrals over {|e| > eta}, and lines 1480-1483
  its NIG(alpha, 0, 0, delta tau) law in the form sqrt(V) xi, V inverse-Gaussian, xi standard
  normal. The declaration, for alpha, delta > 0, every Poisson random measure with intensity nu_0
  and every cell 0 <= a < b, states that the compensated integral J of e is in L^2 with mean 0 and
  variance (b - a) delta/alpha, that the compensated cutoffs converge to J in L^2, and that J has
  the law of sqrt(V) xi under the inverse-Gaussian mixing law at delta(b - a) times N(0,1). Centring
  of the cutoffs is sec8_nig_cutoff, independence across types sec8_nig_independent_types. The
  widened pin adds no requirement; faithful stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_process ed839d34f480cba1588671d19cbde0cd by=claude-auditor source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_nig_profile` (`B:ssec:nigmark`). B:ssec:nigmark now pins the whole
  subsection (body.tex 1451-1498) instead of its label. The clause read here is the printed typewise
  profile chi_NIG(j, e) = a_j e with (a_1, a_2, a_3, a_4) = (1, 0.7, 0.4, 0)/sqrt(1.65) (line 1494)
  and "the fourth type has zero driving coefficient" (lines 1497-1498). The declaration takes
  exactly that vector on Fin 4, the decimals being exact real literals, and states that the sum of
  the squares of its entries is 1 (the Euclidean norm, not the sup norm; 1 + 0.49 + 0.16 = 1.65) and
  that the fourth entry is 0. It has no hypotheses. The rest of the widened passage (the measure,
  the moments, the cell law, the orthonormal q_j) is stated by the other clauses of the claim and
  adds nothing this arithmetic clause must carry; the earlier faithful verdict stands. Verdict:
  faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_profile ed839d34f480cba1781c836086231d35 by=claude-auditor source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_nig_types` (`B:macros:nigmark`, `B:sec9:offprofile`,
  `B:ssec:nigmark`, `B:tab:jumpladder`). B:ssec:nigmark (body.tex 1451-1498, widened from its label)
  requires nu(E) = infinity and total energy J (1468), orthonormal q_j(k, e) = 1{j = k} e under
  delta = alpha (1486-1490), and a fourth type of zero driving coefficient giving the off-profile
  direction (1494-1498); B:macros:nigmark prints J = 4 and type energy 1. The declaration states,
  for alpha > 0 and every J >= 1, infinite mass, energy J, orthonormality and the energy sum a_j^2
  of a_j e; and at J = 4 that q_4 is orthogonal to chi_NIG with the printed a. The new
  B:sec9:offprofile (1940) and B:tab:jumpladder (1956-1958) need, for NIG, a perturbation orthogonal
  to the profile: q_4, of norm 1 by orthonormality at J = 4. Representation choices kept: every J >=
  1 with J = 4 the instance, Fin J x R with 0-based index, K_1 by its integral. Verdict: faithful
  with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_nig_types ed839d34f480cba13c1fcce313e6bdd9 by=claude-auditor source=B:macros:nigmark@735e8e9b660b90ea0c4b94926619b9130389171c5429bd36096947235255f89b source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb source=B:tab:jumpladder@d9945be15debd2b72d3e12f0214874d20a0064ddcf2c23a28d152264433bd71c -->

* `APosteriori.PaperSpec.sec8_nonlinmean_admiss` (`B:ass:offdiag`, `B:conv:nodewise`,
  `B:ssec:nonlinear-mean`). B:ssec:nonlinear-mean now pins body.tex 1608-1632, not its heading: the
  benchmark (T = 1, X_0 ~ N(0.75, 1), unit-rate Poisson noise, f = x + 0.2m + lambda tanh(m/0.5),
  lambda in {0, 1}, the other coefficients those of the scalar benchmark) and "the base monotonicity
  bound is preserved" (1617-1619). The declaration states, for nonlinMeanCoeffs (exactly these
  coefficients), joint Borel measurability, Assumptions 2.2, 2.3 with L = 1 + 2 lambda, 2.5 with
  alpha = 1 and the scalar floor 1 + (1 - sqrt 2)/10, Convention 3.1 on every grid with zero time
  modulus (B:conv:nodewise, unchanged), and Assumption C.1 with L_mu = L (B:ass:offdiag, unchanged).
  The recurrences of 1621-1632 are sec8_nonlinmean_reference. Representation kept: broader in lambda
  >= 0, finite mark measure, T > 0 and square-integrable F_0 datum, the printed benchmark an
  instance; Assumption 2.4 (G = 1) not restated. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_nonlinmean_admiss ed839d34f480cba1cada2fdbbe75d62d by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:ssec:nonlinear-mean@85755c9d3e1c895042e26cb8dbca2e3ae72ad0ba0fcbdf465489e203105cb447 -->

* `APosteriori.PaperSpec.sec8_nonlinmean_lawterm` (`B:ssec:nonlinear-mean`).
  B:ssec:nonlinear-mean now pins body.tex 1608-1632 instead of its heading. The clause read here is
  lines 1617-1619: the added law term lambda tanh(m/0.5) is globally Lipschitz and contributes
  -lambda(m_1 - m_2)[tanh(m_1/0.5) - tanh(m_2/0.5)] <= 0 to the monotonicity pairing, on the
  benchmark of 1608-1616. The declaration states, for lambda >= 0, a global Lipschitz constant of m
  -> lambda tanh(m/(1/2)), the sign of the displayed expression for all m_1, m_2, and, at every time
  and for any two diagonal inputs with state means m_1, m_2, that the expected pairing (2.7) of the
  nonlinear-mean benchmark equals that of the scalar linear benchmark plus exactly that expression,
  the base pairing's integrability carrying over. The widened pin adds the setting, already read,
  and the discrete reference of another clause. Representation kept: lambda >= 0 for {0, 1}, any
  finite mark measure for the unit-rate single mark. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nonlinmean_lawterm ed839d34f480cba18ca16e757a005cb8 by=claude-auditor source=B:ssec:nonlinear-mean@85755c9d3e1c895042e26cb8dbca2e3ae72ad0ba0fcbdf465489e203105cb447 -->

* `APosteriori.PaperSpec.sec8_nonlinmean_reference` (`B:ssec:nonlinear-mean`).
  B:ssec:nonlinear-mean now pins body.tex 1608-1632, not its heading. Lines 1621-1632 require the
  exact discrete solution to satisfy Y_i = A_i X_i + C_i with the scalar Riccati recursion, A_i = 1,
  the printed C and mean recurrences (C_N = 0.2 m_N, m_0 = 0.75), and Z_i = U_i = 1/4. The
  declaration takes any scheme solution for nonlinMeanCoeffs with X_0 ~ N(0.75, 1) and A_N = 1, A_i
  = (A_{i+1} + tau)/(1 + tau A_{i+1}) (the matrix recursion at G = 1, beta_1 = beta_2 = 1), and
  concludes A_k = 1, m_0 = 3/4, deterministic C_k with Y_k = A_k X_k + C_k a.s., both recurrences,
  Z_i = 1/4, U_i = 1/4 nu-a.e., and M = 0. The pin now prints lambda in {0, 1}, T = 1 and unit-rate
  noise; the declaration's any real lambda, finite mark measure and grid are recorded as
  representation choices. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nonlinmean_reference ed839d34f480cba1b9627ac164d9a3ef by=claude-auditor source=B:ssec:nonlinear-mean@85755c9d3e1c895042e26cb8dbca2e3ae72ad0ba0fcbdf465489e203105cb447 -->

* `APosteriori.PaperSpec.sec8_reliability_ge_one` (`B:sec8:Mmode`). B:sec8:Mmode was pinned at
  line 1220 alone; it now pins body.tex 1218-1222, whose last sentence requires that no reliability
  constant C in (4.6), D_pi <= C E_pi for every candidate, can be smaller than 1, for every
  benchmark with an affine exact solution. The declaration states, on the standing basis with n, m,
  d >= 1, for every T > 0, grid N, coefficients and exact discrete solution: any K with D_pi <= K
  E_pi for all candidates of the grid satisfies 1 <= K. That is the printed conclusion, with the
  constant tested on a single grid (at least as strong as a constant uniform over small steps) and
  the affine restriction dropped, the printed claim an instance, as the earlier reading recorded.
  The vanishing of M and the M-only identity (1218-1220) are sec8_affine_M_zero and sec8_Mmode. The
  widened pin adds no requirement; faithful stands. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_reliability_ge_one ed839d34f480cba13583c747709465e1 by=claude-auditor source=B:sec8:Mmode@7b8a71dc8133785f2d4c56b52bcaa053ef86f229518334cd67bf627dab7ad848 -->

* `APosteriori.PaperSpec.sec8_riccati_affine` (`B:sec8:riccati-ref`). B:sec8:riccati-ref was
  pinned at line 1198 alone; it now pins body.tex 1198-1216. The clause read here is the affine
  relation (1198-1203): the exact discrete solution satisfies Y_i = P_i X_i + p_i, with P_N = G, P_i
  = (I + beta_1 tau P_{i+1} G^T)^{-1}(P_{i+1} + beta_2 tau G). The declaration takes the linear
  benchmark with beta_1, beta_2 >= 0, a matrix sequence satisfying exactly this recursion, and any
  exact discrete solution on any uniform grid, and concludes that at every node some deterministic p
  in R^m gives Y_i = P_i X_i + p almost surely. The rest of the widened passage (p_i = 0 when
  centred, 1204; the feedback systems, 1205-1213; their solvability, 1214-1215) is stated by the
  other clauses of the claim. Representation kept: broader in G of any rank, grid, mark measure,
  profile h_0 and mean-field parameters, the printed benchmark an instance. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_affine ed839d34f480cba13493cc61aa553723 by=claude-auditor source=B:sec8:riccati-ref@4208d88c01df8a3291bf2ae1ba5df608b90eddd081b761cca3ec901208f17f6a -->

* `APosteriori.PaperSpec.sec8_riccati_centred` (`B:sec8:riccati-ref`). B:sec8:riccati-ref was
  pinned at line 1198; it now pins body.tex 1198-1216. The clause read here is "p_i = 0 for the
  centred benchmark of Table 1" (1204), the offset of the affine relation of 1198-1203, Table 1
  giving X_0 ~ N(0, 1). The declaration states, for the linear benchmark in the admissible range of
  Remark D.2 (rank G = min(m, n), beta_1 > 0, beta_2 >= 0, positive when n < m, Gbar >= 0, the
  determinant condition), that some tau_0 > 0 gives Y_i = P_i X_i almost surely at every node, for
  every exact discrete solution with a square-integrable, G_0-measurable, centred initial datum, on
  every grid with tau <= tau_0. The mesh regime is that of Theorem 3.8, which makes "the exact
  discrete solution" of 1198 unique, as the earlier reading recorded. Representation kept: broader
  parameters, mark measure, T and centred datum, Table 1 an instance. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_centred ed839d34f480cba151d5bf7df1f59623 by=claude-auditor source=B:sec8:riccati-ref@4208d88c01df8a3291bf2ae1ba5df608b90eddd081b761cca3ec901208f17f6a -->

* `APosteriori.PaperSpec.sec8_riccati_feedback` (`B:sec8:riccati-ref`). B:sec8:riccati-ref was
  pinned at line 1198; it now pins body.tex 1198-1216. The clause read here is the feedback
  (1204-1213): the integrands solve Z_i = P_{i+1} sigma_i, sigma_i = sigma_0 - beta_1 G^T Z_i, and
  likewise for U_i with h_0, which after substitution reads (I + beta_1 P_{i+1} G^T) Z_i = P_{i+1}
  sigma_0 and (I + beta_1 P_{i+1} G^T) U_i = P_{i+1} h_0. The declaration takes the linear benchmark
  with beta_1, beta_2 >= 0, P the printed recursion, and any exact discrete solution, and states for
  every step, almost surely, the first system with Z_i the m x d matrix of Brownian parts and
  sigma_0 read as n x d, and the second nu-almost everywhere in the mark. The implicit form is the
  same equation before substitution. Representation kept: broader in G of any rank, grid, mark
  measure, profile and mean-field parameters, the printed benchmark an instance. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_feedback ed839d34f480cba14bb729e879ad7f5f by=claude-auditor source=B:sec8:riccati-ref@4208d88c01df8a3291bf2ae1ba5df608b90eddd081b761cca3ec901208f17f6a -->

* `APosteriori.PaperSpec.sec8_riccati_feedback_explicit` (`B:sec8:riccati-ref`,
  `B:ssec:nigmark`). Both passages were pinned at one line; they now pin body.tex 1198-1216
  (B:sec8:riccati-ref) and 1451-1498 (B:ssec:nigmark). Lines 1204-1215 require Z_i and U_i to solve
  (I + beta_1 P_{i+1} G^T) Z_i = P_{i+1} sigma_0 and the same with h_0, uniquely, the matrix being
  invertible; lines 1491-1497 need, at the NIG profile chi_NIG(j, e) = a_j e, U_i(j, e) = u_i a_j e
  with deterministic u_i. The declaration, for the linear benchmark with beta_1, beta_2 >= 0, P the
  printed recursion and any exact discrete solution, gives Z_i = (I + beta_1 P_{i+1} G^T)^{-1}
  P_{i+1} sigma_0 a.s. and the same for U_i(e) with h_0(e), nu-a.e. Taking nu the NIG type measure
  and h_0 a multiple of chi_NIG gives the U form; h_i = h_0 - beta_1 G^T U_i follows by definition.
  Representation kept: broader in G, grid, mark measure, profile and parameters. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_feedback_explicit ed839d34f480cba1a706663165d983d6 by=claude-auditor source=B:sec8:riccati-ref@4208d88c01df8a3291bf2ae1ba5df608b90eddd081b761cca3ec901208f17f6a source=B:ssec:nigmark@cb33cd5aadb263a84272aebdc0a1db46119848ddd1bf928c412b4291e7a52cbb -->

* `APosteriori.PaperSpec.sec8_riccati_solvable` (`B:sec8:riccati-ref`). B:sec8:riccati-ref was
  pinned at line 1198; it now pins body.tex 1198-1216. The clause read here is lines 1214-1215:
  along the positive Riccati branch both systems of 1211-1212 are uniquely solvable, since I +
  beta_1 P_{i+1} G^T has eigenvalues at least 1, P being the recursion of 1201-1202. The declaration
  states, for any G, beta_1, beta_2 >= 0, any grid tau = T/N > 0 and P satisfying that recursion, at
  every step: P_{i+1} G^T is symmetric positive semidefinite, every real spectral value of I +
  beta_1 P_{i+1} G^T is at least 1 (by symmetry, these are all its eigenvalues), and each system has
  exactly one solution, Z in R^{m x d} and U in L^2(nu; R^m) nu-almost everywhere, for any sigma_0
  and h_0. The widened pin adds the other clauses of the claim and no requirement on this one;
  faithful stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_solvable ed839d34f480cba1ba8d4b667c6cf2db by=claude-auditor source=B:sec8:riccati-ref@4208d88c01df8a3291bf2ae1ba5df608b90eddd081b761cca3ec901208f17f6a -->

* `APosteriori.PaperSpec.sec8_sine_monotonicity` (`B:ssec:sine`). B:ssec:sine was pinned at its
  label; it now pins body.tex 1317-1354. The clause read here is 1329-1335: since g' >= a - eps k >
  0, terminal monotonicity holds with alpha = a - eps k, and beta_1 = 0 puts the benchmark of
  1322-1327 in the square-case beta_1 = 0 branch of Assumption 2.5. For eps, k >= 0, a - eps k > 0
  and beta_2 > 0, the declaration states the printed slope bound for every x and Assumption 2.5 for
  sineCoeffs (exactly the printed b, sigma, h, f, g) with G = 1, alpha = a - eps k, beta_1 = 0 and
  beta_2. The printed 0.4 and 0.5 are settings no clause states. Representation kept: any filtered
  space, mark measure, T, sigma_0 and h_0; eps, k >= 0 loses no case, the sine being odd. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_monotonicity ed839d34f480cba1bda3dfca3f4692c7 by=claude-auditor source=B:ssec:sine@72e5724780478d7d8de5498e86c0223d92abaa24f6aa87f45def1cb106574905 -->

* `APosteriori.PaperSpec.sec8_sine_nonzero_M` (`B:fig:mmart`, `B:ssec:sine`). B:ssec:sine now
  pins body.tex 1317-1354 instead of its label; lines 1321-1322 and 1337-1340 require the exact
  discrete solution of the sine benchmark to have a nonzero Kunita-Watanabe remainder M. The new
  B:fig:mmart (1919-1924) says the same at 1921-1922: the nonlinear terminal datum produces an
  orthogonal component; its conditional energy is fig_mmart_conditional_energy. The declaration
  states, for any exact discrete solution of the sine scheme on any grid N >= 1, with arbitrary
  initial datum, E|M_N|^2 > 0, given eps != 0, k != 0 and nondegenerate noise (sigma_0 != 0, or
  sin(k h_0) not nu-a.e. zero). Representation kept, as the earlier reading recorded: the
  nondegeneracy condition is the formaliser's (the passages print none; some is needed, as sigma_0 =
  h_0 = 0 gives M = 0) and holds at the printed benchmark; broader in mark measure, grid and initial
  datum. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_sine_nonzero_M ed839d34f480cba12b530aff6a001b98 by=claude-auditor source=B:fig:mmart@09fe6e287e9559f3cbed523813cbb513ed927bc801bc7a02db9428de71dea6f5 source=B:ssec:sine@72e5724780478d7d8de5498e86c0223d92abaa24f6aa87f45def1cb106574905 -->

* `APosteriori.PaperSpec.sec8_sine_reference` (`B:ssec:sine`). B:ssec:sine now pins body.tex
  1317-1354 instead of its label. The clause read here is 1340-1351: with phi the one-step
  characteristic factor of sigma_0 dW_i + h_0 dN_i, Psi_i = phi^(N-i) and A_i = a + beta_2(T - t_i),
  the exact value process is Y_i = A_i X_i + eps Im(Psi_i e^{ikX_i}), with Z_i, U_i from the
  identities of Lemma 3.4 in closed form. The declaration states, for every exact discrete solution
  of the sine scheme on any grid, Y_j = sineYbar (exactly that formula, phi written as exp(tau
  psi(k)), psi the Levy exponent, which is that expectation), (Z_i, U_i) = sineZbar, the closed
  forms of Lemma 3.4's identities, and the martingale increments equal to sineDMbar, almost surely.
  No closed form is assumed. The rest of the widened passage is stated by sec8_sine_monotonicity and
  sec8_sine_nonzero_M, or is protocol; faithful stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_reference ed839d34f480cba1aa37f85393b43c0b by=claude-auditor source=B:ssec:sine@72e5724780478d7d8de5498e86c0223d92abaa24f6aa87f45def1cb106574905 -->

* `APosteriori.PaperSpec.sec8_split_condindep` (`B:sec:deepsolver`). B:sec:deepsolver was pinned
  at its heading; it now pins the passage (body.tex 1523-1546). The clause read here is "Conditional
  on the trained parameters and rho^A, the scoring trajectories are independent" (1531-1532), the
  fresh scoring batch having independent driving noise and initial samples (1529-1530). The
  declaration states, for any measurable theta and scoring paths S_1, ..., S_B independent of each
  other and jointly of theta, and any measurable Phi, that the vectors Phi(theta, S_r) are
  conditionally independent given theta, in the product form for every finite subfamily. Taking
  theta = (trained parameters, rho^A) and Phi the map of a path's noise to its trajectory, or to its
  residual vector, gives the printed sentence. The rest of the widened passage is sec8_split_forward
  and sec8_split_rollout, or protocol. Representation kept: any conditioning variable independent of
  the paths, the printed claim an instance. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_condindep ed839d34f480cba1b6c7aee9aca040e3 by=claude-auditor source=B:sec:deepsolver@299c53653199fa37860eeefb459d995243a7dc8ed888880cb584baafac1b9486 -->

* `APosteriori.PaperSpec.sec8_split_forward` (`B:sec9:pilot-forward`, `B:sec:deepsolver`).
  B:sec:deepsolver was pinned at its heading; it now pins body.tex 1523-1546. The clause read here
  is 1539-1542: since the same frozen law propagates X and evaluates the forward coefficients, C_i^X
  = 0, the imposed initial condition gives r_0^X = 0, hence E_pi^plug = max_i E|C_i^Y|^2 +
  E|r_T^Y|^2. The new B:sec9:pilot-forward (2165) restates the first part: at the frozen pilot law
  the scoring and propagation laws coincide, so C_i^X = 0; its other sentences are numerical
  outputs. The declaration states, for any coefficients, frozen law flow, terminal law, initial
  datum and candidate with X_0 = xi_0 a.s. and X propagated by the forward recursion at that law
  flow, that the forward residual path vanishes a.s. at every step and that E_pi^plug equals the
  terminal residual energy plus the maximum of the backward cumulative residual energies. The new
  passage adds no requirement; faithful stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_forward ed839d34f480cba10488c94785666d5f by=claude-auditor source=B:sec9:pilot-forward@381672573d74515ee0ce0a0b7a1e8b08e2fbe5ea700de66b355f5c6e4acca887 source=B:sec:deepsolver@299c53653199fa37860eeefb459d995243a7dc8ed888880cb584baafac1b9486 -->

* `APosteriori.PaperSpec.sec8_split_rollout` (`B:sec:deepsolver`). B:sec:deepsolver was pinned at
  its heading; it now pins body.tex 1523-1546. The clause read here is 1543-1546: the solvers learn
  only (Y, Z, U), X is generated by the forward recursion, scoring sets M = 0, and the
  five-component tuple is adapted and square-integrable, so the population estimates apply. The
  declaration takes jointly Borel coefficients of linear growth at a frozen law flow on the grid
  nodes, continuous learned fields of linear growth and a square-integrable F_0-measurable initial
  datum, and gives a candidate (adapted, square integrable, admissible martingale) with X_0 = xi_0,
  X propagated by the forward recursion at that law flow, Y_k = y_k(X_k), (Z_i, U_i) = zu_i(X_i) and
  M = 0. Representation kept: the coefficient growth at the frozen law is assumed rather than
  derived from Assumptions 2.3 and C.1 (sec8_split_rollout_c1 derives it); fields and law
  deterministic, conditional on training. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_rollout ed839d34f480cba1c4f601a60c82fdc0 by=claude-auditor source=B:sec:deepsolver@299c53653199fa37860eeefb459d995243a7dc8ed888880cb584baafac1b9486 -->

* `APosteriori.PaperSpec.sec8_split_rollout_c1` (`B:sec:deepsolver`). B:sec:deepsolver was pinned
  at its heading; it now pins body.tex 1523-1546. The clause read here is 1543-1546: with X
  generated by the forward recursion at the frozen law, learned (Y, Z, U) and M = 0, the
  five-component tuple is adapted and square-integrable. The declaration assumes joint Borel
  measurability, the interior bound of Assumption 2.3 at every grid node, Assumption C.1, continuous
  learned fields of linear growth and a square-integrable F_0-measurable initial datum, for any law
  flow on the nodes, and gives a candidate (adapted, square integrable, admissible martingale) with
  X_0 = xi_0, the forward recursion at that law flow, Y_k = y_k(X_k), (Z_i, U_i) = zu_i(X_i) and M =
  0; the coefficient growth at the frozen law is derived, not assumed. Representation kept: only
  Assumption 2.3 at the nodes and C.1 are used, any law flow and continuous fields, deterministic
  given the training. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_rollout_c1 ed839d34f480cba1cb928b154df7ac19 by=claude-auditor source=B:sec:deepsolver@299c53653199fa37860eeefb459d995243a7dc8ed888880cb584baafac1b9486 -->

* `APosteriori.PaperSpec.sec8_training_bound` (`B:sec8:training-bound`). B:sec8:training-bound
  was pinned at its equation label; it now pins body.tex 1577-1604. This clause is lines 1599-1604:
  for forward-simulated candidates (r_0^X = 0, vanishing forward per-step residuals), E_pi^train <=
  max(1, T) L, with L the loss of 1580-1584 and E_pi^train the estimator (B:eq:Epi) read at the
  same-batch laws rho_N, mu_i (1585-1590). The declaration, for T > 0, N, B >= 1 and a batch forward
  simulated from xi_0 with a.e.-measurable defects, bounds the four-term estimator (initial
  residual, terminal mismatch at rho_N, max over i of the batch-averaged E|C^X_i|^2 and E|C^Y_i|^2)
  by max(1, T) times the loss. Representation choices kept: an arbitrary measure for E (the Dirac
  mass at the realised batch gives the batch mean and the measurability), an arbitrary increment
  functional, arbitrary coefficients and dimensions, the empirical law carrying the particle mean.
  The widened pin adds no requirement. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_training_bound ed839d34f480cba195734bb056042892 by=claude-auditor source=B:sec8:training-bound@9e0701572af3b4767057daccb0d8ba50acbe3ec03e0bef3503b606f994c6ae25 -->

* `APosteriori.PaperSpec.sec9_inventory_components` (`B:fig:inventory-components`).
  B:fig:inventory-components was pinned at line 2141 alone; it now pins the whole caption, body.tex
  2138-2141, with the same text. It requires Dpi = D_X + D_Y + D_Z + D_U + D_M, the five terms of
  (B:eq:Dpi) (2138-2139), D_U = sum_i tau nu(E) E|U^_i - U^pi_i|^2 and D_M = 0 since M^ = M^pi = 0
  (2141); 2139-2141 otherwise describe the plot. The declaration, in the standing setting with
  finite nu on the grid tau = T/N, for two candidates whose jump integrands are constant in the mark
  (the inventory jumps are a Poisson process of rate nu(E), line 1691) and whose orthogonal
  martingales vanish, states Dpi (Definition 3.10: node maxima of the X and Y gaps, tau-weighted
  integrand energies, terminal M gap) equals the five-term sum with D_U in that nu(E)-weighted
  scalar form, and D_M = 0. The widened pin adds nothing; faithful stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec9_inventory_components ed839d34f480cba1693fcaed4270f57a by=claude-auditor source=B:fig:inventory-components@5521dc6f5e995f0c9134bc609c234c6c93264d31060608fc6564efec6272cad7 -->

* `APosteriori.PaperSpec.sec9_matched_M_only` (`B:ssec:matched`). B:ssec:matched was pinned at
  its label; it now pins the subsection text, body.tex 1975-2016. The clause read here is "M
  contributes only to the backward cumulative residual" (1996-1997): of the four residual terms of
  E_pi, an M-only perturbation of the exact discrete tuple leaves only max_i E|C^Y_i|^2. The
  declaration, for any coefficients, n, m >= 1, T > 0 and N, an exact discrete solution Theta^pi
  with vanishing martingale (the benchmarks are affine, so M^pi = 0, line 1317) and a candidate with
  the states and integrands of Theta^pi and any admissible M, states that the initial residual,
  terminal residual and max_i E|C^X_i|^2 vanish and max_i E|C^Y_i|^2 = E|M^_N|^2. Any coefficients
  is broader, the continuous-mark benchmark an instance. The other sentences of the widened passage
  are protocol, empirical, or other clauses of the claim; they add no requirement here, and faithful
  stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_M_only ed839d34f480cba14091f09cf39f1eb7 by=claude-auditor source=B:ssec:matched@10900e84a29900c35b38f8c21620f7aae82c3eb93bc6677dfef95efb9a24ec79 -->

* `APosteriori.PaperSpec.sec9_matched_predictions` (`B:ssec:matched`). B:ssec:matched was pinned
  at its label; it now pins the subsection text, body.tex 1975-2016. The clause read here is line
  2009, "The predicted effectivities are 1/1.09 ~ 0.9174 and 1/5 = 0.2", for the runs at beta_1 =
  0.3 and 2 (2005-2006), the prediction being the integrand effectivity (1 + beta_1^2)^-1 of Remark
  8.1, which 2003-2004 invoke. The declaration, without hypotheses, states over the reals 1/(1 +
  0.3^2) = 1/1.09, |1/1.09 - 0.9174| < 0.00005 (0.9174 to four decimals; 1/1.09 = 0.917431...), 1/(1
  + 2^2) = 1/5 and 1/5 = 0.2. It does not state the population identity, which is Remark 8.1's
  claim, nor the measured ranges (2010-2011), which are empirical. The rest of the widened passage
  belongs to other clauses or to protocol and adds no requirement; faithful stands. Verdict:
  faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_predictions ed839d34f480cba12ce3b633c61987d5 by=claude-auditor source=B:ssec:matched@10900e84a29900c35b38f8c21620f7aae82c3eb93bc6677dfef95efb9a24ec79 -->

* `APosteriori.PaperSpec.sec9_matched_scaling` (`B:ssec:matched`). B:ssec:matched was pinned at
  its label; it now pins the subsection text, body.tex 1975-2016. The clause read here is 1989-1991:
  effectivity is unchanged across targets because D_pi and E_pi both scale quadratically with eps,
  for each direction scaled as eps (1983-1985). The declaration, for the linear benchmark with any
  G, n, m, d, nu, h_0 and parameters, an exact discrete solution Theta^pi with initial datum xi_0, a
  candidate Theta^1 and a candidate equal almost surely to Theta^pi + eps(Theta^1 - Theta^pi) in X,
  Y, (Z, U) and M, states D_pi and E_pi (Definitions 3.9, 3.10) of it are eps^2 times those of
  Theta^1, and the effectivities agree for eps != 0. Representation choices kept: the population
  D_pi, E_pi in place of their Monte Carlo estimates under the control-variate law input of
  1987-1988, and any linear benchmark, the continuous-mark one an instance. The widened pin adds no
  requirement. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_scaling ed839d34f480cba18312dd7c4a2ca303 by=claude-auditor source=B:ssec:matched@10900e84a29900c35b38f8c21620f7aae82c3eb93bc6677dfef95efb9a24ec79 -->

* `APosteriori.PaperSpec.sec9_matched_shares` (`B:ssec:matched`). B:ssec:matched was pinned at
  its label; it now pins the subsection text, body.tex 1975-2016. The clauses read here are "For Z,
  U_par, U_perp, the forward and backward shares are each 1/2" (1998, at beta_1 = 1) and "The
  residual shares are beta_1^2 : 1" from the pathwise residual representation of Appendix D
  (2011-2013). The declaration, for the scalar linear benchmark (G = 1) with any sigma-finite nu,
  profile h_0, parameters and grid, an exact discrete solution and a candidate with its states and
  martingale and any square-integrable adapted integrands, states the four terms of E_pi are 0, 0,
  beta_1^2 A and A, with A = sum_i tau E(|Z^_i - Z_i|^2 + ||U^_i - U_i||^2). Representation choices
  kept: population terms in place of the Monte Carlo shares; any nu, profile and parameters, the
  continuous-mark benchmark at beta_1 in {0.3, 1, 2} an instance. The widened pin adds no
  requirement. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_shares ed839d34f480cba1d36424845c43e4c9 by=claude-auditor source=B:ssec:matched@10900e84a29900c35b38f8c21620f7aae82c3eb93bc6677dfef95efb9a24ec79 -->

* `APosteriori.PaperSpec.sec9_nig_second_moments` (`B:sec9:second-moments`).
  B:sec9:second-moments was pinned at its first line; it now pins both sentences, body.tex
  1949-1953. The clause read here is that the exactly sampled NIG increments have the required
  second moments (1952-1953), required meaning the L^2(nu) isometry of Definition 3.3 over the
  feature span (1949-1951). The declaration, for alpha, delta, tau > 0, J types and profile
  coefficients c, c', draws independently per type sqrt(V) xi with V inverse-Gaussian of mean delta
  tau/alpha and xi ~ N(0, 1), and states the increment sum_j c_j sqrt(V_j) xi_j has mean 0 and cross
  moment tau times the L^2(count x nu_NIG) product of (j, e) -> c_j e and c'_j e. Representation
  choices kept: one cell with deterministic coefficients and unconditional moments for the
  conditional identities (the cell draw is independent of F_{t_i}), no Brownian cross moment, and
  general delta with delta = alpha an instance. The widened pin adds no requirement. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_nig_second_moments ed839d34f480cba11363fe4471ad27f4 by=claude-auditor source=B:sec9:second-moments@03e574d5aca16ffe19cd65705600c7b82f199663acaa231531aa10e0dcf04099 -->

* `APosteriori.PaperSpec.sec9_rank_kernel_state` (`B:ssec:rank`). B:ssec:rank was pinned at its
  heading; it now pins body.tex 1784-1798. The clause read here is 1791-1795: when m < n, a state
  perturbation with G dX = 0 leaves b, f, g unchanged, the forward residual telescopes and E_pi =
  E|dX_0|^2 + max_{i<N} E|dX_{i+1} - dX_0|^2 (line 1796 reads this display). The declaration, for
  the linear benchmark with any G in R^{m x n}, an exact discrete solution with initial datum xi_0,
  and a candidate with its Y, (Z, U), M and states X + dX, G dX_k = 0 a.s. at every node, states
  that drift, driver and terminal value are unchanged a.s. and that identity for E_pi, adding D_pi =
  max_k E|dX_k|^2. Representation choices kept: any G, nu, profile and parameters, the admissible
  (n, m) = (2, 1) regime of 1784-1786 an instance, and the unprinted D_pi conjunct. The widened pin
  adds no requirement. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_kernel_state ed839d34f480cba156b65a5c8d981b03 by=claude-auditor source=B:ssec:rank@f100b80901712fb19f648e41c2a98eb7e41dc8981164aea1f145c0fcc4cf1f25 -->

* `APosteriori.PaperSpec.sec9_rank_kernel_value` (`B:ssec:rank`). B:ssec:rank was pinned at its
  heading; it now pins body.tex 1784-1798. The clause read here is 1797-1798: when m > n, "the
  analogous comparison is between value directions in ker(G*) and ran(G)", read, as before, as the
  value analogue of the m < n identity of 1791-1795. The declaration, for the linear benchmark with
  any G in R^{m x n}, an exact discrete solution with initial datum xi_0, and a candidate with its
  X, (Z, U), M and backward states Y + dY, G^T dY_k = 0 a.s. at every node, states that drift,
  driver and terminal value are unchanged a.s. and E_pi = E|dY_N|^2 + max_{i<N} E|dY_{i+1} -
  dY_0|^2, adding D_pi = max_k E|dY_k|^2. Representation choices kept: any G, nu, profile and
  parameters, the admissible (n, m) = (1, 2) regime of 1784-1786 an instance, and the unprinted D_pi
  conjunct. The widened pin adds no requirement. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_kernel_value ed839d34f480cba1827ac33a027928d3 by=claude-auditor source=B:ssec:rank@f100b80901712fb19f648e41c2a98eb7e41dc8981164aea1f145c0fcc4cf1f25 -->

* `APosteriori.PaperSpec.sec9_second_moments` (`B:sec9:second-moments`). B:sec9:second-moments
  was pinned at its first line; it now pins both sentences, body.tex 1949-1953. The clause read here
  is 1949-1951: through the L^2(nu) isometry of Definition 3.3, the direct jump contributions to
  E_pi and D_pi depend only on the driver's second moments over the feature span. The declaration
  quantifies over two abstract grid drivers on one integrand space H with the same step tau and node
  filtration, each step a tau-isometry into increments orthogonal to the past, and states for
  adapted L^2 integrands the cross moment <I_i U_i, I_i V_i> = tau <U_i, V_i>, the cumulative energy
  ||sum_{i in s} I_i U_i||^2 = tau sum ||U_i||^2, and equal cumulative energies under the two
  drivers. Representation choices kept: H standing for the feature span, the comparison on one space
  and filtration, and the driver-free D_pi jump term not restated. The second sentence belongs to
  other clauses; nothing new is required. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_second_moments ed839d34f480cba16f9975558a483f58 by=claude-auditor source=B:sec9:second-moments@03e574d5aca16ffe19cd65705600c7b82f199663acaa231531aa10e0dcf04099 -->

* `APosteriori.PaperSpec.tab_certcard_rank_geometry` (`B:macros:apocert`,
  `B:rem:direct-benchmark-mono`, `B:ssec:rank`, `B:subsec:benchmark-protocol`, `B:tab:certcard`).
  Passages: B:tab:certcard's rank row (appendices.tex 1058: beta_1 = beta_2 = 1, couplings 0.15) and
  Remark D.2 (1126-1134: the determinant condition (beta_2 + cbar) beta_1 > abar^2 c_G/4 at each
  setting's own c_G = s_min(G)^-2), unchanged; B:subsec:benchmark-protocol, now the Admissibility
  paragraph (body.tex 1187-1196), whose rank regimes each meet that condition at their own c_G
  (1191-1195); new, B:ssec:rank 1784-1786, the regimes (n, m) = (2, 1), (2, 2), (1, 2), and
  B:macros:apocert (results-macros.tex 3-8), line 6 printing the rank row's beta = 1. The
  declaration takes G = (1, 1/2) in R^{1x2}, ((1, 3/10), (1/5, 1)) and (1, 1/2)^T in R^{2x1}, states
  ranks 1, 2, 1 and, with s_min from the smaller Gram matrix, (3/20)^2 c_G/4 < 1.15 for each.
  Representation choices kept: the unprinted matrices taken from the paper's benchmark code at the
  pinned revision, as exact rationals. Assumption 2.5 itself (alpha = 1, line 5) is another clause.
  Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.tab_certcard_rank_geometry ed839d34f480cba1715fafb754846f98 by=claude-auditor source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 source=B:ssec:rank@f100b80901712fb19f648e41c2a98eb7e41dc8981164aea1f145c0fcc4cf1f25 source=B:subsec:benchmark-protocol@872a20c4dbcde136bd9eb31e06dc19587762febabcb47b8af2bb4b7961167665 source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->

* `APosteriori.PaperSpec.tab_certcard_scalar` (`B:macros:apocert`, `B:rem:direct-benchmark-mono`,
  `B:subsec:benchmark-protocol`, `B:tab:certcard`). Passages: B:tab:certcard's scalar rows
  (appendices.tex 1055-1057) and Remark D.2 (1113-1137), unchanged; B:subsec:benchmark-protocol, now
  the Admissibility paragraph (body.tex 1187-1196): the settings beta_1 = beta_2 in {1, 2, 0.3} and
  sigma_0 = 0 each satisfy Assumption 2.5 via the 2x2 dissipation matrix; new, B:macros:apocert
  (results-macros.tex 3-8): coupling 0.2, alpha printed as 1, beta = 1, 2, 0.3. The declaration, for
  every filtered probability space, sigma-finite nu, T > 0, sigma_0, h_0 and beta in {1, 2, 3/10},
  sets lam = beta + (1 - sqrt 2)/10 and states lam > 0, lam is lambda_min of that matrix at
  couplings 1/5, and the scalar benchmark (G = 1, couplings 1/5) satisfies Assumption 2.5 with alpha
  = 1, beta_1 = beta_2 = lam. Representation choices kept: the table's fixed T = 1, sigma_0 = h_0 =
  0.5, nu(E) = 1 quantified (covering sigma_0 = 0); exact lambda_min for the printed floors. Nothing
  new required. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.tab_certcard_scalar ed839d34f480cba116562170791a244a by=claude-auditor source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 source=B:subsec:benchmark-protocol@872a20c4dbcde136bd9eb31e06dc19587762febabcb47b8af2bb4b7961167665 source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->

* `APosteriori.PaperSpec.thm_cont` (`B:abstract`, `B:discussion`, `B:fig:regimes`,
  `B:intro:contributions`, `B:rem:finiteinf`, `B:sec:conclusion`, `B:thm:cont`). Theorem 6.7
  (body.tex 928-940) and Remark 6.10 (970-980), unchanged: under Assumptions 2.2-2.5 and 6.4,
  constants 0 < c <= C < inf and tau_0 > 0, depending on Theorem 4.3's constants and the solution's
  moment bound, give (c E_pi - C(omega^2 + Reg))_+ <= D_c <= C(E_pi + omega^2 + Reg) for tau <
  tau_0, the remainder vanishing, nu sigma-finite. New, read in full: the abstract (master 29-33),
  contribution (B) (body.tex 115-118) and the Conclusion (2240-2241) restate this extension, its
  O(tau) form being Remark 6.8; the Discussion (2219-2220) says it needs no rate input; Figure 3's
  caption (1902-1903) calls its lower bound vacuous at E_pi = 0. The declaration states exactly
  this: no rate hypothesis, any sigma-finite nu, the remainder tending to 0 as N grows, the lower
  side 0 at E_pi = 0. Representation choices kept: constants as functions quantified first;
  truncated subtraction for the positive part. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.thm_cont ed839d34f480cba1bc0b6f5034ece1ba by=claude-auditor source=B:abstract@675ebb1d80b5eafbe0902f4fd35e4cf69e8cfe52c0047eeba52cb2a7285724a9 source=B:discussion@a75153c415cbb5271acf70585666450eebe967ee4504d98982ff080b6eeb1d5b source=B:fig:regimes@95770b04cf606ca4fc1ab0fd537ca148f92a9ce8dc10ad4006aaa4c306c3ec2b source=B:intro:contributions@30019b6bb3f1e1b70459b82dd63ba5b34f02b2818b87561023104468a77a88d5 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:sec:conclusion@17031c8b632e539592686dd1815055fa04065de0e11e272ae97871a1efa9849a source=B:thm:cont@3ec723c039750a0041389fd066c1a287928d12c302476f6aa025fbd8b4645f75 -->

* `APosteriori.PaperSpec.thm_discrete` (`B:abstract`, `B:eq:intro-equiv`,
  `B:intro:contributions`, `B:intro:equiv`, `B:rem:finiteinf`, `B:sec:conclusion`,
  `B:thm:discrete`). Theorem 4.3 (body.tex 629-638) and Remark 6.10, unchanged: under Assumptions
  2.2-2.5 and Convention 3.1, for tau < tau_0, c E_pi <= D_pi <= C E_pi with c = C_eff^-1 and tau_0,
  C from Theorem 4.2, for sigma-finite nu. Widened to whole passages: the abstract (master 18-36;
  20-26 the estimator for admissible candidates and the equivalence on fine grids, 32-33
  sigma-finite nu) and (1.4) (body.tex 56-62), whose "efficiency half on arbitrary grids" is Theorem
  4.1. New: contribution (A) (110-114), its Lipschitz-only efficiency also Theorem 4.1, and the
  Conclusion (2238-2240), D_pi covering the L^2(nu) integrand and martingale errors. The declaration
  quantifies C_eff(L, T), tau_0 and C on the structural constants and rank case before the model,
  and for every N with Convention 3.1 and T/N < tau_0, every exact discrete solution and candidate
  in S_pi, states C_eff^-1 E_pi <= D_pi <= C E_pi, D_pi including those terms. Faithful stands.
  Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.thm_discrete ed839d34f480cba104a4aad1f4e3d993 by=claude-auditor source=B:abstract@675ebb1d80b5eafbe0902f4fd35e4cf69e8cfe52c0047eeba52cb2a7285724a9 source=B:eq:intro-equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:contributions@30019b6bb3f1e1b70459b82dd63ba5b34f02b2818b87561023104468a77a88d5 source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:sec:conclusion@17031c8b632e539592686dd1815055fa04065de0e11e272ae97871a1efa9849a source=B:thm:discrete@9e77474ed78a6e48d7f91bb37632e894820592f3c5674b16f484b7e6c5d4e7db -->

* `APosteriori.PaperSpec.thm_eff` (`B:abstract`, `B:discussion`, `B:intro:contributions`,
  `B:intro:equiv`, `B:sec4:eff-any-solution`, `B:thm:eff`). Theorem 4.1 (body.tex 607-617),
  unchanged: under Assumption 2.3, whenever the scheme has a solution, E_pi <= C_eff D_pi on any
  grid, C_eff <~ (1+T)^2(1+L)^2 depending only on L and T. Widened to whole passages, read in full:
  the abstract (master 27-28, no monotonicity or mesh restriction), (1.4)'s "efficiency half on
  arbitrary grids" (62), the paragraph after Theorem 4.3 (640-643: D_pi >= C_eff^-1 E_pi against any
  discrete solution) and the Discussion (2213-2215: without Assumption 2.5, whenever the scheme has
  a solution); new, contribution (A) (110-112: only Lipschitz continuity). The declaration fixes
  C_eff(L, T) <= K(1+T)^2(1+L)^2 first and, for any basis, nu, dimensions, N with T/N > 0,
  coefficients jointly Borel with Assumption 2.3 and its interior bound at the nodes (Convention
  3.1), every exact discrete solution and candidate, states E_pi <= C_eff D_pi; no monotonicity, G
  or mesh condition. The new passages add nothing; faithful stands. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-auditor source=B:abstract@675ebb1d80b5eafbe0902f4fd35e4cf69e8cfe52c0047eeba52cb2a7285724a9 source=B:discussion@a75153c415cbb5271acf70585666450eebe967ee4504d98982ff080b6eeb1d5b source=B:intro:contributions@30019b6bb3f1e1b70459b82dd63ba5b34f02b2818b87561023104468a77a88d5 source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:sec4:eff-any-solution@dc7eeeb6de43b498ce0a6cb193d76ff3eee38ea6395332c055f3d48968d1b49b source=B:thm:eff@94d2d76b29d6eccfcb026de53f537382af4a0d255b2e20a58c4309dd1125b776 -->

* `APosteriori.PaperSpec.thm_rel` (`B:intro:contributions`, `B:thm:rel`). Theorem 4.2 (body.tex
  619-627), unchanged: under Assumptions 2.2-2.5 there are tau_0 > 0 and C < inf, depending only on
  L, T, ||G||, c_G, alpha, beta_1, beta_2 and the rank case, with D_pi <= C E_pi for 0 < tau <
  tau_0. New, read in full: contribution (A) (110-114), whose "reliability additionally uses
  monotonicity and a sufficiently fine grid" (111-112) restates those hypotheses; its pointer to
  Proposition 3.5 and Theorem 3.8 describes the proof. The declaration quantifies tau_0 and C as
  functions of exactly those data and compare m n before the basis, nu, dimensions and coefficients;
  under joint Borel measurability and Assumptions 2.2-2.5 with rank G = min(m, n) it states tau_0 >
  0 and, for every N with Convention 3.1 and 0 < T/N < tau_0, each exact solution and candidate,
  D_pi <= C E_pi. Representation choices kept: constants as functions quantified first, Convention
  3.1 at the grid. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.thm_rel ed839d34f480cba1a7b3008b207f9315 by=claude-auditor source=B:intro:contributions@30019b6bb3f1e1b70459b82dd63ba5b34f02b2818b87561023104468a77a88d5 source=B:thm:rel@44006ad674db4a5478ac327e23b99c1b48bcdb1840ec0989459d23179c5a9aaa -->

* `APosteriori.PaperSpec.thm_wp` (`B:intro:contributions`, `B:thm:wp`). Theorem 3.8 (body.tex
  557-562), unchanged: under Assumptions 2.2-2.5 and Convention 3.1 there is tau_0 > 0 such that for
  every tau < tau_0 the Euler scheme (3.1)-(3.2) has a unique solution in S_pi. New, read in full:
  contribution (A) (110-114), whose lines 112-114 name the well-posedness of the exact discrete
  comparator (Theorem 3.8), "proved here for the jump scheme", as a basis of Theorem 4.3, adding no
  hypothesis or conclusion. The declaration, on the standing basis with sigma-finite nu, under joint
  Borel measurability and Assumptions 2.2-2.5 with rank G = min(m, n), gives tau_0 > 0 such that for
  every N with Convention 3.1 and T/N < tau_0 an exact discrete solution with initial value xi_0
  exists and every other agrees with it a.s. in X, Y, (Z, U), M. Representation choices kept: tau_0
  after the data, Convention 3.1 at the grid, componentwise uniqueness. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_wp ed839d34f480cba124fd69790cad6514 by=claude-auditor source=B:intro:contributions@30019b6bb3f1e1b70459b82dd63ba5b34f02b2818b87561023104468a77a88d5 source=B:thm:wp@3d73bb7b14fa260bc492fc13666774d59273f26f67dafcff5ae48b6aef7b8a6a -->
* `APosteriori.PaperSpec.sec9_rank_range_state` (`B:ssec:rank`). First independent reading
  (blind; no earlier report, the passage unchanged since last read). B:ssec:rank (lines 1784–1798):
  this clause carries the responses behind "all three coefficients respond along ran(G*)"
  (1796–1797). With the benchmark coefficients (1174–1175), G⁺G the projector onto (ker G)^⊥ = ran
  Gᵀ (1180–1181) and coefficients read at the candidate's own law (571–572), a state perturbation δX
  ∈ ran Gᵀ a.s., with Y, Z, M kept, moves b by ā E δXᵢ (G⁺G fixes E δXᵢ ∈ ran Gᵀ), f by β₂ G δXᵢ +
  c̄ G E δXᵢ and g by G δX_N + Ḡ G E δX_N; the proposition states exactly these, a.s. and
  coordinatewise, with injectivity of G on ran Gᵀ. Representation choices: stated for every m, n
  (the paper's m < n an instance); it asserts no change of any coefficient, so in its role it claims
  no more than the passage. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_range_state ed839d34f480cba100927fbfe03b9d2d by=claude-auditor source=B:ssec:rank@f100b80901712fb19f648e41c2a98eb7e41dc8981164aea1f145c0fcc4cf1f25 -->

* `APosteriori.PaperSpec.sec9_rank_range_state_respond_det` (`B:ssec:rank`). Blind first reading.
  The correction restricts 1796–1797 to deterministic δₖ ∈ ran Gᵀ: b and f change at every node i <
  N with δᵢ ≠ 0, g when δ_N ≠ 0. By the benchmark formulas (1174–1175, 1180–1181) the changes are ā
  δᵢ, (β₂+c̄) G δᵢ and (1+Ḡ) G δ_N, and G is injective on ran Gᵀ, so ā ≠ 0, β₂+c̄ ≠ 0, 1+Ḡ ≠ 0 are
  exactly the conditions required, each necessary; the reported couplings (appendices 1058) meet
  them. True, and it keeps the point: all three respond along ran(G*), unlike kernel directions.
  Representation choices: stated for every m, n and β₂ (m < n recorded as the paper's case);
  otherwise nothing beyond the passage. The witness, constant (1, 1/2) = Gᵀ1 at G = (1, 1/2), ā = c̄
  = Ḡ = 3/20, β₁ = β₂ = 1, changes all three at every node: the code's matrix and reported
  couplings, but σ₀ = h₀ = 0, X₀ = 0 (paper: 0.5, N(0,1)), which no response involves. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_range_state_respond_det ed839d34f480cba19e567508fcb4dcca by=claude-auditor source=B:ssec:rank@f100b80901712fb19f648e41c2a98eb7e41dc8981164aea1f145c0fcc4cf1f25 -->
* `APosteriori.PaperSpec.app_rank_cases` (`B:app:rank-closure`). B:app:rank-closure
  (appendices.tex 196-200) asserts that, under Assumption 2.4 (G of full rank), Gᵀ is injective when
  n>m and G when m>n; that Assumption 2.5 supplies β₁>0 when n>m and α,β₂>0 when m>n; and, naming
  Case A (n≥m, β₁>0, Gᵀ injective) and Case B (m≥n, α,β₂>0, G injective), that at n=m Lemma A.1
  gives at least one of them. The proposition takes `G.rank = min m n` and the sign conditions of
  Assumption 2.5 on the constants as hypotheses. It concludes both injectivities and Case A ∨ Case B
  in every regime: at n=m this is the passage's dichotomy, and for n≠m it is the case the first
  sentence names. Representation choices: Gᵀ as the Euclidean adjoint of `GX G`; m,n≥1 as
  dimensions; only the constants' conditions, not the monotonicity inequalities, are assumed, which
  is broader. This is a new, blind reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_rank_cases ed839d34f480cba132962c021d061637 by=claude-auditor source=B:app:rank-closure@9e06f0b3d8e2cdbd22471d9f18412dcf7471b3e72f215bb46b0e936c11227071 -->

* `APosteriori.SolutionSEnl` (`B:eq:mvfbsdej`, `B:sec2:solution-class`). B:eq:mvfbsdej
  (body.tex 8-21) prints system (1.1) driven by W and the compensated measure of intensity dt ν(de),
  with Θ_t=(X_t,Y_t,Z_t,U_t), μ_t its law, U_t an L²(ν)-valued random variable, and h evaluated at
  (Θ⁻_s, μ⁻_s). B:sec2:solution-class (body.tex 191-202) defines 𝒮 by càdlàg adapted X, Y with sup_t
  𝔼|·|² < ∞ and predictable Z, U of finite energy. `SolutionSEnl` is `SolutionS` over the usual
  augmentation of the driver filtration joined with an independent 𝒢₀: both identities of (1.1), the
  two sup-𝔼 bounds, and in the coefficient processes the tuple `tupleAt` whose jump channel is the
  L²(ν) class of U_t(ω,·), with law `lawP2` of that tuple. The revision rewords the introduction and
  now says U_t is L²(ν)-valued; this matches `tupleAt`, so the verdict stands. The representation
  choices are as before: coordinate encoding, càdlàg as right-continuous paths with a.s. left
  limits, a representative γ of h, and a Dirac junk law off L². Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.SolutionSEnl fee486406b67239e72ff65534864243f by=claude-auditor source=B:eq:mvfbsdej@874d28d8527c19cf1587050283560e38df7c03f89fed8b6b25d587beca16d030 source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->

* `APosteriori.TrainBatch.loss` (`B:sec9:heldout-loss`). B:sec9:heldout-loss (body.tex
  2212-2218) now says that the consistency loss 𝓛 uses the terminal residual and the τ⁻¹-weighted
  sum of the local backward defects, with no forward term, unlike the own-law Eπ. The loss is
  defined at body.tex 1578-1583 and is re-evaluated on a held-out batch (2203-2205).
  `TrainBatch.loss` is (1/B)∑_b(∑_c E|Y_{c,N} − g(X_N, ρ̂_N)_c|² + (T/N)⁻¹ ∑_i ∑_c E|ρ_{i,c}|²).
  Here ρ is the per-step defect Y_{i+1} − Y_i + f(tᵢ, Θᵢ, μ̂ᵢ)τ − Iᵢ(Zᵢ, Uᵢ) at the batch's
  empirical laws, and there is no forward term. A held-out batch is another instance of the
  structure. The revision rewrites the comparison with Eπ^plug, which says nothing new about 𝓛, so
  the verdict stands. The representation choices are unchanged: E is a [0, ∞]-valued integral
  against a measure μ averaged over particles, τ⁻¹ is (ofReal(T/N))⁻¹ (∞ only when T ≤ 0), and
  squared norms are coordinate sums. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.TrainBatch.loss f1f8942aed68ab2e5f2013ce06cc5524 by=claude-auditor source=B:sec9:heldout-loss@f427370b5b69888dbccb201755e042daf5e82e63a52edfc11cfb19a83de25249 -->

* `APosteriori.contErr` (`B:def:Dc`). B:def:Dc (body.tex 827-840, Definition 6.1)
  defines Dc as the max over i<N of one sup over the closed cell [tᵢ,tᵢ₊₁] of
  𝔼|X̂ᵢ−X_t|²+𝔼|Ŷᵢ−Y_t|², plus the terminal terms at node N against X_T, Y_T, plus ∑ᵢ 𝔼∫ over the
  cell of |Ẑᵢ−Z_t|²_F+‖Ûᵢ−U_t‖²_{L²(ν)}, plus 𝔼|M̂_N|². `contErr` has exactly these terms on the
  grid tᵢ=iT/N, with a single sup of the sum, closed cells, the Frobenius and L²(ν) norms through
  `zMat` and `uFib`, and the sum over components of 𝔼|M̂^c_N|². Only the closing sentence changed:
  the last term is now called the squared L² error of the candidate's orthogonal-martingale
  component against the counterpart 0. That is still 𝔼|M̂_N|², so the verdict is unchanged. The
  representation choices are as before: values in [0,∞], the candidate in coordinates, the time
  integrals over closed cells, and `uFib` equal to 0 off L²(ν), which is a null set for U in H²_N.
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.contErr 024df5d2d23de1e6bdee2f17fa8cabba by=claude-auditor source=B:def:Dc@d7c3061939001a901470c20c291ebe8e29b2a43ad1f260ea7173ffa2f8b8d751 -->

* `APosteriori.gridPt` (`B:eq:dbwd`, `B:eq:dfwd`). B:eq:dfwd and B:eq:dbwd (body.tex
  329-359) share one passage. It fixes the uniform grid π={tᵢ:=iτ}, i=0,…,N, with τ:=T/N, states the
  forward-Euler scheme for i=0,…,N−1, and evaluates the coefficients at the nodes tᵢ with the law
  μ̄ᵢ of the node tuple. `gridPt T N i` is i·(T/N), the node tᵢ of this grid: t₀=0, t_N=T, and
  consecutive nodes are τ apart. The revision only re-typesets the display of the node evaluations,
  moving the definition of μ̄ᵢ above ψᵢ and hᵢ(e) and saying "grid nodes". The nodes are unchanged,
  so the verdict stands. The Lean junk values lie outside the paper's range: at N=0, T/0=0 puts
  every node at 0 where the paper takes N≥1, and indices i>N give nodes beyond T, which the scheme
  never uses. Verdict: faithful.
  <!-- def-review: APosteriori.gridPt ec0979baedac5e59e16cf05cacc9e0f7 by=claude-auditor source=B:eq:dbwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf source=B:eq:dfwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf -->

* `APosteriori.levyL2GridDriversEnl` (`B:eq:dbwd`, `B:eq:dfwd`). B:eq:dfwd and
  B:eq:dbwd (body.tex 329-359) set the uniform grid tᵢ=iτ, τ=T/N, and drive the scheme by the
  increments ΔWᵢ and ∫_E · ΔÑᵢ over each cell, read on the standing enlarged basis of §2.1.
  `levyL2GridDriversEnl` takes a Lévy driver (a d-dimensional Brownian motion and an independent
  Poisson random measure of intensity dt ν(de), ν σ-finite) and an initial σ-algebra 𝒢₀ independent
  of it. Its node σ-algebras are the usual augmentation `enlJoint` at the nodes iτ, and its step at
  node i is the L² extension of the cell map over (iτ,(i+1)τ] to square-integrable node-measurable
  integrands. The revision only re-typesets the node evaluations of the coefficients and the law
  μ̄ᵢ; the drivers are unchanged, so the verdict stands. The representation choices are as before:
  the grid is given by τ>0 and the step count, with τ=T/N as the instance; increments are scalar per
  output coordinate through `integrandCoordEquiv`; and the step records the isometry and
  orthogonality of the genuine increment. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.levyL2GridDriversEnl 2b04e66632c6e5f83ef800d8a28fdb63 by=claude-auditor source=B:eq:dbwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf source=B:eq:dfwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Dpi` (`B:eq:Dpi`, `B:sec3:Spi`). B:eq:Dpi (body.tex 23-48)
  defines Dπ = maxᵢ≤N E|δXᵢ|² + maxᵢ≤N E|δYᵢ|² + ∑_{i<N} τ(E|δZᵢ|²_F + E‖δUᵢ‖²_{L²(ν)}) + E|δM_N|²,
  with τ=T/N. B:sec3:Spi (body.tex 439-458) indexes X, Y, M by i≤N and Z, U by i<N, defines the norm
  of 𝒮_π, and notes that max_i E|M_i|² = E|M_N|² for admissible M. `HVecCand.Dpi` is the sup' over
  Fin (N+1) of ∑ₐ E(δX_{a,k})² and the same for Y, plus ∑_{i:Fin N} D.τ ∑_c E‖δZ_{c,i}‖², plus ∑_c
  E(δM_{c,N})². By `Dpi_eq_fst_add_snd` the integrand term is E|δZᵢ|²_F + E‖δUᵢ‖². The revision says
  "uniform grid, tᵢ=iτ" and moves the index ranges into the definition of 𝒮_π, where they match the
  Fin types, so the verdict stands. The representation choices are as before: squared norms as
  coordinate sums, (Z,U) paired in ℝᵈ ⊕₂ L²(ν) per row, the weight being the drivers' τ (T/N in
  every instance), and square integrability from the structure. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Dpi 6bf4d69a3da6b15ac324193278c37387 by=claude-auditor source=B:eq:Dpi@f013503896b8ec367cbbeeae01ca3f8e7348881758a6450c65fcc4509d9dc38f source=B:sec3:Spi@f0c12060c44e02bfafc1a9e6decca72d6529acaefba23c3de3196d63e65695c5 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.Epi` (`B:def:Epi`, `B:eq:intro-epi`,
  `B:sec3:candidate-evaluation`, `B:sec9:heldout-loss`). B:def:Epi (body.tex 577-589) and
  B:eq:intro-epi (51-54) define Eπ = E|r₀ˣ|² + E|r_Tʸ|² + max_{i<N} E|Cᵢˣ|² + max_{i<N} E|Cᵢʸ|²,
  with sums over j=0..i and the signs as printed. B:sec3:candidate-evaluation (568-575) requires any
  candidate in 𝒮_π and the coefficients evaluated at its own law μ̂ᵢ. B:sec9:heldout-loss
  (2212-2218) says the own-law Eπ also detects forward defects. `HVecCand.Epi` sums
  ∑ₐE(X_{a,0}−ξ₀ₐ)², ∑_c E(Y_{c,N}−g(X_N, Law X_N)_c)², and sup' over Fin N of ∑E(resX)² and
  ∑E(resY)². Here `cum … i.succ` sums j≤i, and `evalB`/`evalS`/`evalF` read C at tⱼ, the node state
  and `lawP2` of the candidate's own tuple. resX is the forward-defect term. The revision rewords
  the candidate-evaluation sentences and the held-out comparison; the content is unchanged, so the
  verdict stands. The representation choices are as before: coordinate sums, the node times from
  (T,N) with the weight D.τ=T/N, and Lean junk values that are unreachable in 𝒮_π under (2.3).
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.Epi a7f7ee61e5ea851a63d6b8aed4cc89c4 by=claude-auditor source=B:def:Epi@e11b8fe2d2979a9d09203fbdd6de9c0403120bfaa1df43bc483beeb135ad6790 source=B:eq:intro-epi@cc34a5faed942e1ddb1fb77307609e7939a0112c04d5b3fb49f90db29b316388 source=B:sec3:candidate-evaluation@9d4b0581dcf51753e9587f2e5888190f7c24ea286dd83154d1765399d618d6c4 source=B:sec9:heldout-loss@f427370b5b69888dbccb201755e042daf5e82e63a52edfc11cfb19a83de25249 -->

* `APosteriori.CoupledFBSDEJ.HVecCand.toTuple` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 568-575) takes any candidate Θ̂=(X̂,Ŷ,Ẑ,Û,M̂) in 𝒮_π, which
  need not solve the Euler scheme, and evaluates the coefficients along Θ̂ at its own law μ̂ᵢ.
  `HVecCand.toTuple` maps a bare candidate to a vector tuple and keeps each channel: X, Y, Z (the
  (Z,U) integrand pair) and M, with its M₀=0, martingale and orthogonality fields. There is no
  reindexing or sign change, and `HVecTuple.cand` inverts it. It sets the tuple's coefficient-value
  fields b, s, f, g to 0, so it imposes no scheme. The evaluations `evalB`/`evalS`/`evalF`/`evalG`
  read only `nodeState` and `xAt` of the tuple and its law, which is the own-law evaluation. The
  revision only re-typesets the sentence into a display and rewords "whether or not it satisfies" as
  "need not satisfy", so the verdict stands. The representation choice is as before: zero
  placeholders for coefficient fields that no paper quantity reads. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.toTuple 525c8cb32cec566a3653a96cb3fb17e0 by=claude-auditor source=B:sec3:candidate-evaluation@9d4b0581dcf51753e9587f2e5888190f7c24ea286dd83154d1765399d618d6c4 -->

* `APosteriori.CoupledFBSDEJ.HVecPert` (`B:sec3:perturbation-norm`). B:sec3:perturbation-norm
  (body.tex 506-511) closes the setup of the perturbed scheme (3.3)-(3.4) (body.tex 494-504). That
  setup has 𝓕_{tᵢ}-measurable square-integrable data χᵢ∈ℝⁿ, γᵢ∈ℝ^{n×d}, ηᵢ∈L²(ν;ℝⁿ), φᵢ∈ℝᵐ and
  ζ∈L²(Ω,𝓕_T;ℝᵐ). The passage itself fixes the order of δ and defines 𝒫. `HVecPert` holds n forward
  records `HFwdPert` (χ_{a,i} real, γ_{a,i} in H, each MemLp 2 and ℱᵢ-measurable) and m backward
  records `HBwdPert` (φ_{c,i} the same; ζ_c MemLp 2 and ℱ_N-measurable). At the Lévy drivers
  H=ℝᵈ⊕₂L²(ν), and γ_{a,i} is row a of γᵢ paired with coordinate a of ηᵢ. The revision rewords the δ
  convention (δXᵢ = X̄ᵢ − X'ᵢ, same order elsewhere) and the name of 𝒫. The structure has no δ or
  norm, so the verdict stands. The representation choices are as before: coordinatewise storage, the
  isometric (γ,η) pairing, pointwise representatives that the scheme sees a.e., and generic drivers.
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert 02853f9d3b6e75680000000000000000 by=claude-auditor source=B:sec3:perturbation-norm@ecbaf1c044ce86e107668d999a38837cda9739f801296bc4c5034a51ae6fd56c -->

* `APosteriori.CoupledFBSDEJ.HVecPert.normSq` (`B:sec3:perturbation-norm`).
  B:sec3:perturbation-norm (body.tex 506-511) defines the squared perturbation norm 𝒫 =
  ∑_{i=0}^{N-1} τ E[|χᵢ|² + |γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)} + |φᵢ|²], with no terminal term.
  `HVecPert.normSq` is ∑_{i:Fin N} D.τ · pnode i. Here pnode i = ∑ₐ‖χ_{a,i}‖²_{L²(P)} + ∑ₐ
  E‖γ_{a,i}‖²_H + ∑_c‖φ_{c,i}‖²_{L²(P)}. At the Lévy drivers H=ℝᵈ⊕₂L²(ν), so the middle term is
  E[|γᵢ|²_F + ‖ηᵢ‖²_{L²(ν)}], and D.τ=T/N. Every datum is MemLp 2, so no expectation takes a junk
  value, and ζ is correctly left out, as the use sites add E|ζ|² separately. The revision rewords
  the δ convention and calls 𝒫 "their squared discrete L²-in-time norm" instead of the "perturbation
  norm". The formula for 𝒫 is unchanged, so the verdict stands. Verdict: faithful.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecPert.normSq dc32d8221309754395e6b68b800d9f68 by=claude-auditor source=B:sec3:perturbation-norm@ecbaf1c044ce86e107668d999a38837cda9739f801296bc4c5034a51ae6fd56c -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.Follows` (`B:eq:dbwd`, `B:eq:dfwd`, `B:eq:pbwd`,
  `B:eq:pfwd`). B:eq:dfwd and B:eq:dbwd (body.tex 329-359) evaluate the scheme's coefficients at the
  grid nodes: ψᵢ = ψ(tᵢ, X̄ᵢ, Ȳᵢ, Z̄ᵢ, Ūᵢ, μ̄ᵢ) for ψ∈{b,σ,f}, hᵢ(e) likewise, with μ̄ᵢ the law of
  the node tuple and terminal value g(X̄_N, Law X̄_N). B:eq:pfwd and B:eq:pbwd (494-506) evaluate
  b′,σ′,h′,f′ along Θ′ at its own law μ′ᵢ. `HVecTuple.Follows` requires the tuple's b, s, f, g
  fields to equal `evalB`, `evalS`, `evalF`, `evalG`: C at `gridPt T N i`, the node state and
  `lawP2` of the node state, and g at (X_N, Law X_N). Applied to Θ′ this is the perturbed
  evaluation. The revision re-typesets the node display, putting μ̄ᵢ first, and rewords the δ
  convention; the evaluations are unchanged, so the verdict stands. The representation choices are
  as before: coordinatewise fields with (σ row a, h coordinate a) through `integrandCoordEquiv`,
  equality everywhere rather than a.s. (a follower always exists), T a parameter matched by the
  drivers' τ=T/N, and the law as `lawP2` of the L² node state. Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.Follows f3cf380e467350bf0000000000000000 by=claude-auditor source=B:eq:dbwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf source=B:eq:dfwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf source=B:eq:pbwd@214cf40a5e8d5cdedcd71372b9778f74d86221315b8092c7c29eaac4d57efd6d source=B:eq:pfwd@214cf40a5e8d5cdedcd71372b9778f74d86221315b8092c7c29eaac4d57efd6d -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme` (`B:eq:pbwd`, `B:eq:pfwd`). B:eq:pfwd and
  B:eq:pbwd (body.tex 494-506) require Θ′∈𝒮_π to solve, for i<N, ΔX′ᵢ = b′ᵢτ + σ′ᵢΔWᵢ + ∫h′ᵢΔÑᵢ +
  χᵢτ + γᵢΔWᵢ + ∫ηᵢΔÑᵢ and ΔY′ᵢ = −f′ᵢτ + Z′ᵢΔWᵢ + ∫U′ᵢΔÑᵢ + ΔM′ᵢ + φᵢτ, with Y′_N = g(X′_N, Law
  X′_N) + ζ and adapted square-integrable data. Coefficients are evaluated along Θ′ at its own law.
  `IsPerturbedScheme` asks every forward coordinate to satisfy X_{i+1} = X_i + τ(b_i+χ_i) +
  I_i(s_i+γ_i) a.e. It asks every backward coordinate to satisfy Y_{i+1} = Y_i − τ(f_i−φ_i) +
  I_i(Z_i) + ΔM_i and Y_N = g + ζ a.e. By linearity of I_i, this is the printed vector scheme. The
  revision only rewords the δ sentence that follows the display, so the verdict stands. The
  representation choices are as before: a conjunction of coordinate relations, coefficient fields
  tied to the own law by `Follows` (assumed beside it in Proposition 3.5), increments through the L²
  cell step, and data measurability carried by `HVecPert`. Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsPerturbedScheme 27273a8711f3bddb0000000000000000 by=claude-auditor source=B:eq:pbwd@214cf40a5e8d5cdedcd71372b9778f74d86221315b8092c7c29eaac4d57efd6d source=B:eq:pfwd@214cf40a5e8d5cdedcd71372b9778f74d86221315b8092c7c29eaac4d57efd6d -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme` (`B:eq:dbwd`, `B:eq:dfwd`). B:eq:dfwd and
  B:eq:dbwd (body.tex 329-359) define the exact discrete solution. For i=0,…,N−1 it satisfies ΔX̄ᵢ =
  bᵢτ + σᵢΔWᵢ + ∫hᵢΔÑᵢ with X̄₀=ξ₀, and ΔȲᵢ = −fᵢτ + Z̄ᵢΔWᵢ + ∫ŪᵢΔÑᵢ + ΔM̄ᵢ with Ȳ_N = g(X̄_N, Law
  X̄_N), the coefficients evaluated at the grid nodes and the node law. `HVecTuple.IsScheme` asks
  every forward coordinate to satisfy X_{i+1} = X_i + τb_i + I_i(s_i) a.e. It asks every backward
  coordinate to satisfy Y_{i+1} = Y_i − τf_i + I_i(Z_i) + (M_{i+1}−M_i) and Y_N = g a.e. This is the
  printed scheme coordinatewise. The revision only re-typesets the display of the node evaluations,
  so the verdict stands. The representation choices are as before: a conjunction of coordinate
  relations with increments through a.e.-equal representatives. X₀=ξ₀ and the coefficient
  identification (`Follows`) are left out of `IsScheme`, and the propositions meaning "exact
  discrete solution" add both explicitly. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.IsScheme 87fe96b42e7ea1640000000000000000 by=claude-auditor source=B:eq:dbwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf source=B:eq:dfwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalB` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 568-575) takes a candidate Θ̂ in 𝒮_π that need not satisfy
  the Euler scheme, and evaluates b̂ᵢ (with σ̂ᵢ, ĥᵢ, f̂ᵢ) along Θ̂ at its own law μ̂ᵢ = Law(X̂ᵢ, Ŷᵢ,
  Ẑᵢ, Ûᵢ). `HVecTuple.evalB Θ C T i a ω` is `C.b (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ
  (Θ.nodeState i)) a`. That is coordinate a of b at the node tᵢ (not tᵢ₊₁), at the node state (Xᵢ,
  Yᵢ, (Zᵢ, Uᵢ)) ∈ H, and at the law of the whole node tuple in P₂(H). The node state is square
  integrable (`memLp_nodeState`), so `lawP2` is the image measure and never the Dirac junk value.
  The revision only re-typesets the candidate into a display and rewords the scheme clause, so the
  verdict stands. The representation choices are as before: one coordinate of the ℝⁿ-valued drift,
  and the node time through the parameter T, matched to the drivers' τ=T/N by the propositions.
  Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalB ef6fb23f8deb1e5a04f0e0554bdba48f by=claude-auditor source=B:sec3:candidate-evaluation@9d4b0581dcf51753e9587f2e5888190f7c24ea286dd83154d1765399d618d6c4 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalF` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 568–575) defines the estimator for any candidate Θ̂ ∈ 𝒮_π,
  which need not satisfy (3.1)–(3.2), and evaluates b̂_i, σ̂_i, ĥ_i, f̂_i along Θ̂ at its own law
  μ̂_i = Law(X̂_i, Ŷ_i, Ẑ_i, Û_i), at the node t_i (Convention 3.1). evalF i c ω is coordinate c of
  f(gridPt T N i, Θ_i(ω), lawP2 μ Θ_i), with gridPt T N i = i·(T/N), Θ_i = nodeState i (the four
  channels at node i, M excluded) and lawP2 the image law μ.map Θ_i, Θ_i being square integrable.
  The candidate enters through toTuple, with no scheme hypothesis. The revision only re-set the
  passage (Θ̂ displayed; "need not satisfy the discrete Euler scheme" for "whether or not it
  satisfies the discrete scheme"): same meaning. Representation choices stand: coordinatewise
  output, lawP2's Dirac branch unreachable here, the max-norm product TupleH, T explicit. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalF ebc4dc6ceb82f33ab6785977b1edff47 by=claude-auditor source=B:sec3:candidate-evaluation@9d4b0581dcf51753e9587f2e5888190f7c24ea286dd83154d1765399d618d6c4 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.evalS` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 568–575) defines the estimator for any candidate Θ̂ ∈ 𝒮_π,
  which need not satisfy (3.1)–(3.2), and evaluates b̂_i, σ̂_i, ĥ_i, f̂_i along Θ̂ at its own law
  μ̂_i = Law(X̂_i, Ŷ_i, Ẑ_i, Û_i), at the node t_i (Convention 3.1). evalS i a ω is coordinate a,
  under the isometry integrandCoordEquiv, of (σ, h)(gridPt T N i, Θ_i(ω), lawP2 μ Θ_i): the pair
  (row a of σ̂_i, coordinate a of ĥ_i) in ℝᵈ ⊕₂ L²(ν), with t_i = i·(T/N), Θ_i = nodeState i and
  lawP2 the image law μ.map Θ_i. The candidate enters through toTuple. The revision only re-set the
  passage (Θ̂ displayed; "need not satisfy the discrete Euler scheme" for "whether or not it
  satisfies the discrete scheme"): same meaning. Representation choices stand: per-coordinate
  storage of (σ, h), ℝ^{n×d} as EuclideanSpace on index pairs, lawP2's Dirac branch unreachable,
  max-norm TupleH, T explicit. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.evalS faf457932757e4d6d21c05aaa963ad9d by=claude-auditor source=B:sec3:candidate-evaluation@9d4b0581dcf51753e9587f2e5888190f7c24ea286dd83154d1765399d618d6c4 -->

* `APosteriori.CoupledFBSDEJ.HVecTuple.nodeState` (`B:sec3:candidate-evaluation`).
  B:sec3:candidate-evaluation (body.tex 568–575) evaluates the coefficients along the candidate Θ̂ ∈
  𝒮_π, which need not satisfy (3.1)–(3.2), at its own law μ̂_i = Law(X̂_i, Ŷ_i, Ẑ_i, Û_i): the node
  state is (X̂_i, Ŷ_i, Ẑ_i, Û_i) ∈ ℋ at node i, M excluded. nodeState i ω = (X_i, Y_i, Z_i, U_i)(ω)
  at the same index and ω, (Z_i, U_i) reassembled from the per-coordinate integrands by the inverse
  of integrandCoordEquiv, defined for i < N where Z_i and U_i exist; the candidate enters through
  toTuple. The revision only re-set the passage (Θ̂ displayed; "need not satisfy the discrete Euler
  scheme" for "whether or not it satisfies the discrete scheme"): same meaning. Representation
  choices stand: TupleH is a Lean product normed by the maximum of the channel norms, not the
  Hilbert norm of ℋ, which changes neither the point nor its law; ℝ^{m×d} is EuclideanSpace on index
  pairs. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecTuple.nodeState 075d5169acd54249fffff1b9062fe3a7 by=claude-auditor source=B:sec3:candidate-evaluation@9d4b0581dcf51753e9587f2e5888190f7c24ea286dd83154d1765399d618d6c4 -->

* `MVFBSDEJ.Law.lawP2` (`B:sec2:basis`, `B:sec2:difference-notation`). B:sec2:basis (body.tex
  131–152) uses Law for μ_t = Law(Θ_t) and, now explicitly, μ⁻_s := Law(Θ⁻_s) of Θ⁻_s = (X_{s−},
  Y_{s−}, Z_s, U_s) (lines 150–152; formerly "predictable law μ⁻_s"); B:sec2:difference-notation
  (216–242) uses it for the induced terminal laws ρ = Law(X_T), ρ′ = Law(X′_T) of X_T ∈ L²(Ω, ℱ_T;
  ℝⁿ) (237–238). lawP2 P Θ is the image measure P.map Θ under the base probability when Θ is square
  integrable, and δ₀ otherwise; the branch condition is exactly membership in L²(Ω; F), so on the
  passages' square-integrable arguments it is the paper's Law. The explicit Law(Θ⁻_s) agrees with
  it; the other changes (the ℱ₀ sentence, citation layout, measurability sentences) do not bear on
  the law map. Representation choices kept: a total map with a Dirac junk value off L² (reached in
  continuous time only on a dt-null set of times, where §2.2 reads law flows dt-a.e.). Verdict:
  faithful with representation choices.
  <!-- def-review: MVFBSDEJ.Law.lawP2 ed84cd1114f294f90f45b5f95750d4cf by=claude-auditor source=B:sec2:basis@994e07410a699051305041da0a649d017f1d069650ddd87b6a6b12fee4e59468 source=B:sec2:difference-notation@b523e7f80b326e5f4746c98c5a18b0641c48f71425634e4cb61d0de303c3908c -->

* `APosteriori.PaperSpec.ContinuousSolution` (`B:eq:mvfbsdej`, `B:sec2:solution-class`).
  B:eq:mvfbsdej (body.tex 8–21) is system (1.1): b, σ, f at (Θ_s, μ_s), h at the predictable tuple
  Θ⁻_s and μ⁻_s, terminal value g(X_T, Law X_T); B:sec2:solution-class (191–203, unchanged) asks for
  a solution in 𝒮 = S² × S² × ℍ²_W × ℍ²_N with sup_t E|V_t|² bounds. ContinuousSolution is ∃ γ,
  SolutionSEnl: PaperWeakSolution over the enlarged filtration with both sup_t E bounds, the
  identities at every t ∈ [0, T] on one full-measure set, b, σ, f at tupleAt and its lawP2, γ
  representing h at the left-limit tuple and its law, g at X_T and its law. The revision reworded
  the lead-in and now says U_t is an L²(ν)-valued random variable: U is stored pointwise in the
  mark, square integrable dt⊗dP-a.e. by its finite energy and lifted by uLift, agreeing up to the
  null sets §2.2 allows. Representation choices as before: coordinates, existential γ, admissibility
  fields, càdlàg encoding. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.ContinuousSolution 3220c6ff72b9eb824e24c66c984ccbe2 by=claude-auditor source=B:eq:mvfbsdej@874d28d8527c19cf1587050283560e38df7c03f89fed8b6b25d587beca16d030 source=B:sec2:solution-class@1ce2ea72e18ca183186de067fd3e04e9c65e7bd6ec8a00a119a575a53c9d88b4 -->

* `APosteriori.PaperSpec.DiscreteSolution` (`B:eq:dbwd`, `B:eq:dfwd`). B:eq:dfwd and B:eq:dbwd
  pin the same passage (body.tex 329–359): the grid t_i = iτ, τ = T/N; the exact solution in 𝒮_π
  with the orthogonal martingale M; (3.1)–(3.2) with X_0 = ξ₀ and Y_N = g(X_N, Law X_N); ψ_i, h_i at
  (t_i, X_i, Y_i, Z_i, U_i) and the solution's own law μ_i = Law(X_i, Y_i, Z_i, U_i).
  DiscreteSolution is IsScheme ∧ Follows C T ∧ X_{a,0} = ξ₀_a a.s., for an HVecTuple over
  levyL2GridDriversEnl with step T/N: the Euler relations a.s. on every coordinate, the coefficient
  values equal to the evaluations at gridPt T N i, nodeState i and its lawP2 (g at X_N and its law),
  with 𝒮_π membership and admissible M carried by the structure. The revision only re-set the
  display (μ_i defined first); no definition changed. Representation choices kept: coordinatewise
  halves, coefficient values tied by Follows, unconditional orthogonality of ΔM, equivalent to the
  printed conditional identities. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.DiscreteSolution 519db5cc57109103c5cbb4ad21be4b05 by=claude-auditor source=B:eq:dbwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf source=B:eq:dfwd@3c28fec8466da1a0f2c24094a4459d7ea8eff268d857486aa417b2a598c65ccf -->

* `MVFBSDEJ.WellPosedness.Enlarged.enlJoint` (`B:sec2:basis`). B:sec2:basis (body.tex 131–152)
  fixes the standing filtration at lines 137–139: the usual augmentation of the filtration generated
  by W, N and an independent initial σ-algebra ℱ₀, on which Assumptions 2.2–2.5 are imposed (line
  143). enlJoint 𝒢₀ D h𝒢₀ is augFiltration of the right-continuous version of initJoint (t ↦ σ(W, N
  up to t) ⊔ 𝒢₀), frozen before time 0 and augmented by the P-null sets: the usual augmentation, 𝒢₀
  playing ℱ₀. The revision rewrote the sentence ("This filtration is…"; ℱ₀ carries "any auxiliary
  randomness used to construct the candidate, including random initialisation and training or
  regression samples") and split the predictable-representation sentence; neither changes which
  filtration is meant. Representation choices kept: ℝ-indexed, frozen before 0; right limit then
  augmentation by the null sets of the ambient σ-algebra; 𝒢₀ arbitrary, its independence the
  hypothesis hind₀; Poisson generators all measurable subsets of (−∞, t] × E. Verdict: faithful with
  representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.enlJoint c9ac55281f8264f87e82c4bf9bff8a94 by=claude-auditor source=B:sec2:basis@994e07410a699051305041da0a649d017f1d069650ddd87b6a6b12fee4e59468 -->

* `MVFBSDEJ.WellPosedness.Enlarged.initJoint` (`B:sec2:basis`). B:sec2:basis (body.tex 131–152)
  fixes the standing filtration at lines 137–139: the usual augmentation of the filtration generated
  by W, N and an independent initial σ-algebra ℱ₀. initJoint 𝒢₀ D h𝒢₀ = D.filtration ⊔ const 𝒢₀ is
  the un-augmented generator t ↦ σ(W_s, N on (−∞, s] × E : s ≤ t) ⊔ 𝒢₀, whose usual augmentation
  enlJoint takes; it keeps 𝒢₀ at every time and only driver information up to t. The revision
  rewrote the sentence ("This filtration is…"; ℱ₀ carries "any auxiliary randomness used to
  construct the candidate, including random initialisation and training or regression samples") and
  split the predictable-representation sentence; neither changes the generated filtration.
  Representation choices kept: ℝ-indexed, only t ≥ 0 used; 𝒢₀ an arbitrary sub-σ-algebra whose
  independence from the driver is the hypothesis hind₀ of the statements; the augmentation is left
  to enlJoint. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Enlarged.initJoint c9ac55281f8264f86774558053262866 by=claude-auditor source=B:sec2:basis@994e07410a699051305041da0a649d017f1d069650ddd87b6a6b12fee4e59468 -->

* `MVFBSDEJ.WellPosedness.Spec.Assumption23` (`B:ass:lip`, `B:sec2:difference-notation`).
  B:ass:lip (unchanged) requires L ≥ 0 with, for dt-a.e. t ∈ [0, T] and every pair of 𝒟_t, a.s. |δb|
  + |δσ|_F + ‖δh‖ + |δf| ≤ L(|δX| + |δY| + |δZ|_F + ‖δU‖ + W₂(μ, μ′)), and |δg_T| ≤ L(|δX_T| + W₂(ρ,
  ρ′)) for X_T, X′_T ∈ L²(Ω, ℱ_T; ℝⁿ). B:sec2:difference-notation (body.tex 216–242) supplies 𝒟_t,
  the single null set of times, and δΘ, δψ, δh(e), δX_T, δg_T with ρ = Law(X_T). Assumption23 is 0 ≤
  L, LipInterior (∀ᵐ t, then all pairs of diagonalInputs, a.s., with w2H on P₂(ℋ)) and LipTerminal
  (strongly ℱ_T-measurable square-integrable X_T, X′_T, laws by lawP2, w2P on P₂(ℝⁿ)), one L for
  both. The revision rewrote only the measurability sentences (lines 221–223), another claim, which
  bear on no field here. Representation choices kept: "there is L" as a parameter with a
  nonnegativity field; L² elements as strongly measurable representatives. Verdict: faithful with
  representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption23 5ad9199da021d4760000000000000000 by=claude-auditor source=B:ass:lip@b8f8011d64ebc530c32dbccf91a17ab0a565b6b0fd7c12eda5bada97aff51ffd source=B:sec2:difference-notation@b523e7f80b326e5f4746c98c5a18b0641c48f71425634e4cb61d0de303c3908c -->

* `MVFBSDEJ.WellPosedness.Spec.Assumption25` (`B:ass:mono`, `B:sec2:difference-notation`).
  B:ass:mono (unchanged) requires, for all X_T, X′_T ∈ L²(Ω, ℱ_T; ℝⁿ), E⟨δg_T, GδX_T⟩ ≥ αE|GδX_T|²;
  for dt-a.e. t and all pairs of 𝒟_t the interior inequality in expectation with −β₁E[|G*δY|² +
  |G*δZ|²_F + ‖G*δU‖²] − β₂E|GδX|²; and α, β₁, β₂ ≥ 0, α + β₁ > 0, β₁ + β₂ > 0, β₁ > 0 if m < n, α,
  β₂ > 0 if m > n. B:sec2:difference-notation (body.tex 216–242) supplies 𝒟_t, the single null set
  and the differences, with ρ = Law(X_T). Assumption25 has the terminal inequality over strongly
  ℱ_T-measurable square-integrable inputs with lawP2 laws, the interior Mono27At for a.e. t outside
  the pair quantifier, and Constants with exactly those sign and rank clauses. The revision rewrote
  only the measurability sentences (lines 221–223), which no field here states. Representation
  choices kept: G, α, β₁, β₂ as parameters; integrability of both pairings required explicitly; L²
  elements as strongly measurable representatives. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Assumption25 a0fc1ba9071e126c0000000000000000 by=claude-auditor source=B:ass:mono@458c704c50984b796906ae68737de457547bce62e9f2e88ec0a742d4f7b0d280 source=B:sec2:difference-notation@b523e7f80b326e5f4746c98c5a18b0641c48f71425634e4cb61d0de303c3908c -->

* `MVFBSDEJ.WellPosedness.Spec.JointBorel` (`B:sec2:coefficients`). B:sec2:coefficients
  (body.tex 168–186) gives b, σ, h, f on [0, T] × ℋ × P₂(ℋ) with values in ℝⁿ, ℝ^{n×d}, L²(ν; ℝⁿ),
  ℝᵐ and g on ℝⁿ × P₂(ℝⁿ), and says all five are deterministic jointly Borel functions of their
  displayed arguments (lines 179–180). JointBorel asks each of b, σ, h, f, uncurried, to be
  measurable from the Borel σ-algebra of [0, T] × ℋ × P₂(ℋ), P₂(ℋ) with the Hilbert-norm W₂
  topology, to the Borel σ-algebra of its target (L²(ν; ℝⁿ) for h), and g measurable from the Borel
  σ-algebra of ℝⁿ × P₂(ℝⁿ) with W₂. The revision deleted the gloss "randomness enters only through
  the inputs"; determinism is carried by the coefficient maps having no sample argument, and the
  Borel requirement JointBorel states is unchanged, so the earlier verdict stands. Verdict:
  faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.JointBorel 6f73c7a1734b55b30000000000000000 by=claude-auditor source=B:sec2:coefficients@96761056bcf0adf1b21fd4379c0a9b3493e656afffcd00790ccdd2c0645426bb -->

* `MVFBSDEJ.WellPosedness.Spec.LipInteriorAt` (`B:sec2:difference-notation`).
  B:sec2:difference-notation (body.tex 216–242) evaluates interior differences between pairs of 𝒟_t
  (216–217) and defines δΘ by channels and δψ = ψ(t, Θ, μ) − ψ(t, Θ′, μ′), δh(e) likewise (228–234);
  the inequality itself is that of B:ass:lip. LipInteriorAt ℱ P t L C quantifies over p, p′ ∈
  diagonalInputs at t (strongly ℱ_t-measurable, square integrable, second component lawP2 of the
  first), and states a.s. ‖δb‖ + ‖δσ‖ + ‖δh‖ + ‖δf‖ ≤ L(‖δX‖ + ‖δY‖ + ‖δZ‖ + ‖δU‖ + w2H(μ, μ′)), the
  coefficients at t, the Frobenius norm as the Euclidean norm on Fin n × Fin d, the L²(ν) norm on δh
  and δU, and the Hilbert-norm W₂ on P₂(ℋ). The revision rewrote only the measurability sentences
  (lines 221–223: b, σ, f along an admissible progressively measurable tuple, h along the
  predictable Θ⁻), which concern evaluations along processes, not this fixed-time condition. The
  verdict is unchanged. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipInteriorAt 5ad9199da021d476f2be26fbc20e44ad by=claude-auditor source=B:sec2:difference-notation@b523e7f80b326e5f4746c98c5a18b0641c48f71425634e4cb61d0de303c3908c -->

* `MVFBSDEJ.WellPosedness.Spec.LipTerminal` (`B:sec2:difference-notation`).
  B:sec2:difference-notation (body.tex 216–242) defines, for X_T, X′_T ∈ L²(Ω, ℱ_T; ℝⁿ), the induced
  terminal laws ρ = Law(X_T), ρ′ = Law(X′_T), δX_T = X_T − X′_T and δg_T = g(X_T, ρ) − g(X′_T, ρ′)
  (lines 236–242); the bound itself is the terminal clause of B:ass:lip. LipTerminal ℱ P T L g
  quantifies over strongly ℱ_T-measurable square-integrable X_T, X′_T, uses their laws lawP2 P X_T
  (the image laws), and states a.s. ‖g(X_T, ρ) − g(X′_T, ρ′)‖ ≤ L(‖X_T − X′_T‖ + w2P(ρ, ρ′)), with
  the Wasserstein distance of the Euclidean norm on P₂(ℝⁿ). The revision rewrote only the
  measurability sentences (lines 221–223) about evaluations of b, σ, f and h along processes, which
  do not concern the terminal datum; the definitions of δX_T, δg_T and ρ, ρ′ are unchanged. The
  verdict is unchanged. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.LipTerminal ba56bc4929aee90fc20042d257c95726 by=claude-auditor source=B:sec2:difference-notation@b523e7f80b326e5f4746c98c5a18b0641c48f71425634e4cb61d0de303c3908c -->

* `MVFBSDEJ.WellPosedness.Spec.Mono27At` (`B:sec2:difference-notation`).
  B:sec2:difference-notation (body.tex 216–242) evaluates interior differences between pairs of 𝒟_t
  and defines δΘ, δψ and δh(e) at the time t (lines 216–234); the inequality is the interior one of
  B:ass:mono. Mono27At ℱ P t G β₁ β₂ C quantifies over p, p′ ∈ diagonalInputs at t and states that
  the pairing27 integrand at (p.1 ω, p′.1 ω, p.2, p′.2) is integrable and its expectation is at most
  −β₁E[|GᵀδY|² + |GᵀδZ|²_F + ‖GᵀδU‖²] − β₂E|GδX|², with GᵀδZ by the Kronecker Gᵀ ⊗ I_d and GᵀδU
  markwise. The revision rewrote only the measurability sentences (lines 221–223) about evaluations
  along processes, which bear on no part of this fixed-time condition. Representation choice kept:
  integrability of the pairing is required explicitly, which the printed expectation presupposes and
  which holds for L² inputs under the interior Lipschitz bound. Verdict: faithful with
  representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.Mono27At f8eb12ff2eed71b8d19f4b54d2691948 by=claude-auditor source=B:sec2:difference-notation@b523e7f80b326e5f4746c98c5a18b0641c48f71425634e4cb61d0de303c3908c -->

* `MVFBSDEJ.WellPosedness.Spec.pairing27` (`B:sec2:difference-notation`).
  B:sec2:difference-notation (body.tex 216–242) fixes θ as a point of ℋ and Θ as a random tuple
  (217–219) and defines δΘ by channels, δψ = ψ(t, Θ, μ) − ψ(t, Θ′, μ′) for ψ ∈ {b, σ, f} and δh(e) =
  h(t, Θ, e, μ) − h(t, Θ′, e, μ′) (228–234), the terms of the interior pairing of B:ass:mono.
  pairing27 G C t θ θ′ μ μ′ is ⟨δb, GᵀδY⟩ + ⟨δσ, GᵀδZ⟩_F + ⟨−δf, GδX⟩ + ∫_E⟨δh(e), GᵀδU(e)⟩ν(de) at
  points θ, θ′ and laws μ, μ′, with the printed signs, the Frobenius pairing as the Euclidean inner
  product on Fin n × Fin d, GᵀδZ by the Kronecker Gᵀ ⊗ I_d, and the mark integral of two L²(ν)
  functions; Mono27At composes it with a pair of 𝒟_t. The revision rewrote only the measurability
  sentences (lines 221–223), which do not bear on this pointwise expression. Verdict: faithful.
  <!-- def-review: MVFBSDEJ.WellPosedness.Spec.pairing27 3951ca541ad316db35cf5a08ab3dce91 by=claude-auditor source=B:sec2:difference-notation@b523e7f80b326e5f4746c98c5a18b0641c48f71425634e4cb61d0de303c3908c -->

* `MVFBSDEJ.WellPosedness.System.Coeffs` (`B:sec2:coefficients`). B:sec2:coefficients (body.tex
  168-186) lets the interior coefficients depend on the law of the full tuple on H = R^n x R^m x
  R^{m x d} x L^2(nu; R^m) and lists b, sigma, h, f : [0,T] x H x P_2(H) -> R^n, R^{n x d}, L^2(nu;
  R^n), R^m and g : R^n x P_2(R^n) -> R^m, deterministic and jointly Borel, h read pointwise through
  a representative. Coeffs has exactly these five fields and no sample argument; joint Borel
  measurability is the separate JointBorel, which the statements assume. The only change deletes
  "randomness enters only through the inputs", a gloss on "deterministic", which stays and which
  Coeffs meets. The choices stand: real time of which only [0,T] enters, sigma on index pairs
  (Frobenius norm), h as an L^2(nu) class whose pointwise reading is a representative, laws in P2 of
  TupleH's max norm (the same set as P_2(H)). Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.Coeffs fd49e3c7112f41550000000000000000 by=claude-auditor source=B:sec2:coefficients@96761056bcf0adf1b21fd4379c0a9b3493e656afffcd00790ccdd2c0645426bb -->

* `MVFBSDEJ.WellPosedness.System.TupleH` (`B:sec2:basis`). B:sec2:basis (body.tex 131-152) names
  TupleH for the values of a solution (lines 145-149): X_t in R^n, Y_t in R^m, Z_t in R^{m x d}, U_t
  in L^2(nu; R^m), with L^2(nu; R^m) separable for a sigma-finite, countably generated mark space
  (lines 134-135). TupleH is the iterated product of EuclideanSpace on Fin n, Fin m, Fin m x Fin d
  (Frobenius norm) and the R^m-valued a.e.-class space Lp 2 nu. The changes reword the role of F_0
  and the citation of the predictable representation property (lines 137-142) and write mu_s^- :=
  Law(Theta_s^-) for "predictable law mu_s^-" (line 151); none concerns the value space. The choices
  stand: the maximum of the channel norms instead of the Hilbert norm of section 2.3 (within a
  factor 2, same P_2 set), and the product sigma-algebra with Borel L^2, equal to Borel(H) under the
  passage's countable generation. Verdict: faithful with representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.TupleH fd49e3c7112f415532925681da98a93f by=claude-auditor source=B:sec2:basis@994e07410a699051305041da0a649d017f1d069650ddd87b6a6b12fee4e59468 -->

* `MVFBSDEJ.WellPosedness.System.leftLimProc` (`B:sec2:basis`). B:sec2:basis (body.tex 131-152)
  names leftLimProc for Theta_s^- = (X_{s-}, Y_{s-}, Z_s, U_s) (line 151): left limits of state and
  value, the integrands unchanged. leftLimProc X i s omega is Mathlib's Function.leftLim of the path
  r -> X_i(r, omega) at s: the limit along r < s where it exists, X_i(s, omega) otherwise. Line 151
  now defines mu_s^- := Law(Theta_s^-) where it said "predictable law mu_s^-"; the statements take
  exactly that law, lawP2 of tupleAt nu (leftLimProc X) (leftLimProc Y) Z U s (the law when square
  integrable), so the change makes explicit what the earlier reading compared against. The F_0
  rewording does not concern this definition. The choices stand: the fallback value only on the null
  set of paths without left limits, and at s = 0 a value from r < 0 instead of X_{0-} = X_0, a
  Lebesgue-null time in the dt-a.e. identities where Theta^- enters. Verdict: faithful with
  representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.leftLimProc 9171262935c3b1fde4f555261cd0b9ba by=claude-auditor source=B:sec2:basis@994e07410a699051305041da0a649d017f1d069650ddd87b6a6b12fee4e59468 -->

* `MVFBSDEJ.WellPosedness.System.tupleAt` (`B:sec2:basis`). B:sec2:basis (body.tex 131-152)
  names tupleAt for Theta_t = (X_t, Y_t, Z_t, U_t) with law mu_t (line 150), valued in R^n, R^m,
  R^{m x d}, L^2(nu; R^m) (lines 145-149), and, with left-limited X and Y, for Theta_s^- (line 151).
  tupleAt nu X Y Z U s omega is the point of TupleH with the coordinate vectors of X_s and Y_s, the
  entries of Z_s over index pairs (Frobenius norm) and the L^2(nu; R^m) class uLift of e ->
  (U_{k,s}(omega, e))_k. Line 151 now defines mu_s^- := Law(Theta_s^-) instead of naming a
  "predictable law"; the statements use lawP2 of the left-limit tuple, its law when square
  integrable, as written. The F_0 rewording lies outside this definition. The choices stand:
  TupleH's max norm (affecting neither the point nor its law), Z over index pairs, and uLift's value
  0 off L^2(nu), only on a dt x dP-null set for U in the solution class. Verdict: faithful with
  representation choices.
  <!-- def-review: MVFBSDEJ.WellPosedness.System.tupleAt 5c7223a86c8e2dcd94922741f04aaf78 by=claude-auditor source=B:sec2:basis@994e07410a699051305041da0a649d017f1d069650ddd87b6a6b12fee4e59468 -->

* `LevyStochCalc.Driver.LevyDriver` (`B:sec2:basis`). B:sec2:basis (body.tex 131-152) names
  LevyDriver for lines 131-136: a d-dimensional Brownian motion W and a Poisson random measure N on
  [0,T] x E independent of W, with intensity dt nu(de) over a sigma-finite, countably generated mark
  space, and the compensated measure N - dt nu. LevyDriver P d nu bundles a d-dimensional Brownian
  motion with independent components, a Poisson random measure with intensity Lebesgue on [0,
  infinity) times nu (nu sigma-finite as an instance), and the independence of the all-time
  sigma-algebras of W and N. Lines 131-136 are unchanged; the changes reword the F_0 sentences
  (lines 137-142, about the enlarged filtration, not the driver) and define mu_s^- := Law(Theta_s^-)
  (line 151). Countable generation is an instance hypothesis of the statements, the compensated
  measure enters through the compensated integrals built on N, and only [0,T] of the time axis is
  used. Verdict: faithful.
  <!-- def-review: LevyStochCalc.Driver.LevyDriver 62718398086e79200000000000000000 by=claude-auditor source=B:sec2:basis@994e07410a699051305041da0a649d017f1d069650ddd87b6a6b12fee4e59468 -->

* `MVFBSDEJ.PaperSpec.ass_G` (`B:app:rank-closure`, `B:ass:G`, `B:tab:rankgeom`). B:ass:G
  (body.tex 271-285) changed only in layout, the matrix- and L^2(nu)-valued extensions now
  displayed: for G of full rank, s_min(G) > 0, the operator-norm bounds for G and G*, |x|^2 <=
  c_G|Gx|^2 (m >= n), |y|^2 <= c_G|G*y|^2 (n >= m) and, for G* injective, the Frobenius and L^2(nu)
  extensions; ass_G states all of these for every m, n >= 1 and G of rank min(m, n), c_G =
  s_min(G)^{-2}. B:app:rank-closure (appendices.tex 196-200) now defines Case A (n >= m, beta1 > 0,
  G* injective) and Case B (m >= n, alpha, beta2 > 0, G injective); ass_G carries the injectivity,
  as G*y = 0 forces |y|^2 <= 0 when n >= m, and likewise for G when m >= n. B:tab:rankgeom (body.tex
  1810-1812, unchanged): at m = n both kernels are trivial. The constant conditions are other
  clauses. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: MVFBSDEJ.PaperSpec.ass_G ed839d34f480cba1be3399b151b019fa by=claude-auditor source=B:app:rank-closure@9e06f0b3d8e2cdbd22471d9f18412dcf7471b3e72f215bb46b0e936c11227071 source=B:ass:G@fdd3fe11597097350f864c921145411be460c2a036e7dbeeac1e25e83bf8812d source=B:tab:rankgeom@6dd5e6b730f1165b5603f3187542349f3d7b0e35e2811d7ba383d330fcfa47dc -->

* `APosteriori.PaperSpec.app_inventory_admissible` (`B:app:inv-admiss`, `B:ass:offdiag`,
  `B:conv:nodewise`, `B:ssec:lqinv`). B:conv:nodewise (body.tex 367-375) was reworded: the scheme
  evaluates fixed pointwise Borel representatives at the nodes, the dt-a.e. conditions of
  Assumptions 2.3 and 2.5 do not by themselves give those conditions there, the discrete results use
  representatives satisfying the inequalities at every node with constants uniform in the grid, and
  for the benchmark coefficients they hold for every t. For the time-independent inventory
  coefficients the proposition gives Convention31 on every grid with the constants L, 0, min(Q,
  Qbar) of its Assumptions 2.3 and 2.5. The sentence no longer says "time-regular", so the
  CoeffTimeRegular conjunct is more than this passage prints (as the scope note records): a stronger
  conclusion that still implies every printed clause. Unchanged: B:app:inv-admiss (appendices.tex
  1068-1107), B:ass:offdiag (853-862), B:ssec:lqinv (body.tex 1667-1718): cost positivity alone
  gives Assumptions 2.2-2.5 with G = 1, beta1 = 0, beta2 = min{Q, Qbar}, alpha = min{Q_T, Qbar_T},
  and C.1, which the proposition states. Verdict: faithful.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba18109451ad06b2889 by=claude-auditor source=B:app:inv-admiss@46da45298d5cfef544df9c96169fc65100e9c066a48a64067932c469b97cd338 source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

* `APosteriori.PaperSpec.app_rank_floor` (`B:app:rank-closure`, `B:app:rank-floor`).
  B:app:rank-floor (appendices.tex 209-219) sets mu_star = beta1 (n > m), min{alpha, beta2} (m > n),
  max{beta1, min{alpha, beta2}} (n = m, the larger floor) and says Case B is invoked only with alpha
  > 0; the change drops the Case labels from the first two rows. B:app:rank-closure (196-200) now
  defines Case A as n >= m with beta1 > 0 and Case B as m >= n with alpha, beta2 > 0. The
  proposition assumes exactly Assumption 2.5's sign and rank conditions, writes mu_star as the
  display's case split, and concludes mu_star > 0, alpha > 0 when m > n, and alpha > 0 when n = m
  with beta1 <= min{alpha, beta2}: every use of min{alpha, beta2} as the floor. The choices stand:
  bare dimensions with G abstracted (injectivity is ass_G's), ties at n = m counted for Case B.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_rank_floor ed839d34f480cba1dbe292bc88ca3149 by=claude-auditor source=B:app:rank-closure@9e06f0b3d8e2cdbd22471d9f18412dcf7471b3e72f215bb46b0e936c11227071 source=B:app:rank-floor@722c843a18ee191b92fb26d0ad2c1a69641bd450f940ddb14729724d9c336c3c -->

* `APosteriori.PaperSpec.fulllaw_certificate_assumption25` (`B:fig:admiss`,
  `B:rem:fulllaw-dissipation`, `B:ssec:fulllaw-setup`). B:rem:fulllaw-dissipation (appendices.tex
  1142-1167) says the direct construction extends to the full-tuple benchmark through the 4x4 matrix
  M; its one change cites section 8.1.2 instead of a table for the parameters beta1 = beta2 = nu(E)
  = c_G = 1 and weights (0.15, 0.10, 0.08, 0.06), which that section prints (body.tex 1283-1294):
  the same values. B:ssec:fulllaw-setup (body.tex 1283-1313) says Assumption 2.5 holds directly via
  M; B:fig:admiss (appendices.tex 1221-1227) calls positive M admissible. The proposition, for
  finite nu with nu(E) > 0, any filtration and all parameters, gives Assumption 2.5 with G = 1,
  alpha = 1 and positive interior constants for correctedFullTupleCoeffs (statistic of the tuple
  mean, nu(E)-weighted U channel) whenever fulllawDissipation at c_G = 1 is positive definite. The
  choices stand: finite nu; the reported instance through the witness; "inadmissible" read as
  failure of the certificate, no converse being stated. Verdict: faithful with representation
  choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.fulllaw_certificate_assumption25 ed839d34f480cba18b44bb63af641258 by=claude-auditor source=B:fig:admiss@c9fd559bb4ea1ef78f5c00c74b2766903cebe36e78e5d62c60f1b8c3383594fa source=B:rem:fulllaw-dissipation@838d13bbd4568ed14a1b6f1e7fe5f360a96cf731d06d31407bbbeb5f74400bdf source=B:ssec:fulllaw-setup@9053bc57a78182b6596e615f1105544ab7bce78cd96dd74fdb254a1cadb84ad8 -->

* `APosteriori.PaperSpec.lem_kw` (`B:lem:kw`, `B:rem:finiteinf`). B:lem:kw (body.tex 460-481):
  for R in L^2(F_{t_{i+1}}; R^m) with E_i[R] = 0, a unique decomposition R = Z dW_i + int U dN~_i +
  dM with Z, U square integrable and F_{t_i}-measurable and dM square integrable,
  F_{t_{i+1}}-measurable and admissible per Definition 3.3; Z = tau^{-1} E_i[R dW_i^T]; the weak
  jump identity for every square-integrable F_{t_i}-measurable test integrand a. The change replaces
  "Under Definition 3.3, R decomposes" by "R decomposes ... with dM admissible in the sense of
  Definition 3.3", so the definition qualifies dM only, as the admissible field of IsKWDecomp does.
  The proposition gives, coordinatewise on the enlarged basis with sigma-finite nu, existence, a.s.
  uniqueness of (Z, U, dM), the Brownian formula and the weak jump formula, plus U's weak
  characterisation. B:rem:finiteinf (body.tex 970-980, unchanged) says sigma-finite nu suffices,
  which is all the proposition assumes. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.lem_kw ed839d34f480cba141360a50463d2e33 by=claude-auditor source=B:lem:kw@f9dcdf6a2e82eabc5dcf9c766c43f3989542a1b5ca259caa8b8a105c5cad47a8 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e -->

* `APosteriori.PaperSpec.lem_rankdich` (`B:app:rank-closure`, `B:app:rank-floor`,
  `B:lem:rankdich`). B:lem:rankdich (appendices.tex 202-204): for nonnegative alpha, beta1, beta2
  with alpha + beta1 > 0 and beta1 + beta2 > 0, beta1 > 0 (G*-branch) or beta1 = 0 with alpha, beta2
  > 0 (G-branch), the floor being beta1 in the first and min(alpha, beta2) in the second; the change
  names these floors by branch instead of "Case A"/"Case B". The proposition states exactly this
  dichotomy with 0 < min alpha beta2 in the second branch, and 0 < max beta1 (min alpha beta2), the
  square-case mu_star of B:app:rank-floor (209-219). B:app:rank-closure (196-200) now defines Case A
  as n >= m with beta1 > 0 and Case B as m >= n with alpha, beta2 > 0; at n = m the two branches
  give one of them, injectivity being ass_G's. The earlier reread's choice, case names read as
  branches, is gone now that the lemma names branches. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.lem_rankdich ed839d34f480cba1d454fa7ae9fcb024 by=claude-auditor source=B:app:rank-closure@9e06f0b3d8e2cdbd22471d9f18412dcf7471b3e72f215bb46b0e936c11227071 source=B:app:rank-floor@722c843a18ee191b92fb26d0ad2c1a69641bd450f940ddb14729724d9c336c3c source=B:lem:rankdich@19ac46470aca63f61ae3de0f8400fe97baa96ec2f33d04d53d98a2a2bad52506 -->

* `APosteriori.PaperSpec.prop_lawbridge` (`B:prop:lawbridge`, `B:sec9:heldout-estimator`).
  B:prop:lawbridge (appendices.tex 864-887, unchanged): under Assumption C.1, for any candidate in
  S_pi and any law flow rho, |sqrt Epi^plug(rho) - sqrt Epi| <= C L_mu (1+T) W(rho) with a universal
  C, and the two squared bounds. New, read in full: B:sec9:heldout-estimator (body.tex 2212-2218),
  whose last sentence says Proposition C.2 relates the own-law Epi to the plug-in score; its other
  sentences restate the forward-simulated split, the loss definition and Theorem 4.3. The plug-in
  score is Epi^plug at the frozen pilot law, one of the law flows the proposition quantifies over,
  so the sentence asks nothing beyond it. The proposition, unchanged, states the three displays with
  one universal K chosen first. The choices stand: added standing hypotheses (joint Borel
  measurability, the terminal Lipschitz bound, the interior bound at the nodes) that make Epi
  finite; arbitrary xi0; coordinatewise norms; admissibility as unconditional orthogonality.
  Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.prop_lawbridge ed839d34f480cba1f44643a7c356c43d by=claude-auditor source=B:prop:lawbridge@b35808043487acad4552110d279f5e6cd426359189ab79fff9fc78665695e170 source=B:sec9:heldout-estimator@f427370b5b69888dbccb201755e042daf5e82e63a52edfc11cfb19a83de25249 -->

* `APosteriori.PaperSpec.prop_pert` (`B:intro:contributions`, `B:prop:pert`). B:prop:pert
  (body.tex 513-526, unchanged): under Assumptions 2.2-2.5, tau_stab > 0 and C_stab depending only
  on L, T, ||G||, c_G, alpha, beta1, beta2 and the rank case bound the S_pi distance between the
  exact discrete solution and a perturbed tuple of (3.3)-(3.4) by C_stab(E|dX_0|^2 + E|zeta|^2 + P)
  for tau < tau_stab. B:intro:contributions (body.tex 110-126) changed: item (A) now places Theorem
  4.3 under full-tuple law dependence with an L^2(nu)-valued jump integrand and says both discrete
  results, Proposition 3.5 among them, are proved here, citing continuous well-posedness. The
  proposition already ranges over coefficients with laws on the full tuple space and L^2(nu)-valued
  h, so the wording adds no requirement. The choices stand: constants as functions quantified first;
  (gamma, eta) one integrand; the perturbed scheme along Theta' at its own laws; Convention 3.1 and
  joint Borel measurability at the grid; n, m >= 1, T > 0 explicit. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba14c3c357584d16cb7 by=claude-auditor source=B:intro:contributions@f4a2b2f9e3d3b3d396182ef98e8f9d3f4a771d9225d8926732c79ca921d38d89 source=B:prop:pert@83da049bf74b949694e862f35fc2f0d7c543ba836eb7173324720d1fbcb96fce -->

* `APosteriori.PaperSpec.rem_cont_rate` (`B:abstract`, `B:discussion`, `B:intro:contributions`,
  `B:rem:cont-rate`, `B:rem:zfeedback`, `B:sec:conclusion`). B:rem:cont-rate (body.tex 945-954) and
  B:rem:zfeedback (956-968), unchanged: if omega(tau) = O(tau^{1/2}) and Reg(tau) = O(tau), then (c
  Epi - C tau)_+ <= D_c <= C(Epi + tau), with c from Theorem 6.7. Changed: the abstract
  (aposteriori_master.tex 19-39) now opens with full-tuple law dependence, U in L^2(nu) and a
  sigma-finite intensity and rewords the solver sentences, its rate clause (33-35) as before;
  B:intro:contributions (body.tex 110-126) rewords item (A), item (B) on the rate being unchanged.
  B:discussion and B:sec:conclusion are unchanged. The proposition, unchanged, ranges over
  sigma-finite nu and full-tuple coefficients, takes the two rates eventually along T/N, and
  concludes the two-sided bound with Theorem 6.7's c and a larger constant on all fine enough grids,
  for every candidate. The choices stand: rates along uniform grids (equivalent for the
  nondecreasing omega), existential constant functions, truncated subtraction for the positive part.
  Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_cont_rate ed839d34f480cba187fef5dea0650d02 by=claude-auditor source=B:abstract@1edf5c0e79389fd7531d3522abb3bf698c0d8f51534ddf6bfb93371667484de0 source=B:discussion@a75153c415cbb5271acf70585666450eebe967ee4504d98982ff080b6eeb1d5b source=B:intro:contributions@f4a2b2f9e3d3b3d396182ef98e8f9d3f4a771d9225d8926732c79ca921d38d89 source=B:rem:cont-rate@b80375877d587441500c1b965d2d769eeebb33adff66fd48c3b4291b5bd2c7fd source=B:rem:zfeedback@b60a2535e8b6840bf3eb9523612cbcdb6457dabe598c1c3b067909ed19907268 source=B:sec:conclusion@17031c8b632e539592686dd1815055fa04065de0e11e272ae97871a1efa9849a -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr` (`B:fig:admiss`, `B:macros:fulllaw`,
  `B:macros:mono`, `B:rem:fulllaw-dissipation`, `B:ssec:fulllaw-setup`). B:rem:fulllaw-dissipation
  (appendices.tex 1142-1167) gives lambda_min(M) = (38 - sqrt 17)/40, approx 0.8469223594, with
  certified two-decimal lower bound 0.84 (a macro) at beta1 = beta2 = nu(E) = c_G = 1 and the macro
  weights; its one change cites section 8.1.2 instead of a table for these parameters, and that
  section (B:ssec:fulllaw-setup, body.tex 1283-1313, unchanged) prints the same values and says the
  smallest eigenvalue exceeds 0.84. B:macros:fulllaw sets the weights (0.15, 0.10, 0.08, 0.06),
  B:macros:mono sets 0.84, B:fig:admiss (appendices.tex 1221-1227) repeats the value. The
  proposition, unchanged, states that (38 - sqrt 17)/40 is the least element of the real spectrum of
  fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06, the Remark D.3 matrix entry by entry, and that
  0.84 < (38 - sqrt 17)/40. The citation change leaves every value as read. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr ed839d34f480cba10c6fe7f963a8d0cc by=claude-auditor source=B:fig:admiss@c9fd559bb4ea1ef78f5c00c74b2766903cebe36e78e5d62c60f1b8c3383594fa source=B:macros:fulllaw@179fdc2f393bef515c1d09d2ef90751ab0c364abce77f1f2866e498b4f2ee022 source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a source=B:rem:fulllaw-dissipation@838d13bbd4568ed14a1b6f1e7fe5f360a96cf731d06d31407bbbeb5f74400bdf source=B:ssec:fulllaw-setup@9053bc57a78182b6596e615f1105544ab7bce78cd96dd74fdb254a1cadb84ad8 -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_schur` (`B:rem:fulllaw-dissipation`).
  B:rem:fulllaw-dissipation (Remark D.3, appendices.tex 1142-1167) prints the 4x4 dissipation matrix
  M with channels ordered (X, Y, Z, U) and says that, by a Schur complement on the diagonal (Z,U)
  block, positivity reduces to beta_2[(beta_1 - lambda_Y) - (lambda_Z^2 + lambda_U^2 nu(E))/(4
  beta_1)] > lambda_X^2 c_G/4. The proposition quantifies over all real parameters with beta_1 > 0,
  beta_2 > 0, nu(E) > 0, c_G >= 0 and states Matrix.PosDef of fulllawDissipation, entry by entry the
  printed M, if and only if that strict inequality. The only change since the earlier reading is
  that "the parameters in Table" became "the parameters of Section 8.1.2"; that bears on the
  spectrum clauses, not on this clause, which holds for every parameter. Representation choice kept:
  beta_2 > 0 in place of Assumption 2.5's beta_2 >= 0; at beta_2 = 0 both sides are false (M_11 = 0,
  and lambda_X^2 c_G/4 < 0 is impossible). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_dissipation_schur ed839d34f480cba1eaf3084e9254dde3 by=claude-auditor source=B:rem:fulllaw-dissipation@838d13bbd4568ed14a1b6f1e7fe5f360a96cf731d06d31407bbbeb5f74400bdf -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum` (`B:fig:admiss`, `B:macros:fulllaw`,
  `B:macros:mono`, `B:rem:fulllaw-dissipation`). Remark D.3 (B:rem:fulllaw-dissipation,
  appendices.tex 1142-1167) states that at beta_1 = beta_2 = nu(E) = c_G = 1 and the weights (0.15,
  0.10, 0.08, 0.06) of B:macros:fulllaw the spectrum is {1, 1, (38 - sqrt 17)/40, (38 + sqrt
  17)/40}, lambda_min ~ 0.8469223594, with two-decimal lower bound 0.84 (B:macros:mono); the Figure
  12 caption (B:fig:admiss, appendices.tex 1221-1227) repeats this. The proposition factors the
  characteristic polynomial of fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06 as (X - 1)^2 (X -
  lambda_-)(X - lambda_+) and states |lambda_- - 0.8469223594| < 5e-11 and 0.84 <= lambda_- < 0.85.
  The only change: the parameters are now those of Section 8.1.2 rather than of a table; that
  section prints the same values (scalar G = 1, so c_G = 1), so the verdict stands. Representation
  choices kept: multiplicity via the characteristic polynomial, minimality left to the sibling
  clause, rounding and floor windows. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum ed839d34f480cba18ed06de1d6b04c65 by=claude-auditor source=B:fig:admiss@c9fd559bb4ea1ef78f5c00c74b2766903cebe36e78e5d62c60f1b8c3383594fa source=B:macros:fulllaw@179fdc2f393bef515c1d09d2ef90751ab0c364abce77f1f2866e498b4f2ee022 source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a source=B:rem:fulllaw-dissipation@838d13bbd4568ed14a1b6f1e7fe5f360a96cf731d06d31407bbbeb5f74400bdf -->

* `APosteriori.PaperSpec.rem_joint_admiss` (`B:ass:offdiag`, `B:conv:nodewise`,
  `B:macros:apocert`, `B:rem:joint-admiss`, `B:sec9:omega-zero`, `B:subsec:benchmark-protocol`,
  `B:tab:certcard`). Remark D.4 (B:rem:joint-admiss, appendices.tex 1169-1217) asserts that for each
  linear-benchmark setting the printed alpha = 1, min(beta_i, lambda_min) and L satisfy Assumptions
  2.3 and 2.5, Convention 3.1 for every N, Assumption C.1 with L_mu = L, and omega = 0 (echoed by
  B:sec9:omega-zero, the 8.1.1 Admissibility paragraph, Table 10 and Assumption C.1). The
  proposition gives, over all settings with the determinant condition, lambda_min > 0, Assumptions
  2.2, 2.3, 2.5 with those constants, Convention31 for every N with the same constants, AssumptionC1
  with L, and zero time modulus. Convention 3.1 (body.tex 367-375) was reworded: discrete results
  use representatives satisfying the inequalities at every grid node with grid-uniform constants,
  and for the benchmarks the hypotheses hold for every t in [0, T]. The model's own coefficients
  meeting Convention31 on every grid with one set of constants, and zero time modulus (constant in
  t), give exactly that; the verdict stands. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_joint_admiss ed839d34f480cba1cd460b718b4909ad by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 source=B:rem:joint-admiss@a14e224bf5726c39e68e5e51fe621ff64f5b7252940aef85b05dce2f499403df source=B:sec9:omega-zero@2951988ebe0c3a5688aed5fec1720171e5541999c0a6f6b80d8bdb14338cb569 source=B:subsec:benchmark-protocol@872a20c4dbcde136bd9eb31e06dc19587762febabcb47b8af2bb4b7961167665 source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->

* `APosteriori.PaperSpec.rem_lawplugin` (`B:rem:lawplugin`). Remark C.3 (B:rem:lawplugin,
  appendices.tex 913-936) combines Proposition C.2 with Theorem 4.2 (C_eff from Theorem 4.1) on
  grids satisfying the reliability restriction: C_eff^{-1}(sqrt(E^plug) - K_mu W)_+^2 <= D_pi <=
  C_rel(sqrt(E^plug) + K_mu W)^2, with K_mu = C L_mu (1 + T). The proposition chooses a universal K
  > 0, tau_0 and C_rel as functions of (L, T, |G|, c_G, alpha, beta_1, beta_2, rank case) and C_eff
  of (L, T) first, then, under Assumptions 2.2-2.5, C.1, Convention 3.1 and T/N < tau_0, states both
  bounds for every exact discrete solution, every candidate and every fixed law flow, with W the law
  gap and (.)_+ = max(., 0). The new sentences freeze the training and pilot data at each checkpoint
  and take all laws and expectations over fresh scoring noise with the candidate fixed; the
  proposition already reads it so: candidate and pilot flow fixed, laws and expectations under P.
  Verdict unchanged. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.rem_lawplugin ed839d34f480cba1abfae3663bff83ec by=claude-auditor source=B:rem:lawplugin@06701436e7ec4e6f5872a19e640c6795684d643eadecc7625822581723b9c0ac -->

* `APosteriori.PaperSpec.rem_lawplugin_no_dimension_free_rate` (`B:rem:lawplugin`). Remark C.3
  (B:rem:lawplugin, appendices.tex 913-936) says that Proposition C.2 supplies no rate for W and
  that, for general W_2-law dependence with only the Lipschitz control assumed, no dimension-free
  algebraic rate follows. The proposition states that for every sample size N >= 1 there are a
  dimension d and a law mu on R^d with second moment at most 1 at W_2-distance at least 1/2 from
  every N-point empirical law; with the fixed moment bound this excludes any C N^{-r} bound uniform
  in dimension, even for the best quantiser. The change since the earlier reading adds that, at each
  checkpoint, the training and pilot data are frozen and laws and expectations are taken over fresh
  scoring noise with the candidate fixed. That concerns the setting of the two-sided transfer, not
  the estimation rate of the pilot law by an empirical law, so the verdict stands. Verdict:
  faithful.
  <!-- spec-review: APosteriori.PaperSpec.rem_lawplugin_no_dimension_free_rate ed839d34f480cba12c713951e53842ee by=claude-auditor source=B:rem:lawplugin@06701436e7ec4e6f5872a19e640c6795684d643eadecc7625822581723b9c0ac -->

* `APosteriori.PaperSpec.rem_lawplugin_sample_split` (`B:rem:lawplugin`). Remark C.3
  (B:rem:lawplugin, appendices.tex 913-936): the pilot law is estimated on one batch, residuals are
  scored on an independent batch, and the empirical means then estimate E^plug(rho^A). The
  proposition is the freezing lemma on a product of probability spaces: for jointly measurable
  integrable F on Q x P, the conditional expectation given the first coordinate is the integral over
  the second with the first frozen. Representation choice kept: it is broader than printed; the
  printed claim is the instance with the first factor the pilot (and training) data, the second the
  scoring batch of i.i.d. trajectories, and F the batch mean of one squared residual term, by
  linearity and identical distribution; no unbiasedness of the maximum over nodes is claimed. The
  new sentences freeze the training and pilot data at each checkpoint and take laws and expectations
  over fresh scoring noise, which is exactly the conditioning the lemma states. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_lawplugin_sample_split ed839d34f480cba183f486fee2ee9818 by=claude-auditor source=B:rem:lawplugin@06701436e7ec4e6f5872a19e640c6795684d643eadecc7625822581723b9c0ac -->

* `APosteriori.PaperSpec.rem_omega_holder` (`B:rem:omega-verify`). Remark 6.5
  (B:rem:omega-verify, body.tex 889-900) now reads: growth-weighted a-Holder continuity in time of
  b, sigma, h, f suffices for Assumption 6.4, with norms Euclidean for b, f, Frobenius for sigma and
  L^2(nu; R^n) for h; then omega(tau) <= C tau^a with C = max C_psi, and a >= 1/2 gives the
  O(tau^{1/2}) rate. The proposition assumes a > 0, nonnegative constants and GrowthHolder for each
  coefficient in the norm of its value space (Euclidean for b and f, Euclidean on the n x d entries
  for sigma, Lp 2 nu for h), and concludes CoeffTimeRegular (Assumption 6.4), timeModulus <= max of
  the four constants times tau^a for every tau >= 0, and the half-order bound on [0, 1]. The
  revision dropped two sentences this clause never stated (independence from Assumptions 2.2-2.5;
  the remainder reducing to Reg) and made the norms explicit, matching the coefficient types.
  Faithful as before. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_omega_holder ed839d34f480cba1c1516c7b3e61d493 by=claude-auditor source=B:rem:omega-verify@04134d907e87271572810339f83a9d963884f39a4c3c831b44b04b715f3a3b6e -->

* `APosteriori.PaperSpec.rem_omega_independent` (`B:rem:omega-verify`, `B:sec9:omega-zero`).
  Remark 6.5 (B:rem:omega-verify, body.tex 889-900) ends: if the coefficients are time-independent,
  then omega = 0; the 9.1.4 sentence (B:sec9:omega-zero, body.tex 1856) applies this to the
  time-homogeneous linear benchmark, whose remainder is then Reg(tau) alone. The proposition: for
  any coefficients with TimeIndependent T C (b, sigma, h, f equal at every s, t in [0, T], all
  theta, mu), timeModulus T C tau = 0 for every real tau, timeModulus being the growth-weighted
  modulus (6.3) valued in [0, infinity]. The revision removed from Remark 6.5 the clause that the
  remainder of Theorem 6.7 then reduces to Reg(tau), which this proposition never stated (the
  substitution is recorded as unstated by any clause, as for the 9.1.4 sentence), and reworded the
  Holder part; the time-independence sentence is unchanged in content, so the verdict stands.
  Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_omega_independent ed839d34f480cba14f44509f3ca3fd3a by=claude-auditor source=B:rem:omega-verify@04134d907e87271572810339f83a9d963884f39a4c3c831b44b04b715f3a3b6e source=B:sec9:omega-zero@2951988ebe0c3a5688aed5fec1720171e5541999c0a6f6b80d8bdb14338cb569 -->

* `APosteriori.PaperSpec.sec2_predictable_jump` (`B:sec2:progressive`). The 2.4 sentence
  (B:sec2:progressive, body.tex 221-223) now reads: evaluating h along the predictable tuple Theta^-
  gives a predictable L^2(nu)-valued process; Theta^-_s = (X_{s-}, Y_{s-}, Z_s, U_s) with Borel law
  flow mu^- is fixed in 2.1-2.2, and h is a deterministic jointly Borel map into L^2(nu; R^n) (2.3).
  The proposition: for jointly Borel coefficients, any predictable H-valued process Theta and any
  Borel law flow rho into P_2(H), the process s -> h(s, Theta_s, rho_s) on [0, T], set to 0 off [0,
  T], is predictable. The earlier sentence said that the jump coefficient is predictable as an
  L^2(nu)-valued process; the new one names the evaluation along Theta^-, which the earlier reading
  already took as the instance. Representation choices kept: a general predictable tuple and Borel
  flow (mu^- extended measurably off [0, T]), real-indexed processes with the [0, T] indicator, any
  filtration, and JointBorel asking Borel measurability of all five coefficients. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_predictable_jump ed839d34f480cba16b26e31f5be9d0e8 by=claude-auditor source=B:sec2:progressive@c204cfd938a87eb987dd73fed52341d41c6eacbdf4b234f645f6bd2fe1819b6b -->

* `APosteriori.PaperSpec.sec2_progressive` (`B:sec2:progressive`). The 2.4 sentence
  (B:sec2:progressive, body.tex 221-223) now reads: along an admissible progressively measurable
  tuple, evaluations of b, sigma, f are progressively measurable. The proposition: for jointly Borel
  coefficients, every ProgTuple (X, Y adapted with right-continuous paths; Z, U jointly measurable,
  progressive, marked for U, of finite energy on [0, T]) has jointly and progressively measurable
  drift, diffusion and driver processes on [0, T], evaluated at the tuple's own law. Before, the
  passage said "all coefficient evaluations along D_t"; the earlier reading already restricted the
  scope to the model's tuples, and the new word "admissible" makes that restriction explicit. The
  paper does not define admissible tuples; every tuple of the solution class S (cadlag adapted X, Y;
  predictable square-integrable Z, U) is a ProgTuple. Representation choices kept: the ProgTuple
  class, the actual law flow as the Borel representative, real-indexed processes with the [0, T]
  indicator, extra conclusions. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec2_progressive ed839d34f480cba1c9dc5757782364d2 by=claude-auditor source=B:sec2:progressive@c204cfd938a87eb987dd73fed52341d41c6eacbdf4b234f645f6bd2fe1819b6b -->

* `APosteriori.PaperSpec.sec2_prp_enlargement` (`B:sec2:prp-enlargement`). The 2.1 passage
  (B:sec2:prp-enlargement, body.tex 134-142) requires: for a sigma-finite, countably generated mark
  space, L^2(nu; R^m) is separable; the filtration is the usual augmentation of the one generated by
  W, N and an independent initial sigma-algebra F_0; the W, N filtration has the Brownian-Poisson
  predictable representation property, and independence of F_0 preserves it under the initial
  enlargement. The proposition is the conjunction of separability of Lp 2 nu into R^j (j >= 1) for
  countably generated E and sigma-finite nu, and the representation, with uniqueness of the
  integrands, of every square-integrable real martingale of the usual augmentation of the W, N
  filtration joined with an independent F_0, by predictable finite-energy Z, U on [0, T]; the
  enlarged property is the conclusion, not a hypothesis. The revision only reworded the passage; the
  mathematical content is unchanged, so the verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec2_prp_enlargement ed839d34f480cba187f2154fa59d4c48 by=claude-auditor source=B:sec2:prp-enlargement@96dd57a202b2ac0f02e6e44e610b0d280b4ed6183425ef7008ea813926e0fe78 -->

* `APosteriori.PaperSpec.sec3_orthogonal_witness` (`B:sec:scheme`). The paragraph after Lemma 3.4
  (B:sec:scheme, body.tex 485-491) says that the orthogonal component need not vanish on the
  standing Brownian-Poisson basis: for d >= 1, ((Delta W^(1)_i)^2 - tau) e_1 is centred and
  orthogonal to Delta W_i and the compensated-Poisson increments, hence a nonzero admissible
  increment (Definition 3.3). The proposition, on the enlarged standing basis, for every tau > 0,
  cell i and coordinate j, states IsAdmissibleIncr of (Delta W^j_i)^2 - tau (the three conditional
  identities, for every square-integrable F_{t_i}-measurable integrand), energy 2 tau^2, and not
  a.e. zero. The revision dropped "even" and the closing sentence that continuous-time predictable
  representation does not eliminate the discrete orthogonal complement, expository and never part of
  the proposition. Representation choices kept: scalar coordinate form for any j (paper: j = 1 times
  e_1), any tau > 0, and the F_{t_{i+1}}-measurability and square integrability of the increment
  left to the definition and the energy conjunct. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec3_orthogonal_witness ed839d34f480cba1538089318be31573 by=claude-auditor source=B:sec:scheme@f3542ad72bd2c47928caf8d9ad85c0ffb64618c2ac2cd7d826afbe111d1b4bd5 -->

* `APosteriori.PaperSpec.sec6_discrete_martingale_vanishes` (`B:sec6:martingale-vanishes`). The
  sentence after Proposition 6.6 (B:sec6:martingale-vanishes, body.tex 923-926) says that
  E|M^pi_N|^2, the discrete orthogonal martingale, vanishes as tau -> 0 by the bound of Proposition
  6.6, Assumption 6.4 and Lemma 6.3; its absence in continuous time is the comparator's definition
  (Definition 6.1), not a separate clause. The proposition takes exactly Proposition 6.6's
  hypotheses (standing enlarged basis, joint Borel measurability, Assumptions 2.2, 2.3, 2.5,
  full-rank G, CoeffTimeRegular for Assumption 6.4, a continuous solution in S, covering Lemma 6.3)
  and states: for every eps > 0 there is N_0 such that for N >= N_0 every exact discrete solution
  from xi_0 on the grid T/N has sum over backward coordinates of E|M_{c,N}|^2 <= eps. Uniformity
  over exact discrete solutions is harmless. The revision now prints the reason and its hypotheses,
  which the earlier author reading had supplied from Proposition 6.6; they agree. The witness (sine
  benchmark, nonzero martingale) meets every hypothesis. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec6_discrete_martingale_vanishes ed839d34f480cba1f594d9d295f83aed by=claude-auditor source=B:sec6:martingale-vanishes@c61a7acf68a1e386d5359b5ae62ae6bed19919909ab1aaba9e4f43dcf6fc7fd1 -->

* `APosteriori.PaperSpec.sec8_fulllaw_admiss` (`B:ass:offdiag`, `B:conv:nodewise`). Convention
  3.1 (B:conv:nodewise, body.tex 367-375) asserts that for the benchmark coefficients the hypotheses
  hold for every t in [0, T], so the node conditions hold on every grid with grid-uniform constants;
  Assumption C.1 (B:ass:offdiag, appendices.tex 853-862) asserts that every benchmark coefficient is
  globally W_2-Lipschitz in its measure argument. For the full-tuple variant of 8.1.2 the
  proposition assumes beta_1, beta_2 > 0, nu(E) > 0 and a positive definite 4x4 dissipation matrix
  at c_G = 1, and gives joint Borel measurability, Assumptions 2.2, 2.3 (with the printed L), 2.5 (G
  = 1, alpha = 1, some positive constants), Convention31 for every N with the same constants,
  AssumptionC1 with L, and zero time modulus. The rewording of Convention 3.1 (representatives
  meeting the inequalities at every node, grid-uniform constants; hypotheses for every t) is met
  exactly by these conclusions. Representation choice kept: broader than the reported parameters,
  whose positive definiteness the witness proves. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_fulllaw_admiss ed839d34f480cba143aa72516e5341f5 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

* `APosteriori.PaperSpec.sec8_nonlinmean_admiss` (`B:ass:offdiag`, `B:conv:nodewise`,
  `B:ssec:nonlinear-mean`). The 8.2.2 benchmark (B:ssec:nonlinear-mean, body.tex 1612-1636;
  unchanged) adds lambda tanh(m/0.5) to the scalar benchmark's driver, lambda in {0, 1}, and says
  the base monotonicity bound is preserved; Convention 3.1 (body.tex 367-375) asserts the hypotheses
  hold for every t, so at every node of every grid with grid-uniform constants; Assumption C.1
  (appendices.tex 853-862; unchanged) asserts global W_2-Lipschitz law dependence. The proposition
  gives, for nonlinMeanCoeffs (exactly these coefficients), joint Borel measurability, Assumptions
  2.2, 2.3 with L = 1 + 2 lambda, 2.5 with alpha = 1 and the scalar floor 1 + (1 - sqrt 2)/10,
  Convention31 for every N with the same constants, AssumptionC1 with L, and zero time modulus. The
  rewording of Convention 3.1 is met by these conclusions. Representation choices kept: broader in
  lambda >= 0, finite mark measure, T > 0 and square-integrable F_0 datum; Assumption 2.4 (G = 1)
  not restated. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_nonlinmean_admiss ed839d34f480cba1cada2fdbbe75d62d by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d source=B:ssec:nonlinear-mean@85755c9d3e1c895042e26cb8dbca2e3ae72ad0ba0fcbdf465489e203105cb447 -->

* `APosteriori.PaperSpec.sec8_sine_admiss` (`B:ass:offdiag`, `B:conv:nodewise`). B:ass:offdiag
  (appendices.tex 853-862, unchanged): every benchmark coefficient satisfies Assumption C.1; the
  declaration gives AssumptionC1 with L_mu = L for sineCoeffs. B:conv:nodewise (body.tex 367-375)
  was reworded: its last sentence (373-374) now asserts only that the hypotheses hold for every t in
  [0, T] for the benchmark coefficients, "time-regular" and "so the Euler scheme is formed from the
  model's own coefficients" being gone. The declaration gives Assumptions 2.3 and 2.5 for a.e. t,
  Convention 3.1 on every grid with N-independent constants, and zero time modulus. Representation
  choices: "every t" is carried, as the inventory records, by the last two, which give the
  conditions at every t < T (the coefficient maps agree at all times, and a later node s has F_t
  contained in F_s); t = T, at which no interior coefficient is evaluated, is not stated. Kept: any
  L^2(nu) jump floor; eps, k >= 0. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_sine_admiss ed839d34f480cba14d9671c84d8f88c9 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

* `APosteriori.PaperSpec.sec8_sine_monotonicity` (`B:ssec:sine`). B:ssec:sine (body.tex
  1317-1354); the clause read is 1329-1335: since g'(x) = a + c_sin k cos(kx) >= a - c_sin k = 0.4 >
  0, terminal monotonicity holds with alpha = 0.4, and beta_1 = 0, beta_2 = 0.5 put the benchmark in
  the square-case beta_1 = 0 branch of Assumption 2.5. The only change since the earlier reading
  renames the sine coefficient eps to c_sin (lines 1326, 1331, 1348). The declaration, unchanged,
  writes it eps: for eps, k >= 0, a - eps k > 0 and beta_2 > 0 it states the printed slope bound at
  every x and Assumption 2.5 for sineCoeffs (exactly the printed coefficients) with G = 1, alpha = a
  - eps k, beta_1 = 0, beta_2, admissibility included. Representation kept: any filtered space, mark
  measure, T, sigma_0, h_0; eps, k >= 0 loses no case, the sine being odd. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_monotonicity ed839d34f480cba1bda3dfca3f4692c7 by=claude-auditor source=B:ssec:sine@0d486ee2eb46ba9650f25659b79a404f50c3667fc5e1a8696905b852d56b9620 -->

* `APosteriori.PaperSpec.sec8_sine_nonzero_M` (`B:fig:mmart`, `B:ssec:sine`). B:ssec:sine
  (body.tex 1317-1354): lines 1321-1322 and 1337-1340 require the exact discrete solution of the
  sine benchmark to have a nonzero Kunita-Watanabe remainder M; B:fig:mmart (1924-1929, unchanged)
  says the same, its conditional energy being another clause. The only change since the earlier
  reading renames the sine coefficient eps to c_sin (lines 1326, 1331, 1348); the declaration's eps
  is c_sin. The declaration, unchanged, states for every exact discrete solution of the sine scheme
  on any grid N >= 1, with arbitrary initial datum, E|M_N|^2 > 0, given eps != 0, k != 0 and
  nondegenerate noise (sigma_0 != 0, or sin(k h_0) not nu-a.e. zero). Representation kept: the
  nondegeneracy condition is the formaliser's (the passages print none; some is needed, as sigma_0 =
  h_0 = 0 gives M = 0) and holds at the printed benchmark; broader in mark measure, grid and initial
  datum. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec8_sine_nonzero_M ed839d34f480cba12b530aff6a001b98 by=claude-auditor source=B:fig:mmart@09fe6e287e9559f3cbed523813cbb513ed927bc801bc7a02db9428de71dea6f5 source=B:ssec:sine@0d486ee2eb46ba9650f25659b79a404f50c3667fc5e1a8696905b852d56b9620 -->

* `APosteriori.PaperSpec.sec8_sine_reference` (`B:ssec:sine`). B:ssec:sine (body.tex 1317-1354);
  the clause read is 1340-1351: with phi the one-step characteristic factor of sigma_0 dW_i + h_0
  dN_i, Psi_i = phi^(N-i) and A_i = a + beta_2(T - t_i), the exact value process is Y_i = A_i X_i +
  c_sin Im(Psi_i e^{ikX_i}), with Z_i, U_i from the identities of Lemma 3.4 in closed form. The only
  change since the earlier reading renames the sine coefficient eps to c_sin (lines 1326, 1331,
  1348). The declaration, unchanged, writes it eps and states, for every exact discrete solution of
  the sine scheme on any grid, Y_j = sineYbar (exactly that formula, phi written exp(tau psi(k))
  with psi the Levy exponent, which is that expectation), (Z_i, U_i) = sineZbar, the closed forms of
  Lemma 3.4's identities, and the martingale increments equal to sineDMbar, almost surely. No closed
  form is assumed; the rename changes nothing. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_reference ed839d34f480cba1aa37f85393b43c0b by=claude-auditor source=B:ssec:sine@0d486ee2eb46ba9650f25659b79a404f50c3667fc5e1a8696905b852d56b9620 -->

* `APosteriori.PaperSpec.sec8_split_forward` (`B:sec9:heldout-estimator`, `B:sec9:pilot-forward`,
  `B:sec:deepsolver`). B:sec:deepsolver (body.tex 1523-1546, unchanged; clause at 1539-1542): the
  same frozen law propagates X and evaluates the forward coefficients, so C_i^X = 0, the imposed
  initial condition gives r_0^X = 0, hence E_pi^plug = max_i E|C_i^Y|^2 + E|r_T^Y|^2.
  B:sec9:pilot-forward (2174, unchanged) restates C_i^X = 0 at the frozen pilot law. New, read in
  full: B:sec9:heldout-estimator (2212-2218), whose lines 2212-2214 restate both for the
  forward-simulated candidates of the held-out study; the loss L, the own-law E_pi and Proposition
  C.2 (2214-2218) are other entries. The declaration, unchanged, states for any coefficients, frozen
  law flow, terminal law, initial datum and candidate with X_0 = xi_0 a.s. and X propagated by the
  forward recursion at that law flow that the forward residual path vanishes a.s. at every step and
  E_pi^plug equals the terminal residual energy plus the maximum over i < N of the backward
  cumulative residual energies. The new passage adds no requirement. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_forward ed839d34f480cba10488c94785666d5f by=claude-auditor source=B:sec9:heldout-estimator@f427370b5b69888dbccb201755e042daf5e82e63a52edfc11cfb19a83de25249 source=B:sec9:pilot-forward@381672573d74515ee0ce0a0b7a1e8b08e2fbe5ea700de66b355f5c6e4acca887 source=B:sec:deepsolver@299c53653199fa37860eeefb459d995243a7dc8ed888880cb584baafac1b9486 -->

* `APosteriori.PaperSpec.sec9_rank_kernel_state` (`B:ssec:rank`). B:ssec:rank (body.tex
  1788-1803); the clause read is 1795-1798: when m < n, a state perturbation with G dX = 0 leaves b,
  f, g unchanged, the forward residual telescopes and E_pi = E|dX_0|^2 + max_{i<N} E|dX_{i+1} -
  dX_0|^2. The only change since the earlier reading (1800-1802: the coefficients "respond to
  deterministic perturbations along ran(G*)", the drift seeing the state only through its mean) is
  the range clauses' sentence. The declaration, unchanged, for the linear benchmark with any G, an
  exact discrete solution with initial datum xi_0, and a candidate with its Y, (Z, U), M and states
  X + dX, G dX_k = 0 a.s. at every node, states that drift, driver and terminal value are unchanged
  a.s. and that identity for E_pi, adding D_pi = max_k E|dX_k|^2. Representation choices kept: any
  G, nu, profile and parameters, the m < n regime an instance, the unprinted D_pi conjunct. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_kernel_state ed839d34f480cba156b65a5c8d981b03 by=claude-auditor source=B:ssec:rank@eba6d5cf5e560b07faacead1b0424a9725b2c0e43f36f05a1766189f7e0f22f0 -->

* `APosteriori.PaperSpec.sec9_rank_kernel_value` (`B:ssec:rank`). B:ssec:rank (body.tex
  1788-1803); the clause read is 1802-1803: when m > n, "the analogous comparison is between value
  directions in ker(G*) and ran(G)", read, as before, as the value analogue of the m < n identity of
  1795-1798. The only change since the earlier reading (1800-1802, how the coefficients respond
  along ran(G*)) belongs to the range clauses and leaves the analogy unchanged. The declaration,
  unchanged, for the linear benchmark with any G, an exact discrete solution with initial datum
  xi_0, and a candidate with its X, (Z, U), M and backward states Y + dY, G^T dY_k = 0 a.s. at every
  node, states that drift, driver and terminal value are unchanged a.s. and E_pi = E|dY_N|^2 +
  max_{i<N} E|dY_{i+1} - dY_0|^2, adding D_pi = max_k E|dY_k|^2. Representation choices kept: any G,
  nu, profile and parameters, m > n an instance, the unprinted D_pi conjunct. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_kernel_value ed839d34f480cba1827ac33a027928d3 by=claude-auditor source=B:ssec:rank@eba6d5cf5e560b07faacead1b0424a9725b2c0e43f36f05a1766189f7e0f22f0 -->

* `APosteriori.PaperSpec.sec9_rank_range_state` (`B:ssec:rank`). B:ssec:rank (body.tex 1788-1803)
  was corrected at 1800-1802: all three coefficients respond to deterministic perturbations along
  ran(G*), "the drift sees the state only through its mean". This clause now carries the
  parenthetical (1801-1802); the deterministic response is the sibling clause's. The declaration,
  unchanged, for the linear benchmark with any G, an exact discrete solution with initial datum
  xi_0, and a candidate with its Y, (Z, U), M and states X + dX, dX_k in ran(G^T) a.s. at every
  node, states a.s. and coordinatewise that drift, driver and terminal value, read at the
  candidate's own laws, move by abar E[dX_i], beta_2 G dX_i + cbar G E[dX_i] and G dX_N + Gbar G
  E[dX_N], and that G is injective on ran(G^T): the drift responds through the mean alone, as the
  parenthetical says. Representation choices kept: every m, n (m < n the paper's case); no change
  asserted here. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_range_state ed839d34f480cba100927fbfe03b9d2d by=claude-auditor source=B:ssec:rank@eba6d5cf5e560b07faacead1b0424a9725b2c0e43f36f05a1766189f7e0f22f0 -->

* `APosteriori.PaperSpec.sec9_rank_range_state_respond_det` (`B:ssec:rank`). B:ssec:rank
  (body.tex 1788-1803) was corrected at 1800-1801: all three coefficients respond to deterministic
  perturbations along ran(G*). The earlier reading took this clause as correcting the refuted
  "respond along ran(G*)"; the manuscript now prints that restriction, and the clause is original.
  The declaration, unchanged, for the linear benchmark with any G, an exact discrete solution with
  initial datum xi_0, deterministic d_k in ran(G^T) and a candidate with the solution's Y, (Z, U), M
  and states X + d, states that drift and driver change at every node i < N with d_i != 0, and the
  terminal value when d_N != 0. Representation choices: the conditions abar != 0, beta_2 + cbar !=
  0, 1 + Gbar != 0 are unprinted, necessary (the changes are abar d_i, (beta_2 + cbar) G d_i, (1 +
  Gbar) G d_N) and met by the rank row's couplings 0.15, beta = 1; every m, n. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_rank_range_state_respond_det ed839d34f480cba19e567508fcb4dcca by=claude-auditor source=B:ssec:rank@eba6d5cf5e560b07faacead1b0424a9725b2c0e43f36f05a1766189f7e0f22f0 -->

* `APosteriori.PaperSpec.tab_certcard_rank_geometry` (`B:macros:apocert`,
  `B:rem:direct-benchmark-mono`, `B:ssec:rank`, `B:subsec:benchmark-protocol`, `B:tab:certcard`).
  Unchanged: the rank row of B:tab:certcard (appendices.tex 1046-1062: beta_1 = beta_2 = 1,
  couplings 0.15), Remark D.2 (1114-1138: the determinant condition (beta_2 + cbar) beta_1 > abar^2
  c_G/4 at each setting's own c_G = s_min(G)^-2), B:subsec:benchmark-protocol (body.tex 1187-1196,
  the rank regimes meeting it) and B:macros:apocert (beta = 1). B:ssec:rank (1788-1803) changed only
  at 1800-1802, the range sentence; its 1788-1790, the regimes (n, m) = (2, 1), (2, 2), (1, 2), are
  as read. The declaration, unchanged, takes G = (1, 1/2), ((1, 3/10), (1/5, 1)) and (1, 1/2)^T,
  states ranks 1, 2, 1 and (3/20)^2 c_G/4 < 1.15 for each, s_min from the smaller Gram matrix.
  Representation choices kept: the unprinted matrices, equal to the paper's benchmark code at
  7bff188a (checked), as exact rationals; Assumption 2.5 itself is another clause. Verdict: faithful
  with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.tab_certcard_rank_geometry ed839d34f480cba1715fafb754846f98 by=claude-auditor source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 source=B:rem:direct-benchmark-mono@0ee8008cfb03dc4e9ce7f5a158e0fb739012e37d3733247244c1f78d53eb7c97 source=B:ssec:rank@eba6d5cf5e560b07faacead1b0424a9725b2c0e43f36f05a1766189f7e0f22f0 source=B:subsec:benchmark-protocol@872a20c4dbcde136bd9eb31e06dc19587762febabcb47b8af2bb4b7961167665 source=B:tab:certcard@b25b53f535c7e40635e9500717b093d547e8d1fafff0293a1f0ad35e28720197 -->

* `APosteriori.PaperSpec.thm_cont` (`B:abstract`, `B:discussion`, `B:fig:regimes`,
  `B:intro:contributions`, `B:intro:opening`, `B:rem:finiteinf`, `B:sec:conclusion`, `B:thm:cont`).
  Unchanged: Theorem 6.7 (body.tex 928-940), Remark 6.10 (970-980), the Discussion (2226-2233),
  B:fig:regimes (1883-1888) and the Conclusion (2251-2258). Changed, read in full: the abstract
  (master 19-39), whose 32-34 give the continuous extension with a remainder vanishing with the mesh
  and whose 20-23 now set it under full-tuple law dependence (the joint law of (X, Y, Z, U), U in
  L^2(nu)) with sigma-finite intensity; contributions (110-125), item (B) unchanged. New: the
  opening sentence (4-6), the same setting. The declaration, unchanged, fixes tau_0, c, K as
  functions of the structural constants, rank case and moment bound and, for any sigma-finite nu and
  coefficients whose interior law argument is a law on H = R^n x R^m x R^{m x d} x L^2(nu; R^m),
  under Assumptions 2.2-2.5 and 6.4, states the vanishing remainder and both bounds for every
  candidate when T/N < tau_0. Representation choices kept: constants quantified first; truncated
  subtraction. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.thm_cont ed839d34f480cba1bc0b6f5034ece1ba by=claude-auditor source=B:abstract@1edf5c0e79389fd7531d3522abb3bf698c0d8f51534ddf6bfb93371667484de0 source=B:discussion@a75153c415cbb5271acf70585666450eebe967ee4504d98982ff080b6eeb1d5b source=B:fig:regimes@95770b04cf606ca4fc1ab0fd537ca148f92a9ce8dc10ad4006aaa4c306c3ec2b source=B:intro:contributions@f4a2b2f9e3d3b3d396182ef98e8f9d3f4a771d9225d8926732c79ca921d38d89 source=B:intro:opening@c386c9738dfc27f101dd6f8196fee34d2ed6691e9d9e49aa4e066756e201ec59 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:sec:conclusion@17031c8b632e539592686dd1815055fa04065de0e11e272ae97871a1efa9849a source=B:thm:cont@3ec723c039750a0041389fd066c1a287928d12c302476f6aa025fbd8b4645f75 -->

* `APosteriori.PaperSpec.thm_discrete` (`B:abstract`, `B:eq:intro-equiv`,
  `B:intro:contributions`, `B:intro:equiv`, `B:intro:opening`, `B:rem:finiteinf`,
  `B:sec9:heldout-estimator`, `B:sec:conclusion`, `B:thm:discrete`). Theorem 4.3 (body.tex 632-641),
  unchanged: under Assumptions 2.2-2.5 and Convention 3.1, for tau < tau_0, c E_pi <= D_pi <= C
  E_pi, c = C_eff^-1, constants from Theorems 4.1 and 4.2; unchanged too are (1.4) (56-62), Remark
  6.10 (970-980, sigma-finite nu) and the Conclusion (2251-2258). Changed, read in full: the
  abstract (master 19-39), whose 20-31 now set the equivalence under full-tuple law dependence with
  sigma-finite intensity, and contribution (A) (111-117), now naming full-tuple law dependence and
  an L^2(nu)-valued jump integrand. New: the opening (4-6) and B:sec9:heldout-estimator (2215-2216:
  the own-law E_pi satisfies Theorem 4.3). The declaration, unchanged, quantifies C_eff(L, T),
  tau_0, C first and, for any sigma-finite nu and coefficients whose law argument is the whole
  tuple's law, under Assumptions 2.2-2.5, for every N with Convention 3.1 and T/N < tau_0, every
  exact solution and candidate, states C_eff^-1 E_pi <= D_pi <= C E_pi, E_pi at the candidate's own
  laws. Verdict: faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.thm_discrete ed839d34f480cba104a4aad1f4e3d993 by=claude-auditor source=B:abstract@1edf5c0e79389fd7531d3522abb3bf698c0d8f51534ddf6bfb93371667484de0 source=B:eq:intro-equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:contributions@f4a2b2f9e3d3b3d396182ef98e8f9d3f4a771d9225d8926732c79ca921d38d89 source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:opening@c386c9738dfc27f101dd6f8196fee34d2ed6691e9d9e49aa4e066756e201ec59 source=B:rem:finiteinf@c5ed80dae5bf5700336f82ec88cdb906ec893cf9633e56b67e28368d140da40e source=B:sec9:heldout-estimator@f427370b5b69888dbccb201755e042daf5e82e63a52edfc11cfb19a83de25249 source=B:sec:conclusion@17031c8b632e539592686dd1815055fa04065de0e11e272ae97871a1efa9849a source=B:thm:discrete@9e77474ed78a6e48d7f91bb37632e894820592f3c5674b16f484b7e6c5d4e7db -->

* `APosteriori.PaperSpec.thm_eff` (`B:abstract`, `B:discussion`, `B:intro:contributions`,
  `B:intro:equiv`, `B:sec4:eff-any-solution`, `B:thm:eff`). Theorem 4.1 (body.tex 610-620),
  unchanged: under Assumption 2.3, whenever the scheme has a solution, E_pi <= C_eff D_pi on any
  grid, C_eff <~ (1+T)^2(1+L)^2 depending only on L and T; unchanged too are (1.4)'s efficiency half
  on arbitrary grids (62) and the Discussion (2226-2228: without Assumption 2.5). Changed, read in
  full: the abstract (master 19-39; 30-31, efficiency needs neither monotonicity nor a mesh
  restriction), contribution (A) (111-117; 113, only Lipschitz continuity), and the paragraph after
  Theorem 4.3 (643-649), which now displays D_pi >= C_eff^-1 E_pi against any discrete solution and
  drops its citation. The declaration, unchanged, fixes C_eff(L, T) <= K(1+T)^2(1+L)^2 first and,
  for any basis, nu, dimensions, N with T/N > 0, coefficients jointly Borel with Assumption 2.3 and
  its interior bound at the nodes (Convention 3.1), every exact discrete solution and candidate,
  states E_pi <= C_eff D_pi; no monotonicity, G or mesh condition. Faithful stands. Verdict:
  faithful.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-auditor source=B:abstract@1edf5c0e79389fd7531d3522abb3bf698c0d8f51534ddf6bfb93371667484de0 source=B:discussion@a75153c415cbb5271acf70585666450eebe967ee4504d98982ff080b6eeb1d5b source=B:intro:contributions@f4a2b2f9e3d3b3d396182ef98e8f9d3f4a771d9225d8926732c79ca921d38d89 source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:sec4:eff-any-solution@4e196abbf913e54a0bc3ae9ea53851cffab68397488dfcbdc9798e0eb73e163e source=B:thm:eff@94d2d76b29d6eccfcb026de53f537382af4a0d255b2e20a58c4309dd1125b776 -->

* `APosteriori.PaperSpec.thm_rel` (`B:intro:contributions`, `B:thm:rel`). Theorem 4.2 (body.tex
  622-630), unchanged: under Assumptions 2.2-2.5 there are tau_0 > 0 and C < inf, depending only on
  L, T, ||G||, c_G, alpha, beta_1, beta_2 and the rank case, with D_pi <= C E_pi for 0 < tau <
  tau_0. Changed, read in full: contribution (A) (111-117), reworded; its "reliability additionally
  uses monotonicity and a sufficiently fine grid" (113-114) restates those hypotheses, its pointer
  to Proposition 3.5 and Theorem 3.8 describes the proof, and the dropped sentence on the neural
  experiments bore on no theorem. The declaration, unchanged, quantifies tau_0 and C on those data
  and compare m n first; under joint Borel measurability and Assumptions 2.2-2.5 with rank G =
  min(m, n) it states tau_0 > 0 and, for every N with Convention 3.1 and 0 < T/N < tau_0, every
  exact solution and candidate, D_pi <= C E_pi. Representation choices kept: Convention 3.1 at the
  grid. Verdict: faithful with representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.thm_rel ed839d34f480cba1a7b3008b207f9315 by=claude-auditor source=B:intro:contributions@f4a2b2f9e3d3b3d396182ef98e8f9d3f4a771d9225d8926732c79ca921d38d89 source=B:thm:rel@44006ad674db4a5478ac327e23b99c1b48bcdb1840ec0989459d23179c5a9aaa -->

* `APosteriori.PaperSpec.thm_wp` (`B:intro:contributions`, `B:thm:wp`). Theorem 3.8 (body.tex
  556-561), unchanged: under Assumptions 2.2-2.5 and Convention 3.1 there is tau_0 > 0 such that for
  every tau < tau_0 the Euler scheme (3.1)-(3.2) has a unique solution in S_pi. Changed, read in
  full: contribution (A) (111-117), whose 115-117 name Theorem 3.8 as a basis of Theorem 4.3,
  attribute continuous well-posedness to the companion paper and say both discrete results are
  proved here; no hypothesis or conclusion is added to Theorem 3.8. The declaration, unchanged, on
  the standing basis with sigma-finite nu, under joint Borel measurability and Assumptions 2.2-2.5
  with rank G = min(m, n), gives tau_0 > 0 such that for every N with Convention 3.1 and T/N < tau_0
  an exact discrete solution with initial value xi_0 exists and every other agrees with it a.s. in
  X, Y, (Z, U), M. Representation choices kept: tau_0 after the data, Convention 3.1 at the grid,
  componentwise uniqueness. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_wp ed839d34f480cba124fd69790cad6514 by=claude-auditor source=B:intro:contributions@f4a2b2f9e3d3b3d396182ef98e8f9d3f4a771d9225d8926732c79ca921d38d89 source=B:thm:wp@3d73bb7b14fa260bc492fc13666774d59273f26f67dafcff5ae48b6aef7b8a6a -->
* `APosteriori.PaperSpec.conv_nodewise_not_implied` (`B:conv:nodewise`). B:conv:nodewise (lines
  367-375, new at 7bff188a) prints at lines 369-371 that the dt-a.e. conditions of Assumptions 2.3
  and 2.5 do not by themselves imply the corresponding conditions at the grid nodes. The proposition
  gives, over every filtered probability space, mark space, d and T > 0, coefficients with n = m = 1
  that are jointly Borel and satisfy Assumption 2.2 for every ξ₀ ∈ L²(Ω, ℱ₀), Assumption 2.3 with L,
  the rank condition and Assumption 2.5 with G, α, β₁, β₂, and a grid on which Convention31
  (LipInteriorAt and Mono27At at the nodes t_i, i < N) fails with the same G, L, β₁, β₂.
  Representation choices: the non-implication is one instance, in dimension one, inside the standing
  setting, on every basis (the enlarged basis of the paper is one); "the corresponding conditions"
  are read with the same constants, and the passage prints nothing about failure for other
  constants. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.conv_nodewise_not_implied ed839d34f480cba1e2a2f95c3322b95f by=claude-auditor source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

* `APosteriori.PaperSpec.rem_nodewise_choices_model` (`B:rem:nodewise`). B:rem:nodewise (lines
  377-410, new at 7bff188a) prints at lines 406-407 that different choices on the exceptional null
  set define the same continuous-time model. The proposition: on the enlarged basis, for T > 0,
  coefficients C and C' that agree at every time off a Lebesgue-null set S, with the same terminal
  function (AgreeOff), both jointly Borel, C with the origin values of Assumption 2.2 and Assumption
  2.3 with some L, have the same solutions of (1.1) in 𝒮 (ContinuousSolution) from every initial
  datum. Representation choices: "the same continuous-time model" is read as the same solution set
  in 𝒮; S is any null set, not only the exceptional one, and only part of the standing assumptions
  is imposed, so the printed case is an instance; C' is jointly Borel as the Borel representatives
  of Convention 3.1 are, and g, which has no time argument, is shared. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_choices_model ed839d34f480cba1f6681d54d7726364 by=claude-auditor source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

* `APosteriori.PaperSpec.rem_nodewise_choices_scheme` (`B:rem:nodewise`). B:rem:nodewise (lines
  377-410, new at 7bff188a) prints at line 407 that different choices on the exceptional null set
  may define different discrete schemes. The proposition gives, over every filtered probability
  space, mark space, d and T > 0, two coefficient systems with n = m = 1, each jointly Borel and
  under Assumption 2.2 for every ξ₀ ∈ L²(Ω, ℱ₀), Assumption 2.3 with L and Assumption 2.5 with G, α,
  β₁, β₂ (G of full rank), agreeing off a measurable Lebesgue-null set with the same g, and a node
  t_i, i < N, at which b, σ, h, f evaluated along some input of 𝒟_{t_i} do not all agree almost
  surely. Representation choices: "may" is one instance, in dimension one, on every basis;
  "different discrete schemes" is read as different node evaluations ψ_i, which the scheme (lines
  342-359) makes along inputs of 𝒟_{t_i}, not as different discrete solutions. Verdict: faithful
  with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_nodewise_choices_scheme ed839d34f480cba1bfce293e67f0cfd9 by=claude-auditor source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

* `APosteriori.PaperSpec.rem_nodewise_linear_Lhat` (`B:rem:nodewise`). B:rem:nodewise (lines
  377-410, new at 7bff188a) defines at lines 384-397 the maps (b, σ, h, f) = (−β₁G*y, −β₁G*z,
  −β₁G*u, β₂Gx) and prints at lines 398-402 that they are linear and law-independent, meet the
  interior inequality of Assumption 2.5 with equality and are Lipschitz with constant at most L̂ =
  max{L, β₁‖G‖, β₂‖G‖}. linearGenerator takes G* as the adjoint of G on each channel, independent of
  time and law, which carries linearity and law independence. The proposition, for β₁, β₂ ≥ 0 (as
  Assumption 2.5 requires) and every L, bounds |δb| + |δσ|_F + ‖δh‖ + |δf| by L̂(|δx| + |δy| +
  |δz|_F + ‖δu‖), ‖G‖ the operator norm, and equates pairing27 with −β₁(|G*δy|² + |G*δz|²_F +
  ‖G*δu‖²) − β₂|Gδx|². Representation choices: both hold at all times, points and laws, not only on
  𝒟_t; the integrand identity gives equality of the expectations; dropping W₂ strengthens the bound,
  the maps ignoring the law. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_linear_Lhat ed839d34f480cba198691262a157ba77 by=claude-auditor source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

* `APosteriori.PaperSpec.rem_nodewise_regular` (`B:rem:nodewise`). B:rem:nodewise was reworded at
  7bff188a. Lines 378-382 now print that under Assumption 6.4, continuity in the growth-weighted
  norm extends the structural inequalities to every t < T, the limit being taken through s ↓ t
  outside the exceptional null set, and that this establishes the nodewise conditions of Convention
  3.1 at every evaluation time t_i < T. The proposition, under the standing joint Borel
  measurability, Assumptions 2.2-2.5 with the rank condition, and CoeffTimeRegular (Assumption 6.4),
  concludes LipInteriorAt with L and Mono27At with G, β₁, β₂ at every t ∈ [0, T), and Convention31
  with the same constants on every grid. The rewording states the same content as the text read
  before (the endpoint T is excluded; the limit from above is a proof step); the reworded
  redefinition paragraph and the example removed from the remark do not bear on this clause. The
  declaration is unchanged, so the earlier verdict stands. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_regular ed839d34f480cba13dc0dec0db78cbd8 by=claude-auditor source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

* `APosteriori.PaperSpec.app_inventory_admissible_every_t` (`B:conv:nodewise`). B:conv:nodewise
  (body.tex 367–375), last sentence (373–374): the hypotheses hold for every t ∈ [0,T] for the
  benchmark coefficients; here the inventory model of §8.2.4. `inventoryCoeffs` matches the printed
  Hamiltonian system (body 1687–1691): b = −κx − ā m_X − R⁻¹y, σ = σ₀, h = h₀, f = −κy − ā m_Y + Q(x
  − m_X) + Q̄ m_X, g = Q_T(x − 𝔟(ρ)) + Q̄_T 𝔟(ρ). The hypotheses are the cost positivity of Appendix
  D.2 (appendices 1101–1102), and G = 1, α = min(Q_T, Q̄_T), β₁ = 0, β₂ = min(Q, Q̄) are its printed
  constants. Conclusion: Assumptions 2.3 and 2.5, terminal parts included, and both interior
  conditions at every t ∈ Icc 0 T, T included. Representation: L = max(inventoryLip, inventoryLipT)
  is printed nowhere; general n, d, h₀ ∈ L²(ν), σ-finite ν and T > 0 contain the printed scalar
  case. New passage, first reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_admissible_every_t ed839d34f480cba17d02823f1a680140 by=claude-auditor source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

* `APosteriori.PaperSpec.rem_joint_admiss_every_t` (`B:conv:nodewise`). B:conv:nodewise (body.tex
  367–375), last sentence (373–374): the hypotheses hold for every t ∈ [0,T] for the benchmark
  coefficients; here the linear family of §8.1.1. `benchCoeffs` matches body 1174–1175 (b = āG⁺G𝔼X −
  β₁Gᵀy, σ = σ₀ − β₁Gᵀz, h = h₀ − β₁Gᵀu, f = β₂Gx + c̄G𝔼X, g = Gx + ḠG𝔼X). Hypotheses: full rank, β₁
  > 0, c̄, Ḡ ≥ 0 (the favourable signs of Remark D.2), β₂ > 0 when n < m, and the determinant
  condition. L, α = 1 and min(βᵢ, λ_min), λ_min the smallest eigenvalue of the printed 2×2 matrix at
  c_G = s_min(G)⁻², are the constants printed in Remark D.4 (appendices 1169–1217). Conclusion:
  Assumptions 2.3, 2.5 and both interior conditions at every t ∈ Icc 0 T, T included.
  Representation: h₀ ∈ L²(ν) carries the mark profiles of §§8.1.4–8.1.6; ν (σ-finite), T > 0, n, m,
  d are general. New passage, first reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_joint_admiss_every_t ed839d34f480cba16511a321ba812b57 by=claude-auditor source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

* `APosteriori.PaperSpec.sec8_fulllaw_admiss_every_t` (`B:conv:nodewise`). B:conv:nodewise
  (body.tex 367–375), last sentence (373–374): the hypotheses hold for every t ∈ [0,T] for the
  benchmark coefficients; here the full-tuple-law variant of §8.1.2. `correctedFullTupleCoeffs`
  matches body 1283–1294: n = m = d = 1, G = 1, b = 𝔪 − β₁y with 𝔪 = λ_X m_X + λ_Y m_Y + λ_Z m_Z +
  λ_U ∫ m_U dν, σ = σ₀ − β₁z, h = h₀ − β₁u, f = β₂x, g = x. Hypothesis: Remark D.3's 4×4 matrix
  (appendices 1142–1167) is positive definite at c_G = 1. Conclusion: Assumption 2.3 with L, and for
  some β̂₁, β̂₂ > 0 fixed before t, Assumption 2.5 with α = 1, both interior conditions at every t ∈
  Icc 0 T, T included. Not printed: L = max(β₁ + β₂ + |λ_X| + |λ_Y| + |λ_Z| + |λ_U|√ν(E), 1), α = 1,
  β̂ᵢ. Representation: finite ν, T, σ₀, h₀, λ general; the printed parameters are an instance. New
  passage, first reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_fulllaw_admiss_every_t ed839d34f480cba18530e0e77c9d8429 by=claude-auditor source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

* `APosteriori.PaperSpec.sec8_nonlinmean_admiss_every_t` (`B:conv:nodewise`). B:conv:nodewise
  (body.tex 367–375), last sentence (373–374): the hypotheses hold for every t ∈ [0,T] for the
  benchmark coefficients; here the nonlinear-mean benchmark of §8.2.2. `nonlinMeanCoeffs` is
  `benchCoeffs` at G = 1, ā = c̄ = Ḡ = 1/5, β₁ = β₂ = 1, σ₀ = h₀ = 1/2 plus the driver λ
  tanh(m/0.5): b = 0.2m − y, σ = 0.5 − z, h = 0.5 − u, f = x + 0.2m + λ tanh(m/0.5), g = x +
  0.2𝔟(ρ), as in body 1612–1618. Conclusion: Assumptions 2.3, 2.5 and both interior conditions at
  every t ∈ Icc 0 T, T included. Not printed: L = 1 + 2λ ("globally Lipschitz", 1621), α = 1, and β₁
  = β₂ = 1 + (1 − √2)/10, the exact smallest eigenvalue of Remark D.2's base-setting matrix (printed
  floor 0.95), the "base monotonicity bound" of 1621–1623. Representation: λ ≥ 0, T > 0 and finite ν
  contain λ ∈ {0, 1}, T = 1, unit rate. New passage, first reading. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nonlinmean_admiss_every_t ed839d34f480cba114003c1e14e31679 by=claude-auditor source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

* `APosteriori.PaperSpec.sec8_sine_admiss_every_t` (`B:conv:nodewise`). B:conv:nodewise (body.tex
  367–375), last sentence (373–374): the hypotheses hold for every t ∈ [0,T] for the benchmark
  coefficients; here the sine-terminal benchmark of §8.1.3. `sineCoeffs` matches body 1324–1326: b =
  0, σ = σ₀, h = h₀, f = β₂x, g = ax + ε sin(kx), ε for c_sin. The hypotheses a − εk > 0 and β₂ > 0
  are printed (1331–1335). The added ε, k ≥ 0 is a representation choice: the printed bound g′ ≥ a −
  c_sin k needs c_sin k ≥ 0, and flipping both signs gives the same g. α = a − εk, β₁ = 0 and β₂ are
  printed; L = max(β₂, a + εk) is not. Conclusion: Assumptions 2.3 and 2.5 with G = 1 and both
  interior conditions at every t ∈ Icc 0 T, T included. Representation: σ-finite ν, T > 0, σ₀, h₀
  general. New passage, first reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_admiss_every_t ed839d34f480cba1ca790c0135ea101e by=claude-auditor source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->
* `APosteriori.PaperSpec.rem_nodewise_redefine_exceptional` (`B:rem:nodewise`). New proposition;
  first, blind reading. B:rem:nodewise, lines 384-405: on the exceptional Lebesgue-null set (off
  which the dt-a.e. interior conditions hold, line 225) the representatives are fixed to (-β₁G*y,
  -β₁G*z, -β₁G*u, β₂Gx) and therefore meet Convention 3.1 at the nodes, grid-independently, with L̂.
  Under joint Borel measurability, Assumptions 2.2-2.5 and full rank on the enlarged basis, the
  proposition states that such an S ⊆ [0,T] exists and that, for every such S (tied to C:
  LipInteriorAt with L, Mono27At with G, β₁, β₂ at every t ∈ [0,T] off S), redefineOn C S G β₁ β₂
  (linear maps on S, C off S, g kept) satisfies Convention31 with max(L, β₁‖G‖, β₂‖G‖), G, β₁, β₂
  for every N. Representation choices: S Borel (not printed; keeps the representatives Borel, which
  the conclusion does not restate); any such S, not a minimal one; n, m ≥ 1, T > 0; the nodes t_i, i
  < N. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_redefine_exceptional ed839d34f480cba157a4c59d05392164 by=claude-auditor source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

## The declarations that elaborate with the standard instances on `Fin`

Declarations whose source is unchanged apart from the renaming of the library now elaborate with
the standard instances on `Fin` (`Fin.fintype`, `Fin.instOfNat`); each is read at its new hash
beside every passage that names it (for a definition, beside the passage its entry names).

* `APosteriori.PaperSpec.cor_uniq` (`B:cor:uniq`). B:cor:uniq requires, under Assumptions 2.2-2.5,
  for τ < τ_stab (the constants of Proposition 3.5, depending only on L, T, ‖G‖, c_G, α, β₁, β₂ and
  the rank case), ‖Θπ − Θ'‖²_{S_π} ≤ C_stab E|δX_0|² for any second solution with any initial datum,
  and uniqueness for fixed ξ_0. The proposition quantifies `τs`, `Cs` first as functions of these
  data and `compare m n`; assumes joint Borel measurability, Assumptions 2.2, 2.3, full rank, 2.5,
  Convention 3.1, `n, m ≥ 1`, `T > 0`; bounds `Dpi` of the candidates (the S_π norm with E|δM_N|²
  for max E|δM_i|², equal by martingality) by `Cs * ∑ a, E|δX_{a,0}|²`; and for X'_0 = ξ_0 a.s.
  gives a.s. equality of X, Y, the pair (Z, U) and M at all nodes and steps. The node `0` now
  elaborates through `Fin.instOfNat` (value 0), sums and maxima through `Fin.fintype` (all
  coordinates, steps, nodes): the meaning is unchanged. Verdict: faithful with representation
  choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.cor_uniq ed839d34f480cba1302e24182d99bf41 by=claude-auditor source=B:cor:uniq@bdfe726d7094b7b6f3877a2f1d8618a0eb8646843739e71069d977ad15def471 -->

* `APosteriori.PaperSpec.def_Dpi_norm` (`B:def:Dpi`). B:def:Dpi identifies Dπ of (eq:Dpi), whose
  martingale term is E|M̂_N − M^π_N|², with ‖Θ̂ − Θπ‖²_{S_π}, whose martingale term is max_i
  E|δM_i|² (Section 3.2). The proposition states, on the enlarged basis, for every N ≥ 1 with τ =
  T/N > 0 and every two elements Θ, Θ' of S_π (bare candidates), that `Θ.Dpi Θ'` (the drivers' step
  is T/N by definition) equals max_k ∑_a E|δX_{a,k}|² + max_k ∑_c E|δY_{c,k}|² + ∑_i τ (∑_c
  E|δZ_{c,i}|² + ∑_c E‖δU_{c,i}‖²_{L²(ν)}) + max_k ∑_c E|δM_{c,k}|², the integrand pair split into
  its Brownian (`.fst`) and jump (`.snd`) parts. Broader than printed: the printed identity is the
  instance Θ' = the candidate of Θπ. The sums and maxima now elaborate through `Fin.fintype` and
  range over every coordinate, step and node 0..N; `Finset.univ` does not depend on the Fintype
  instance and no numeral on `Fin` occurs, so the meaning is unchanged. Verdict: faithful with
  representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.def_Dpi_norm ed839d34f480cba157190a4c79071c36 by=claude-auditor source=B:def:Dpi@75ac87035500c0f9ffb03116e898b6c3b1711f94dcb766b6077a404eec669a79 -->

* `APosteriori.PaperSpec.lem_freezing_error` (`B:lem:freezing-error`). B:lem:freezing-error
  requires, under Assumptions 2.2-2.3, for a solution in S with ω(τ) < ∞, the freezing-sum bound
  (B.2) and the sampled-to-auxiliary gap (B.3). The proposition chooses `K` of (L, T, the solution's
  moment constant) before the model and asserts it finite; for every N ≥ 1 with `timeModulus T C (T
  / N) < ⊤` it bounds `freezeSum` by K(ω² + Reg), asserts the square integrability making the
  auxiliary tuple of (7.1) a candidate, and bounds `Dpi` of `sampledCand` against `auxSampled`
  likewise; the two share their integrands and the zero martingale, so this `Dpi` is the left side
  of (B.3). Standing readings: joint Borel measurability, `n, m ≥ 1`, `T > 0`. No numeral on `Fin`
  occurs in the proposition; its definitions (`X̄_0 = X̌_0` at node `0`, the sums and maxima of
  `Dpi`) now use `Fin.instOfNat` and `Fin.fintype`, giving the first node and all nodes: the meaning
  is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_freezing_error ed839d34f480cba19f4664fd371e48fc by=claude-auditor source=B:lem:freezing-error@47276d11dea596fb8a3502a1d0b924a9c6cc4d0002ce829a7894d86252a0730f -->

* `APosteriori.PaperSpec.prop_discerr` (`B:prop:discerr`). B:prop:discerr requires, under
  Assumptions 2.2-2.5 and 6.4 on the Brownian-Poisson basis, for the continuous solution and the
  exact discrete solution and all small τ, the bound of the sampled-versus-discrete error plus
  E|M^π_N|² by C(ω(τ)² + Reg(τ)). The proposition chooses `τ₀` of (L, T, ‖G‖, c_G, α, β₁, β₂, rank
  case) and `K` of these and the solution's moment constant before the model, asserts `τ₀ > 0` and
  `K < ⊤`, and for every solution in S (`ContinuousSolution`) and every N ≥ 1 with T/N < τ₀ and
  every exact discrete solution with `X 0 = ξ₀` a.s., bounds `discErr` (max_k of the X and Y terms
  together, the cell averages against `zuAt`, and E|M_N|²) by K(ω(T/N)² + Reg(T/N)). The node `0`
  now elaborates through `Fin.instOfNat` (value 0, the initial node) and the sums and maxima through
  `Fin.fintype` (every coordinate, step and node): the meaning is unchanged. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_discerr ed839d34f480cba132a5e7c9e3893f92 by=claude-auditor source=B:prop:discerr@d9d3bc73fe77178746af9fa418e852b5a8c8993dc5301517b2c254c3b4b19367 -->

* `APosteriori.PaperSpec.prop_lawbridge_no_quadratic` (`B:prop:lawbridge`). B:prop:lawbridge defines
  Eπ^plug(ϱ) (interior laws replaced by ϱ_i, the terminal law by ϱ_N) and 𝒲(ϱ); the clause read here
  is the closing sentence of its proof: no absolute-difference O(W₂²) bound holds for the squared
  functional. The proposition states, on every basis with a one-dimensional Lévy driver, that for
  every K ≥ 0 there are coefficients on n = m = d = 1 satisfying joint Borel measurability,
  Assumptions 2.3 and C.1 with unit constants and the interior bound at the node of the one-step
  grid of [0, 1], a candidate, a flow and a terminal law with 0 < 𝒲 ≤ 1 (`lawGap`) and |`EpiPlug` −
  `Epi`| > K 𝒲² (initial datum 0): the impossibility, not the genericity. No numeral on `Fin` occurs
  in it; the node `0` in `EpiPlug`, `Epi` and the residual paths is now `Fin.instOfNat` (value 0),
  their sums and maxima use `Fin.fintype`: the meaning is unchanged. Verdict: faithful with
  representation choices.
  <!-- archived at 0f005307 (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.prop_lawbridge_no_quadratic ed839d34f480cba1dfd5013f6d88dfd1 by=claude-auditor source=B:prop:lawbridge@b35808043487acad4552110d279f5e6cd426359189ab79fff9fc78665695e170 -->

* `APosteriori.PaperSpec.rem_exact_effectivity` (`B:rem:exact-effectivity`). B:rem:exact-effectivity
  requires, on the scalar state-law benchmark (m = n = d = 1, G = 1), for a candidate perturbing
  only Z and U by square-integrable F_{t_i}-measurable integrands with X, Y, M unchanged, Dπ = A and
  Eπ = (1 + β₁²)A, also for a deterministic mark-dependent jump profile. The proposition takes an
  exact discrete solution of `benchCoeffs ν 1 ā c̄ Ḡ β₁ β₂ σ₀ h₀` (`IsScheme`, `Follows`, `X 0 = ξ₀`
  a.s.) on the enlarged Lévy grid and any candidate with its states and martingale a.s., and
  concludes `Dpi = A`, `Epi = (1 + β₁²) A`, A = ∑_i τ ∑_c E‖δ(Z, U)_{c,i}‖², the pair norm being
  |δZ|² + ‖δU‖²_{L²(ν)}. Broader: every horizon, σ-finite ν, profile h₀ ∈ L²(ν) and real parameters;
  the remark is an instance. The node `0` now elaborates through `Fin.instOfNat` (value 0), sums and
  maxima through `Fin.fintype`: the meaning is unchanged. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity ed839d34f480cba1d08f37c2799d963e by=claude-auditor source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->

* `APosteriori.PaperSpec.rem_exact_effectivity_base` (`B:rem:exact-effectivity`).
  B:rem:exact-effectivity requires that at the base coefficients β₁ = 1 the effectivity Dπ/Eπ of an
  integrand-only perturbation of the scalar state-law benchmark (m = n = d = 1, G = 1) with A > 0 is
  1/2. The proposition takes the hypotheses of `rem_exact_effectivity` at β₁ = 1 (an exact discrete
  solution of `benchCoeffs ν 1 ā c̄ Ḡ 1 β₂ σ₀ h₀` with `X 0 = ξ₀` a.s.; a candidate with its states
  and martingale a.s.) and A = ∑_i τ ∑_c E‖δ(Z, U)_{c,i}‖² > 0, and concludes `Dpi / Epi = 1 / 2`;
  by the first clause Eπ = 2A > 0, a genuine quotient. Broader in the horizon, mark measure, profile
  and parameters other than β₁; the printed value is an instance. The node `0` now elaborates
  through `Fin.instOfNat` (value 0), sums and maxima through `Fin.fintype`: the meaning is
  unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_base ed839d34f480cba13326b23903dc49f9 by=claude-auditor source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->

* `APosteriori.PaperSpec.rem_exact_effectivity_driver` (`B:rem:exact-effectivity`).
  B:rem:exact-effectivity requires that for covariance-completed increments the identity Dπ = A, Eπ
  = (1 + β₁²)A applies within the feature span on which the increment isometries hold. The
  proposition states it for every family of grid drivers on ℝ ⊕₂ L²(ν) (increments isometric up to
  τ, orthogonal to the past) with step `D.τ = T / N`, `T ≥ 0` and node σ-algebras inside a
  filtration at the nodes: for an exact discrete solution of the scalar benchmark with `X 0 = ξ₀`
  a.s. and a candidate with its states and martingale a.s., `Dpi = A` and `Epi = (1 + β₁²) A`.
  Broader: any such drivers; the printed case is an instance through the isometric identification of
  the feature span with an L² space, which is not formalised. The node `0` now elaborates through
  `Fin.instOfNat` (value 0), sums and maxima through `Fin.fintype`: the meaning is unchanged.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_driver ed839d34f480cba1eb5bbcae4a8e7f03 by=claude-auditor source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 -->

* `APosteriori.CoupledFBSDEJ.HBackwardData.mk`. Read against Section 3 of the manuscript (the scheme
  (3.2), Definition 3.3, the space M_π), which requires of a backward coordinate square-integrable
  adapted Y_k, square-integrable F_{t_i}-measurable integrands, driver and terminal values, and an
  admissible M with M_0 = 0, E_i[ΔM_i] = 0 and conditional orthogonality to ΔW_i and every ∫ a ΔÑ_i.
  The constructor takes Y, Z (H-valued; at the Lévy drivers the pair (Z_{c·}, U_c)), M, f, g, square
  integrable and adapted to the drivers' node σ-algebras (Z_i, f_i at node i, g at node N), `M 0 =ᵐ
  0`, the martingale property and ⟪I_i U, ΔM_i⟫ = 0 for every square-integrable F_{t_i}-measurable
  U; over the Lévy drivers this is Definition 3.3 (`isAdmissible_iff`). The numeral in `M_zero` now
  elaborates through `Fin.instOfNat`, whose value on `Fin (N + 1)` is 0 by `rfl`: the initial node,
  so the meaning is unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HBackwardData.mk e41c7ef8681a048d0000000000000000 by=claude-auditor -->

* `APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug`. Read against Proposition C.2, which defines
  Eπ^plug(ϱ) as (eq:Epi) with the candidate's interior law μ̂_i replaced by ϱ_i (i < N) in every
  interior coefficient evaluation and Law(X̂_N) by ϱ_N in the terminal datum, and against Definition
  3.9. `EpiPlug C T ξ₀ ϱ ρ` is ∑_a E|X_{a,0} − ξ₀_a|² + ∑_c E|Y_{c,N} − g(X_N, ρ)_c|² + max_{i<N}
  ∑_a E|C^X_{a,i}(ϱ)|² + max_{i<N} ∑_c E|C^Y_{c,i}(ϱ)|², the residual paths `resXAt`, `resYAt`
  reading b, (σ, h), f at (t_i, Θ_i, ϱ_i) with ϱ : Fin N → P₂(H); at the candidate's own laws it is
  `Epi` by `rfl`. Representation: the flow lives on the tuple space `TupleH` and the squared
  Euclidean norms are sums over coordinates. The node `0` now elaborates through `Fin.instOfNat`
  (value 0 on `Fin (N + 1)`, the initial node) and the sums and maxima through `Fin.fintype`, over
  every coordinate and every step i < N: the meaning is unchanged. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.EpiPlug bc771bf150222c6d03d370f8249cef71 by=claude-auditor -->

* `APosteriori.CoupledFBSDEJ.HVecCand.mk`. Read against the discrete solution space S_π of Section 3
  and Definition 3.3, which require adapted square-integrable X_k, Y_k at the nodes k ≤ N,
  square-integrable F_{t_i}-measurable Z_i, U_i at the steps i < N, and an admissible M with M_0 =
  0, E_i[ΔM_i] = 0 and conditional orthogonality to ΔW_i and every ∫ a ΔÑ_i. The constructor takes
  X, Y, M indexed by `Fin (N + 1)` and Z by `Fin N` per coordinate, square integrable and adapted to
  the drivers' node σ-algebras, `M c 0 =ᵐ 0`, the martingale property and ⟪I_i U, ΔM_{c,i}⟫ = 0 for
  every square-integrable F_{t_i}-measurable U. Representation: the integrand of coordinate c is the
  pair (Z_{c·}, U_c) in ℝᵈ ⊕₂ L²(ν), and admissibility is orthogonality to the steps, equivalent
  over the Lévy drivers (`isAdmissible_iff`). The numeral in `M_zero` now elaborates through
  `Fin.instOfNat` (value 0, the initial node): the meaning is unchanged. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.mk f864c3b06c4303f10000000000000000 by=claude-auditor -->

* `APosteriori.CoupledFBSDEJ.HVecCand.resX`. Read against Definition 3.9, (eq:CX): C^X_i = X̂_{i+1}
  − X̂_0 − ∑_{j≤i} (b̂_j τ + σ̂_j ΔW_j + ∫_E ĥ_j ΔÑ_j), i < N, coefficients evaluated along the
  candidate at its own laws. `resX` is `X a i.succ − X a 0 − cum (fun j => D.τ * evalB j a + D.incr
  j (evalS j a)) i.succ`: `cum F (i + 1)` sums F j over j ≤ i, `evalB`, `evalS` read b and (σ_{a·},
  h_a) at (t_j, Θ_j, Law Θ_j), t_j = jT/N, and `D.incr` is the increment I_j of a square-integrable
  F_{t_j}-measurable integrand. Representations: τ is the drivers' step; one increment map on ℝᵈ ⊕₂
  L²(ν); `incr` is 0 off such integrands, a branch excluded under joint measurability and the node
  bounds of Assumption 2.3. The node `0` now elaborates through `Fin.instOfNat` (value 0), the sum
  in `cum` through `Fin.fintype`: the meaning is unchanged. Verdict: faithful with representation
  choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resX 7bfc442b11258b5fefb1e554f1ccef9d by=claude-auditor -->

* `APosteriori.CoupledFBSDEJ.HVecCand.resXAt`. Context entry (plug-in estimator) reads Definition
  3.9 (`B:def:Epi`, (`B:eq:CX`)) as Proposition C.2 (`B:prop:lawbridge`) modifies it: the cumulative
  forward residual with the law `ϱ_j` in place of the candidate's law in every interior coefficient
  evaluation. `resXAt ϱ i a = X_{a,i+1} − X_{a,0} − cum(τ b(t_j, Θ_j, ϱ_j)_a + I_j (σ_{a·},
  h_a)(t_j, Θ_j, ϱ_j))` at `i + 1`, coordinatewise, with `t_j = jT/N`, `ϱ : Fin N → P₂(H)`; choices
  as before: the drivers' step `D.τ`, the increment representative `incr` (`0` off square-integrable
  adapted integrands), integrands in `ℝᵈ ⊕₂ L²(ν)`. It now elaborates with `Fin.instOfNat` and
  `Fin.fintype`: `0 : Fin (N + 1)` has value `0` (by `rfl`), the initial node, and a scratch check
  gives `cum F i.succ = ∑ j ∈ Iic i, F j`; a `Fintype` instance is unique, so sums and Euclidean
  norms are unchanged. Meaning unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resXAt f33f370d28f17442026cb5e086218849 by=claude-auditor -->

* `APosteriori.CoupledFBSDEJ.HVecCand.resY`. Context entry (discrete tuples, candidates, estimator)
  reads Definition 3.9 (`B:def:Epi`, (`B:eq:CY`)): `C^Y_i = Y_{i+1} − Y_0 + ∑_{j≤i} (f_j τ − Z_j
  ΔW_j − ∫_E U_j ΔÑ_j) − M_{i+1}`, the coefficients read along the candidate at its own laws. `resY
  i c = Y_{c,i+1} − Y_{c,0} + cum(τ f(t_j, Θ_j, Law Θ_j)_c − I_j (Z_{c·,j}, U_{c,j}))` at `i + 1` `−
  M_{c,i+1}`: the printed path on each backward coordinate, with that entry's choices (integrand
  pairs in `ℝᵈ ⊕₂ L²(ν)`, the step `D.τ`, the conventions of `lawP2` and `incr`). It now elaborates
  with `Fin.instOfNat` and `Fin.fintype`: `0 : Fin (N + 1)` has value `0` (by `rfl`), the initial
  node; `cum` sums over every `j : Fin (i + 1)`, that is `j ≤ i` (a scratch check gives `cum F
  i.succ = ∑ j ∈ Iic i, F j`); a `Fintype` instance is unique, so sums and norms are unchanged.
  Meaning unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resY a63f5516ec921c61ddaa6afbffb0eba8 by=claude-auditor -->

* `APosteriori.CoupledFBSDEJ.HVecCand.resYAt`. Context entry (plug-in estimator) reads Definition
  3.9 (`B:def:Epi`, (`B:eq:CY`)) as Proposition C.2 (`B:prop:lawbridge`) modifies it: the cumulative
  backward residual with `ϱ_j` in place of the candidate's law in every interior evaluation. `resYAt
  ϱ i c = Y_{c,i+1} − Y_{c,0} + cum(τ f(t_j, Θ_j, ϱ_j)_c − I_j (Z_{c·,j}, U_{c,j}))` at `i + 1` `−
  M_{c,i+1}`, with `t_j = jT/N`, `ϱ : Fin N → P₂(H)`; the choices of `resY` stand (coordinatewise,
  the step `D.τ`, the representative `incr`, integrand pairs in `ℝᵈ ⊕₂ L²(ν)`). The martingale and
  the integrand term carry no law, as printed. It now elaborates with `Fin.instOfNat` and
  `Fin.fintype`: `0 : Fin (N + 1)` has value `0` (by `rfl`), the initial node, and `cum F i.succ = ∑
  j ∈ Iic i, F j` (scratch check); a `Fintype` instance is unique, so the sums and norms are
  unchanged. Meaning unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.CoupledFBSDEJ.HVecCand.resYAt 968a215001062602e91339b3a09bd556 by=claude-auditor -->

* `APosteriori.PaperSpec.GridWP`. Context entry (the scheme with a source) reads the well-posedness
  in `𝒮_π` that Lemma A.2 (`B:lem:contstep`) and Appendix A.3 (`B:app:wp`) use: for every
  square-integrable adapted source the scheme has a unique solution. `GridWP D C T`: for every
  source `s` (adapted `L²` defects `χ`, `γ` (Brownian and jump parts as one pair), `φ`, and an
  `ℱ_N`-measurable `ζ`) and every `ℱ₀`-measurable `L²` datum `ξ₀`, some tuple solves the perturbed
  scheme of `C` with `X₀ = ξ₀` a.s., and every other such solution is at `Dπ`-distance `0`. Broader,
  as recorded: arbitrary drivers (the paper's are the Lévy grid drivers of step `T/N`) and every
  `L²` datum. It now elaborates with `Fin.instOfNat`: `D.ℱ 0` and `X 0` are the node-`0` σ-algebra
  and state (value `0`, by `rfl`); `Fin.fintype` enters only the sums of `Dπ` and the Euclidean
  norms, unchanged as the `Fintype` instance is unique. Meaning unchanged. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.PaperSpec.GridWP f9dd9f72c33683ebb11100c92e44e924 by=claude-auditor -->

* `APosteriori.PaperSpec.TwoSourceStability`. Context entry reads Proposition 3.5 (`B:prop:pert`,
  (`B:eq:pert`)) in the two-source form the proof of Lemma A.2 (`B:lem:contstep`) applies: tuples
  driven by `s¹`, `s²`, perturbation data `s¹ − s²`. The definition: on the enlarged basis, `n, m ≥
  1`, `T > 0`, jointly Borel coefficients with Assumptions 2.2–2.5, `τs > 0`, and on every grid with
  `0 < T/N < τs` and Convention 3.1, any two perturbed tuples following `C`, `Θ₁` starting at `ξ₀`,
  satisfy `Dπ(Θ₁, Θ₂) ≤ Cs (E|δX₀|² + E|ζ² − ζ¹|² + ∑ᵢ (T/N)(E|δχᵢ|² + E‖δγᵢ‖² + E|δφᵢ|²))`, `γ`
  pairing the Brownian and jump defects, `τs`, `Cs` functions of `(L, T, ‖G‖, c_G, α, β₁, β₂)` and
  the rank case. It now elaborates with `Fin.instOfNat`: `X 0` is the node-`0` state (value `0`, by
  `rfl`); the sums over `Fin N`, `Fin n`, `Fin m` use `Fin.fintype`, the unique instance, so they
  are the printed sums. Meaning unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.PaperSpec.TwoSourceStability b9e12a3d1c923658b5c6429d0ca690d0 by=claude-auditor -->

* `APosteriori.TrainBatch.IsForwardSimulated.mk`. Context entry (training batches) reads §8.2.1
  (`B:sec8:training-bound`): the candidates are forward simulated, `X̂` generated by the forward
  Euler recursion with the McKean–Vlasov terms at the same-batch empirical laws from the imposed
  initial condition, so `r₀ˣ = 0` and the forward residuals vanish. The constructor takes `initial`,
  `X^{(b)}_{a,0}(ω) = ξ^{(b)}_{a,0}(ω)`, and `step`, `X^{(b)}_{a,i+1} = X^{(b)}_{a,i} + (T/N) b(t_i,
  Θ^{(b)}_i, μ̂_i)_a + I^{(b)}_i (σ_{a·}, h_a)(t_i, Θ^{(b)}_i, μ̂_i)`, for every particle,
  coordinate, step and sample point, with `t_i = iT/N` and the realised increments of the particle's
  driver. Its only numeral on `Fin` is `0 : Fin (N + 1)`, now elaborated with `Fin.instOfNat`, whose
  value is `0` (by `rfl`): the initial node, as before. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.TrainBatch.IsForwardSimulated.mk 5a9f872969009d920000000000000000 by=claude-auditor -->

* `APosteriori.TrainBatch.resX`. Context entry (training batches) reads §8.2.1
  (`B:sec8:training-bound`): `Eπ^train` is (`B:eq:Epi`) with the interior coefficients at the
  same-batch empirical laws `μ̂ᵢ`, so its forward path is `C^X_i` of Definition 3.9 (`B:eq:CX`) read
  at `μ̂_j`. `resX b i a = X^{(b)}_{a,i+1} − X^{(b)}_{a,0} − ∑_{j ∈ Iic i} ((T/N) b(t_j, Θ^{(b)}_j,
  μ̂_j)_a + I^{(b)}_j (σ_{a·}, h_a)(t_j, Θ^{(b)}_j, μ̂_j))` for each particle and coordinate, `τ =
  T/N`, `t_j = jT/N`, the increment the realised one of the particle's driver. It now elaborates
  with `Fin.instOfNat`: `0 : Fin (N + 1)` has value `0` (by `rfl`), the initial node; `Iic i` is
  taken in `Fin.instLocallyFiniteOrderBot`, whose members are exactly the `j ≤ i`
  (`Finset.mem_Iic`), the printed `∑_{j=0}^{i}`. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.TrainBatch.resX 231f6d3ae9d4107ac70711b78b2ef1a7 by=claude-auditor -->

* `APosteriori.correctedFullTupleCoeffs`. Context entry reads §8.1.2 (`B:ssec:fulllaw-setup`): `n =
  m = d = 1`, `G = 1`, `b = 𝔪_t − β₁Y`, `σ = σ₀ − β₁Z`, `h(e) = h₀ − β₁U(e)`, `f = β₂X`, `g(x, ρ) =
  x`, with `𝔪_t = λ_X EX_t + λ_Y EY_t + λ_Z EZ_t + λ_U E∫_E U_t dν` in the drift only. The
  definition has these five coefficients on `H = ℝ × ℝ × ℝ^{1×1} × L²(ν; ℝ)`, the drift's statistic
  applied to the mean `∫ θ μ(dθ)` of the tuple law. Representation choices, as recorded: `β₁, β₂,
  λ`, the floors `σ₀ ∈ ℝ^{1×1}`, `h₀ ∈ L²(ν)` and the finite mark measure are free (printed: `β₁ =
  β₂ = 1`, `σ₀ = h₀ = 0.5`, `ν(E) = 1`). It has no numeral on `Fin`; `Fin.fintype` supplies the
  Euclidean norms on `ℝ¹` and `ℝ^{1×1}`, and the `Fintype` instance on `Fin k` is unique, so they
  are unchanged. Meaning unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.correctedFullTupleCoeffs 06241a8c6675b17a884f80267f2ff131 by=claude-auditor -->

* `APosteriori.correctedFullTupleStat`. Context entry reads the linear statistic of §8.1.2
  (`B:ssec:fulllaw-setup`), `𝔪_t = λ_X EX_t + λ_Y EY_t + λ_Z EZ_t + λ_U E∫_E U_t dν`, as the
  continuous linear map `(x, y, z, u) ↦ λ_X x + λ_Y y + λ_Z z + λ_U ∫_E u dν` on `H = ℝ × ℝ ×
  ℝ^{1×1} × L²(ν; ℝ)` with values in `ℝ¹` (`correctedFullTupleStat_apply` states this form), so that
  at the mean of `Law Θ_t` it is `𝔪_t` by linearity. Representation choices, as recorded: the `1 ×
  1` entry through `matOneEquiv`, any finite `ν` (printed: one mark, `ν(E) = 1`). It has no numeral
  on `Fin`; `Fin.fintype` gives the norms of `ℝ¹` and `ℝ^{1×1}`, and the `Fintype` instance on `Fin
  k` is unique, so the map and its continuity are unchanged. Meaning unchanged. Verdict: faithful
  with representation choices.
  <!-- def-review: APosteriori.correctedFullTupleStat d3e7acf94eaaf88163c608c3fa3d1c45 by=claude-auditor -->

* `APosteriori.discErr`. Context entry reads the left side of Proposition 6.6 (`B:prop:discerr`):
  `max_i (E|X_{t_i} − X^π_i|² + E|Y_{t_i} − Y^π_i|²) + ∑_i τ (E|Ž_i − Z^π_i|²_F + E‖Ǔ_i −
  U^π_i‖²_{L²(ν)}) + E|M^π_N|²`, with `Ž_i`, `Ǔ_i` the conditional cell averages of `B:def:Reg`.
  `discErr` takes the maximum over the nodes `k ≤ N` (as `𝒮_π` indexes the states), squared
  Euclidean norms as coordinate sums, `zCell`, `uCell` (`τ⁻¹ E[∫_{t_i}^{t_{i+1}} · ds | ℱ_{t_i}]`)
  for `Ž`, `Ǔ`, the integrand state of `Θπ`, and the drivers' step, `T/N` at the paper's drivers. It
  has no numeral on `Fin`; the maximum and sums range over `Finset.univ` of `Fin (N + 1)`, `Fin N`,
  `Fin n`, `Fin m` and `Fin m × Fin d` under `Fin.fintype`, which, the instance being unique, is
  every index as before. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.discErr 97f001d307a2d1014cdc20fa0fd13e12 by=claude-auditor -->

* `APosteriori.matOneEquiv`. Context entry reads the identification of `ℝ^{1×1}` with `ℝ¹` that
  §8.1.2 (`B:ssec:fulllaw-setup`) uses implicitly: the statistic adds `λ_Z EZ_t` for the `1 × 1`
  integrand `Z`. `matOneEquiv` is the linear isometry `EuclideanSpace ℝ (Fin 1 × Fin 1) ≃
  EuclideanSpace ℝ (Fin 1)` reindexing along `Equiv.prodUnique (Fin 1) (Fin 1)`, with `Unique (Fin
  1)` from `Fin.instUnique`; `matOneEquiv z 0 = z (0, 0)` (`matOneEquiv_apply`, which a scratch
  check confirms at the current instances): a `1 × 1` matrix goes to its entry. The norms now come
  from `Fin.fintype`; `Fin 1` has one element and the `Fintype` instance is unique, so the map and
  its isometry are unchanged. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.matOneEquiv b2dca3f3b88d14b3c08017224fc88cdd by=claude-auditor -->

* `APosteriori.nonlinMeanCoeffs`. Context entry reads §8.2.2 (`B:ssec:nonlinear-mean`): `b = 0.2m −
  y`, `σ = 0.5 − z`, `h = 0.5 − u`, `f = x + 0.2m + λ tanh(m/0.5)`, `g = x + 0.2m`, `m = E[X]`,
  unit-rate Poisson noise. `nonlinMeanCoeffs ν λ` is the linear benchmark at `G = 1`, `ā = c̄ = Ḡ =
  1/5`, `β₁ = β₂ = 1`, `σ₀ = 1/2` at the entry `(0, 0)`, `h₀` the constant `1/2` in `L²(ν)`, plus
  the driver term `λ tanh(x₀/(1/2))`; `m` is the state mean of the tuple law, the barycentre of `ρ`
  in `g`. The lemmas `evalB_nonlinMean`, `evalF_nonlinMean`, `evalG_nonlinMean`, `evalS_nonlinMean`,
  compiled at the current instances, give these values. Choices, as recorded: any finite `ν`, any
  real `λ` (printed `{0, 1}`). The numerals `0 : Fin 1` are now `Fin.instOfNat`, the only index of
  `Fin 1`. Meaning unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.nonlinMeanCoeffs 03ca6b6f1c0a0835eaeb2c02f6a1d17f by=claude-auditor -->

* `APosteriori.nonlinMeanDriver`. No passage is pinned; read against §8.2.2 (body.tex 1610-1623),
  which prints the driver f = x + 0.2m + λ tanh(m/0.5) and calls λ tanh(m/0.5) the added law term.
  The declaration is x ↦ single 0 (λ tanh(x 0 / (1/2))) on ℝ¹, so with m the state mean it is that
  term in the only coordinate; λ is a real parameter, the printed λ ∈ {0, 1} being instances. Its
  one Fin numeral, 0 : Fin 1, now elaborates with Fin.instOfNat, which is ⟨0, _⟩, the unique element
  of Fin 1, so x 0 and single 0 still name the only coordinate, and the Euclidean norm on ℝ¹
  (Fin.fintype) is still |x 0|; checked by examples. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.nonlinMeanDriver cf2b65ca114df2977cd728d304bdb133 by=claude-auditor -->

* `APosteriori.sineCellRem`. No passage is pinned; read against §8.1.3 (body.tex 1337-1340): the
  nonlinear terminal makes the centred one-step increment carry a component orthogonal to ΔW_i and
  ΔÑ_i. The declaration is R_i = e^{ikξ_i} − φ − φ(ikσ₀ΔW_i + J(cos(kh₀) − 1) + iJ(sin(kh₀))), with
  ξ_i, ΔW_i and J the cell maps of (σ₀, h₀), (1, 0) and (0, ·) over (iτ, (i+1)τ] and φ =
  sineStepChar τ k, as the definitions entry reads it. Representation choices kept: cell integrals
  as the cell map of a one-Brownian Lévy driver, h₀ in L²(ν), J(γ) split into real and imaginary
  parts. The numerals 0 : Fin 1 in σ₀ (0, 0) and in the Brownian unit now use Fin.instOfNat, the
  only index, and the sum over Fin 1 in the cell map (Fin.fintype) is its single term; checked that
  the cell map of (σ₀, h₀) is σ₀ ΔW plus the compensated integral of h₀. Meaning unchanged. Verdict:
  faithful with representation choices.
  <!-- def-review: APosteriori.sineCellRem 8ce10bd6b71512a9e447a1831ecfbc86 by=claude-auditor -->

* `APosteriori.sineCoeffs`. No passage is pinned; read against §8.1.3 (body.tex 1323-1326): X_{i+1}
  = X_i + σ₀ΔW_i + h₀ΔÑ_i, f(x) = β₂x, g(x) = ax + c_sin sin(kx). The declaration is the system on n
  = m = d = 1 with b = 0, σ = σ₀, h = h₀, f(t, θ, μ) = β₂ x, g(x, ρ) = ax + ε sin(kx), none
  depending on time or the law; each checked by rfl. Representation choices kept: ε for c_sin, σ₀ a
  1×1 matrix, h₀ in L²(ν; ℝ) for a general ν (the printed constant jump under unit-rate Poisson
  noise is an instance). Its value has no Fin numeral; the Fintype structures on Fin 1 and Fin 1 ×
  Fin 1 behind the Euclidean and L² norms are now Fin.fintype, and any two Fintype structures on a
  type have the same univ, so the norms and the meaning are unchanged. Verdict: faithful with
  representation choices.
  <!-- def-review: APosteriori.sineCoeffs 3e836cd50ccbfe3377c363b6d941bfc8 by=claude-auditor -->

* `APosteriori.sineDMbar`. No passage is pinned; read against §8.1.3 (body.tex 1337-1340), which
  says the exact discrete solution has a nonzero Kunita-Watanabe remainder M. The definitions entry
  reads the declaration as ΔM̄_i = ε Im(Ψ_{i+1} e^{ikX_i} R_i), the closed form of M_{i+1} − M_i;
  the declaration is ε Im(φ(k)^{N−(i+1)} e^{ikX_i} R_i), with φ = sineStepChar at τ = T/N, X_i the
  path at i.castSucc and R_i = sineCellRem over cell i, so Ψ_{i+1} = φ^{N−i−1} as printed (Ψ_i =
  φ^{N−i}). Its value has no Fin numeral: i.castSucc and the cast to ℕ are not instances, and
  Fin.fintype enters only through the Euclidean and L² types of σ₀ and h₀, where every Fintype
  structure on Fin 1 gives the same norm. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.sineDMbar ae2a406273c04260caf23a9014d8545d by=claude-auditor -->

* `APosteriori.sineFwdIntegrand`. No passage is pinned; read against §8.1.3 (body.tex 1323-1325),
  whose forward step X_{i+1} = X_i + σ₀ΔW_i + h₀ΔÑ_i has the integrand (σ₀, h₀) that the definitions
  entry names, in ℝ ⊕₂ L²(ν). The declaration takes row 0 of integrandCoordEquiv at (σ₀, h₀): its
  Brownian coordinate is σ₀ (0, 0) and its jump coordinate lpCoord ν 0 h₀, the only coordinate of h₀
  (rfl lemmas); checked that its first component is single 0 (σ₀ (0, 0)) and that its cell map is σ₀
  ΔW plus the compensated integral of h₀. The row index 0 : Fin 1 now elaborates with Fin.instOfNat,
  which is the unique element of Fin 1, and the Euclidean structures use Fin.fintype, which gives
  the same univ as any other; meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.sineFwdIntegrand e373c3e0431d7344226190285f3b1d1c by=claude-auditor -->

* `APosteriori.sineGammaIm`. No passage is pinned; read against §8.1.3 (body.tex 1340-1351), where
  the integrand pair (Z_i, U_i) is evaluated in closed form through the one-step characteristic
  function; that closed form needs the imaginary part sin(kh₀) of the jump profile e^{ikh₀} − 1, as
  the definitions entry reads it. The declaration is the L²(ν) class of e ↦ sin(k · lpCoord ν 0 h₀
  e), square-integrable since |sin x| ≤ |x|; checked that it is ν-a.e. e ↦ sin(k h₀(e)_0). The
  numeral 0 : Fin 1 now elaborates with Fin.instOfNat, the unique element of Fin 1, so lpCoord ν 0
  still takes the only coordinate of h₀, and the L² norm on ℝ¹-valued h₀ is unchanged under
  Fin.fintype. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.sineGammaIm 6e26181ad39d24ca1166ef0a94e05df6 by=claude-auditor -->

* `APosteriori.sineGammaRe`. No passage is pinned; read against §8.1.3 (body.tex 1340-1351), where
  the integrand pair (Z_i, U_i) is evaluated in closed form through the one-step characteristic
  function; that closed form needs the real part cos(kh₀) − 1 of the jump profile e^{ikh₀} − 1, as
  the definitions entry reads it. The declaration is the L²(ν) class of e ↦ cos(k · lpCoord ν 0 h₀
  e) − 1, square-integrable since |cos x − 1| ≤ |x|; checked that it is ν-a.e. e ↦ cos(k h₀(e)_0) −
  1. The numeral 0 : Fin 1 now elaborates with Fin.instOfNat, the unique element of Fin 1, so
  lpCoord ν 0 still takes the only coordinate of h₀, and the L² norm on ℝ¹-valued h₀ is unchanged
  under Fin.fintype. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.sineGammaRe 6e26181ad39d24ca17f7a9ceb2c36bff by=claude-auditor -->

* `APosteriori.sineRot`. No passage is pinned; read against §8.1.3 (body.tex 1340-1349), which
  prints Ψ_i = φ^{N−i} and the exact value process through Im(Ψ_i e^{ikX_i}). The declaration is
  sineStepChar(T/N, k)^{N − i} · exp(i k X_i(ω)) for i : Fin (N + 1), on the grid t_i = iτ, τ = T/N:
  the rotated character Ψ_i e^{ikX_i}, the natural subtraction N − i being exact since i ≤ N. Its
  value has no Fin numeral; the index enters through its cast to ℕ, and Fin.fintype appears only in
  the Euclidean and L² types of σ₀ and h₀, where every Fintype structure on Fin 1 gives the same
  norm. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.sineRot 7d2df9957c842bdb3cbae0ba2af23116 by=claude-auditor -->

* `APosteriori.sineStepChar`. No passage is pinned; read against §8.1.3 (body.tex 1340-1342): φ =
  E[e^{ik(σ₀ΔW_i + h₀ΔÑ_i)}]. The declaration is exp(τψ(u)) with ψ(u) = −u²σ₀(0, 0)²/2 + ∫ (e^{iuh₀}
  − 1 − iuh₀) dν, h₀ read as lpCoord ν 0 h₀ (checked by rfl): the Lévy-Khintchine form of that
  expectation for a cell of length τ, at u = k; the theorem integral_exp_sineCell states that it
  equals E[e^{iuξ_i}] for the cell map ξ_i of (σ₀, h₀). The numerals (0, 0) : Fin 1 × Fin 1 and 0 :
  Fin 1 now elaborate with Fin.instOfNat, the unique element of Fin 1, so they still pick the only
  entry of σ₀ and the only coordinate of h₀. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.sineStepChar 2b3f0128ec3a6e492360217079e79aae by=claude-auditor -->

* `APosteriori.sineYbar`. No passage is pinned; read against §8.1.3 (body.tex 1340-1349): Y_i = A_i
  X_i + c_sin Im(Ψ_i e^{ikX_i}), A_i = a + β₂(T − t_i), Ψ_i = φ^{N−i}. The declaration is (a + β₂(T
  − i·T/N)) X_i + ε Im(φ(k)^{N−i} e^{ikX_i}), with φ = sineStepChar at τ = T/N and t_i = iT/N;
  checked by rfl that its second term is ε Im(sineRot). ε stands for c_sin. Its value has no Fin
  numeral: the index i : Fin (N + 1) enters through its cast to ℕ, and Fin.fintype appears only in
  the Euclidean and L² types of σ₀ and h₀, where every Fintype structure on Fin 1 gives the same
  norm. Meaning unchanged. Verdict: faithful.
  <!-- def-review: APosteriori.sineYbar f53d2f2de8c4d9833a3fc7c95a417581 by=claude-auditor -->

* `APosteriori.sineZbar`. No passage is pinned; read against §8.1.3 (body.tex 1340-1351), where
  (Z_i, U_i) come from Lemma B:lem:kw's identities in closed form. The declaration is A_{i+1}(σ₀,
  h₀) + εkσ₀ Re c (1, 0) + ε Im c (0, cos(kh₀) − 1) + ε Re c (0, sin(kh₀)), c = Ψ_i e^{ikX_i},
  A_{i+1} = a + β₂(T − (i+1)T/N). Projecting the centred increment A_{i+1}ξ + ε
  Im(Ψ_{i+1}e^{ikX_i}(e^{ikξ} − φ)) onto ΔW and the jump integrals gives these coordinates.
  Representation choices kept: (Z_i, U_i) as one element of ℝ¹ ⊕₂ L²(ν), h₀ general. The numerals 0
  : Fin 1 in σ₀ (0, 0) and the Brownian unit now use Fin.instOfNat, the unique element of Fin 1;
  checked that the Brownian coordinate is A_{i+1}σ₀ + εkσ₀ Re c and the jump coordinate as above.
  Meaning unchanged. Verdict: faithful with representation choices.
  <!-- def-review: APosteriori.sineZbar 0d2e0a84ec0db7bd891684d4725f03dc by=claude-auditor -->

## Readings at `0f005307`

Each declaration whose passage, clause or statement changed at the re-pin to `0f005307` is read
again by `claude-auditor`, beside every passage of that revision that names it, the statement
first and an earlier reading only afterwards; each entry says what changed since. Its marker
records the digest of every passage read.

* `APosteriori.PaperSpec.rem_nodewise_regular` (`B:rem:nodewise`). Reading at `0f005307`.
  B:rem:nodewise (body.tex 369–396; this clause is the first paragraph, 370–373): under Assumption
  5.4 (ω(τ) → 0, ω the growth-weighted time modulus (5.3)), continuity of b, σ, h, f in that norm
  carries the structural inequalities, which Assumptions 2.3 and 2.5 impose for a.e. t (the
  interior Lipschitz bound and (2.7), over all pairs of 𝒟_t), to every t < T; "take s ↓ t outside
  the exceptional null set, using ℱ_t ⊆ ℱ_s" is a proof step; so Convention 3.1 holds at every
  evaluation node tᵢ < T. The remark prints no hypothesis besides Assumption 5.4; the structural
  inequalities are those of the standing assumptions of §2.3 (titled "Standing assumptions", and
  "imposed on this enlarged basis", line 142). The proposition: on the enlarged basis, for n, m ≥ 1,
  T > 0 and all L, α, β₁, β₂, G, C, ξ₀ with joint Borel measurability (§2.2), Assumption 2.2,
  Assumption 2.3 with L, rank G = min(m, n), Assumption 2.5 with G, α, β₁, β₂ and CoeffTimeRegular
  T C (Assumption 5.4 with s, t ∈ [0, T]): LipInteriorAt with L and Mono27At with G, β₁, β₂ at every
  t ∈ [0, T), and Convention31 with the same L, G, β₁, β₂ on every grid N (nodes i < N).
  Representation choices: the standing Assumptions 2.2–2.5 are read as in force and both halves are
  concluded together; the node constants are those of the a.e. assumptions ("extends" the same
  inequalities); "every coefficient evaluation time tᵢ < T" is the nodes i < N. Not printed in the
  remark and not used by its argument: Assumption 2.2 (OriginValues), the full rank of G, the
  terminal halves of 2.3 and 2.5 and the admissible constants; in particular a reader holding only
  Assumption 2.3 (the hypothesis of Theorem 4.1(i)) cannot take the node Lipschitz half from this
  proposition. Under the standing-assumption reading this is no narrowing of what the remark
  says. Change since the earlier reading: renumbering only (Assumption 6.4 → 5.4, (5.3)); the
  earlier verdict was "faithful". Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_regular ed839d34f480cba13dc0dec0db78cbd8 by=claude-auditor source=B:rem:nodewise@924684fcf015206a5f10278a6f5d624a09a25f39e34a53899aa1475d9568735c -->

* `APosteriori.PaperSpec.rem_nodewise_redefine_exceptional` (`B:rem:nodewise`). Reading at
  `0f005307`. B:rem:nodewise (body.tex 375–392): without that regularity, the coefficients are
  redefined on the exceptional time set (the single null set of §2.3, lines 221–222, off which the
  a.e. interior conditions of Assumptions 2.3 and 2.5 hold for every pair of 𝒟_t) by (b, σ, h, f)
  := (−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx); these maps meet (2.7) with equality and the Lipschitz bound
  with L̂ = max{L, β₁‖G‖, β₂‖G‖}; "the resulting nodewise bounds are uniform in the grid; all
  discrete constants and mesh restrictions then use L̂ in place of L". The proposition: on the
  enlarged basis, n, m ≥ 1, T > 0, under joint Borel measurability and Assumptions 2.2, 2.3 (L),
  rank G = min(m, n) and 2.5 (G, α, β₁, β₂): (a) there is a measurable Lebesgue-null S ⊆ [0, T] off
  which LipInteriorAt (L) and Mono27At (G, β₁, β₂) hold at every t ∈ [0, T]; (b) for every such S,
  redefineOn C S G β₁ β₂ (the linear maps of linearGenerator at t ∈ S, C at t ∉ S, g kept)
  satisfies Convention31 with L̂ = max(L, β₁‖G‖, β₂‖G‖), ‖G‖ = ‖GX G‖ the operator norm, and G, β₁,
  β₂, on every grid N. Representation choices: "the exceptional time set" is any Borel null
  S ⊆ [0, T] off which the interior conditions hold, not a minimal one (Borel measurability is not
  printed; it keeps the representatives Borel, as Convention 3.1's "pointwise Borel
  representatives" asks); "uniform in the grid" is one L̂ for all N; the standing assumptions are
  read as in force (2.2 and the rank condition are not used). Not covered by this or any clause:
  "all discrete constants and mesh restrictions then use L̂ in place of L" presupposes that the
  redefined system meets the hypotheses of Proposition 3.5 and Theorems 3.6 and 4.1 with L̂ (joint
  Borel measurability, Assumption 2.2, Assumption 2.3 with L̂, Assumption 2.5 with G, α, β₁, β₂);
  no frozen proposition states it (the scope note names implementation lemmas, which are not
  acceptance clauses). Change since the earlier reading: the passage's wording only; the earlier
  reading did not mention the uncovered sentence. Verdict: faithful with representation choices
  (for what it states; the uncovered sentence is in Findings).
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_redefine_exceptional ed839d34f480cba157a4c59d05392164 by=claude-auditor source=B:rem:nodewise@924684fcf015206a5f10278a6f5d624a09a25f39e34a53899aa1475d9568735c -->

* `APosteriori.PaperSpec.rem_nodewise_linear_Lhat` (`B:rem:nodewise`). Reading at `0f005307`.
  B:rem:nodewise (body.tex 375–390): the maps (b, σ, h, f) = (−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx) at
  θ = (x, y, z, u) ∈ ℋ are linear and law-independent, meet the interior inequality of Assumption
  2.5 with equality, and the Lipschitz bound of Assumption 2.3 with L̂ = max{L, β₁‖G‖, β₂‖G‖}. The
  proposition: for every mark space, n, m, d, G, L, t and β₁, β₂ ≥ 0, every θ, θ' ∈ ℋ and laws
  μ, μ', with C = linearGenerator G β₁ β₂ (Gᵀ the adjoint of G on each channel, no time or law
  argument used): |δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤ L̂(|δx| + |δy| + |δz|_F + ‖δu‖_{L²(ν)}), and
  pairing27 (the integrand of the left side of (2.7)) equals −β₁(|Gᵀδy|² + |Gᵀδz|²_F + ‖Gᵀδu‖²) −
  β₂|Gδx|². Representation choices: both statements hold pointwise at every time, point and pair of
  laws, not only in expectation on 𝒟_t (the pointwise identity gives equality of the expectations
  for square-integrable inputs); the W₂ term of Assumption 2.3 is dropped, which strengthens the
  bound since the maps ignore the law and L̂ ≥ 0; linearity and law independence are carried by the
  definition linearGenerator; β₁, β₂ ≥ 0 as Assumption 2.5 has them. Unchanged since the earlier
  reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_linear_Lhat ed839d34f480cba198691262a157ba77 by=claude-auditor source=B:rem:nodewise@924684fcf015206a5f10278a6f5d624a09a25f39e34a53899aa1475d9568735c -->

* `APosteriori.PaperSpec.rem_nodewise_choices_model` (`B:rem:nodewise`). Reading at `0f005307`.
  B:rem:nodewise (body.tex 393): changing representatives on the exceptional set leaves the
  continuous model unchanged. The proposition: on the enlarged basis, T > 0, for every L, C, C' and
  Lebesgue-null S (outer measure; S need not be measurable nor an exceptional set) with AgreeOff S
  C C' (b, σ, h, f equal at every t ∉ S, θ, μ; the same g), C and C' jointly Borel, C with the
  origin values of Assumption 2.2 and Assumption 2.3 with L: for every ξ₀ and every (X, Y, Z, U),
  ContinuousSolution for C iff ContinuousSolution for C' (a solution of (1.1) in 𝒮 on the
  enlarged basis). Representation choices: "the continuous model" is the solution set of (1.1) in
  𝒮 from every initial datum; S is any null set (broader than the exceptional set); C' is only
  Borel (broader); C carries Assumption 2.3, which "the exceptional set" presupposes, and the origin
  values of Assumption 2.2, a standing assumption not printed in the remark; g, which has no time
  argument, is shared. Unchanged since the earlier reading. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_choices_model ed839d34f480cba1f6681d54d7726364 by=claude-auditor source=B:rem:nodewise@924684fcf015206a5f10278a6f5d624a09a25f39e34a53899aa1475d9568735c -->

* `APosteriori.PaperSpec.lem_kw` (`B:lem:kw`). Reading at `0f005307`. B:lem:kw (body.tex
  446–467): on the standing basis (usual augmentation of the filtration of W, N and an independent
  F₀; ν σ-finite on a countably generated E) and the grid t_i = iτ, every R ∈ L²(Ω, F_{t_{i+1}};
  ℝᵐ) with E_i[R] = 0 decomposes uniquely as R = Z ΔW_i + ∫_E U(e) ΔÑ_i(de) + ΔM with
  Z ∈ L²(Ω, F_{t_i}; ℝ^{m×d}), U ∈ L²(Ω, F_{t_i}; L²(ν; ℝᵐ)), ΔM ∈ L²(Ω, F_{t_{i+1}}; ℝᵐ)
  admissible in the sense of Definition 3.3 (E_i[ΔM] = 0, E_i[ΔM ΔW_iᵀ] = 0,
  E_i[ΔM (∫a ΔÑ_i)ᵀ] = 0 for every square-integrable F_{t_i}-measurable a); Z = τ⁻¹E_i[R ΔW_iᵀ];
  U is characterised weakly by E_i[⟨R, ∫a ΔÑ_i⟩] = τ∫⟨U(e), a(e)⟩ν(de) for every such a. The
  proposition: for every probability space carrying a Lévy driver D = (W, N) (d-dimensional W,
  Poisson random measure of intensity dt ν), every initial σ-algebra 𝒢₀ independent of the driver,
  τ > 0, N and i < N, and every R = (R_c)_{c<m} with each R_c ∈ L², measurable for the enlarged
  filtration at (i + 1)τ and with E_i[R_c] = 0: there are Z_c ∈ ℝᵈ, U_c ∈ L²(ν), ΔM_c such that
  for each c (Z_c, U_c, ΔM_c) is a decomposition (Z_c, U_c square integrable and measurable at
  iτ, ΔM_c square integrable, measurable at (i + 1)τ and admissible, R_c = Σ_j Z_{cj}ΔW_i^j +
  ∫U_c ΔÑ_i + ΔM_c a.s.); every other such triple agrees with it a.s.; Z_{cj} =
  τ⁻¹E_i[R_c ΔW_i^j] a.s.; E_i[R_c ∫a ΔÑ_i] = τ∫U_c a dν a.s. for every square-integrable
  F_{t_i}-measurable a : Ω → L²(ν; ℝ); and every square-integrable F_{t_i}-measurable U'
  satisfying that identity for all a equals U_c a.s. Representation choices: coordinatewise
  encoding (Z as m rows in ℝᵈ, U as m elements of L²(ν; ℝ)); admissibility and the weak identity
  with scalar test integrands, equivalent to the matrix and vector forms by linearity in a
  (take a = a_c e_c, then sum over c); the filtration is enlJoint, the usual augmentation of the
  driver's filtration joined with 𝒢₀; ∫a ΔÑ_i for a random a is the L²-extended cell increment,
  1_s ∫u dÑ on simple integrands 1_s u; τ and N are independent and no horizon enters; "U
  characterised weakly" is the weak identity together with its uniqueness. Neither broader nor
  narrower in substance. Changed since the earlier reading: the passage is unchanged;
  B:rem:finiteinf no longer names this declaration. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_kw ed839d34f480cba141360a50463d2e33 by=claude-auditor source=B:lem:kw@f9dcdf6a2e82eabc5dcf9c766c43f3989542a1b5ca259caa8b8a105c5cad47a8 -->

* `APosteriori.PaperSpec.thm_eff` (`B:abstract`, `B:intro:contributions`, `B:intro:equiv`,
  `B:thm:discrete`). Reading at `0f005307`. B:thm:discrete (body.tex 569–579, item (i)): with the
  representatives of Convention 3.1 and under Assumption 2.3, whenever (3.1)–(3.2) has a solution
  Θπ, Eπ ≤ C_eff Dπ (Dπ against Θπ) on any grid, C_eff ≲ (1 + T)²(1 + L)² depending only on L and
  T. B:abstract (aposteriori_master.tex 30–31): efficiency needs neither monotonicity nor a mesh
  restriction. B:intro:contributions (113): the efficiency bound requires only Lipschitz
  continuity. B:intro:equiv (62): the efficiency half holds on arbitrary grids. The proposition:
  there are C_eff : ℝ → ℝ → ℝ and K with C_eff(L, T) ≤ K(1 + T)²(1 + L)² for L, T ≥ 0, fixed first;
  for every basis, mark space, n, m, d, T, L, C, ξ₀ and N ≥ 1 with T/N > 0, under joint Borel
  measurability, Assumption 2.3 with L and LipInteriorAt with L at every node i < N, every exact
  discrete solution Θπ with X₀ = ξ₀ and every candidate Θ: Eπ(Θ) ≤ C_eff(L, T) Dπ(Θ, Θπ), Eπ of
  Definition 3.7 evaluated along the candidate at its own laws. No Assumption 2.2, G, Assumption 2.5
  or mesh condition. Representation choices: "≲" as an absolute K; Convention 3.1 read as its
  Lipschitz half, the only one item (i) uses; "whenever a solution exists" as all exact solutions.
  Change since the earlier reading: Theorem 4.1 of 7bff188a is now item (i) of Theorem 4.1, word for
  word. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-auditor source=B:thm:discrete@b12cd0dad26f0bbd9f1721c8cebd272d9803ce62c28eb0ab6994be7ca6e05f7a source=B:abstract@1edf5c0e79389fd7531d3522abb3bf698c0d8f51534ddf6bfb93371667484de0 source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:contributions@4e1051df1c29a028265edf83fb78e4cee040f722a20231c833f163110b1a0521 -->

* `APosteriori.PaperSpec.thm_rel` (`B:intro:contributions`, `B:thm:discrete`). Reading at
  `0f005307`. B:thm:discrete (body.tex 569, 581–587, item (ii)): with the representatives of
  Convention 3.1 and under Assumptions 2.2–2.5 there are τ₀ > 0 and C < ∞, depending only on L, T,
  ‖G‖, c_G, α, β₁, β₂ and the rank case, with Dπ ≤ C Eπ for every 0 < τ < τ₀. B:intro:contributions
  (113–114): reliability additionally uses monotonicity and a sufficiently fine grid (the sentence
  does not mention Assumption 2.2 or the full rank of G, which item (ii) and the proposition carry;
  it says "uses", not "only", so it does not contradict them). The proposition: τ₀, C functions of
  (L, T, ‖G‖, c_G, α, β₁, β₂, compare m n), fixed first; on the enlarged basis, n, m ≥ 1, T > 0,
  under joint Borel measurability and Assumptions 2.2–2.5 (rank G = min(m, n)): τ₀ > 0 and, for
  every N ≥ 1 with Convention31 (same L, G, β₁, β₂) and T/N < τ₀, every exact solution Θπ with
  X₀ = ξ₀ and every candidate Θ, Dπ(Θ, Θπ) ≤ C Eπ(Θ). Representation choices: constants as
  functions quantified first; Convention 3.1 at the grid with the assumption constants. Change
  since the earlier reading: Theorem 4.2 of 7bff188a is now item (ii) of Theorem 4.1, word for word.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_rel ed839d34f480cba1a7b3008b207f9315 by=claude-auditor source=B:thm:discrete@b12cd0dad26f0bbd9f1721c8cebd272d9803ce62c28eb0ab6994be7ca6e05f7a source=B:intro:contributions@4e1051df1c29a028265edf83fb78e4cee040f722a20231c833f163110b1a0521 -->

* `APosteriori.PaperSpec.thm_discrete` (`B:abstract`, `B:eq:intro-equiv`, `B:intro:contributions`,
  `B:intro:equiv`, `B:intro:opening`, `B:thm:discrete`). Reading at `0f005307`. B:thm:discrete
  (body.tex 568–596; the consequence at 590–595): with the representatives of Convention 3.1, under
  Assumptions 2.2–2.5, for 0 < τ < τ₀, c Eπ ≤ Dπ ≤ C Eπ with c := C_eff⁻¹ and the constants of
  items (i)–(ii). B:abstract (master 19–29): a two-sided estimate under full-tuple law dependence,
  law argument the joint law of (X, Y, Z, U) with U ∈ L²(ν), σ-finite intensity, for any
  square-integrable adapted candidate with an admissible orthogonal martingale, against the exact
  Euler solution, on fine grids under monotonicity. B:intro:opening (4–6) and B:intro:contributions
  (111–112): the two-sided discrete estimate under full-tuple law dependence with an L²(ν)-valued
  jump integrand. B:intro:equiv and B:eq:intro-equiv (56–62): (1.4), equivalence on fine grids under
  the monotonicity assumption of §2. The proposition: C_eff(L, T) and K with 0 < C_eff(L, T) ≤
  K(1 + T)²(1 + L)² for L, T ≥ 0, and τ₀, C functions of (L, T, ‖G‖, c_G, α, β₁, β₂, compare m n),
  all fixed before the dimensions, the mark space and the basis; on the enlarged basis (any
  σ-finite countably generated ν, coefficients with a law argument in P₂(ℋ), h with values in
  L²(ν; ℝⁿ)), n, m ≥ 1, T > 0, under joint Borel measurability and Assumptions 2.2–2.5 (rank G =
  min(m, n)): τ₀ > 0 and, for every N ≥ 1 with Convention31 and T/N < τ₀, every exact solution Θπ
  with X₀ = ξ₀ and every candidate Θ, C_eff⁻¹ Eπ ≤ Dπ ≤ C Eπ. Representation choices: "with the
  constants from (i)–(ii)" is read as constants of the printed kind (an efficiency constant of the
  printed growth, now required positive so that c is defined, and reliability constants of the
  printed dependence), quantified in this proposition, not literally those of thm_eff and thm_rel;
  Convention 3.1 at the grid. The prose passages ask nothing the proposition lacks. Change since
  the earlier reading: Theorem 4.3 of 7bff188a is now the consequence (4.3) of Theorem 4.1, with the
  same content. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_discrete ed839d34f480cba104a4aad1f4e3d993 by=claude-auditor source=B:thm:discrete@b12cd0dad26f0bbd9f1721c8cebd272d9803ce62c28eb0ab6994be7ca6e05f7a source=B:abstract@1edf5c0e79389fd7531d3522abb3bf698c0d8f51534ddf6bfb93371667484de0 source=B:intro:opening@c386c9738dfc27f101dd6f8196fee34d2ed6691e9d9e49aa4e066756e201ec59 source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:contributions@4e1051df1c29a028265edf83fb78e4cee040f722a20231c833f163110b1a0521 source=B:eq:intro-equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 -->

* `APosteriori.PaperSpec.lem_regvanish` (`B:lem:regvanish`). Reading at `0f005307`.
  B:lem:regvanish (body.tex 782–788): under Assumptions 2.2–2.3 (with the standing joint Borel
  measurability of §2.2), for any square-integrable solution Θ = (X, Y, Z, U) ∈ 𝒮 of (1.1),
  Reg(τ) → 0 as τ → 0, where (Definition 5.2, lines 761–780) Reg(τ) = max_i sup_{t∈[t_i,t_{i+1}]}
  (E|X_t − X_{t_i}|² + E|Y_t − Y_{t_i}|²) + Σ_i E∫_{t_i}^{t_{i+1}} (|Z_s − Ž_i|²_F + ‖U_s −
  Ǔ_i‖²_{L²(ν)}) ds with Ž_i = τ⁻¹E_i[∫_{t_i}^{t_{i+1}} Z_s ds], Ǔ_i likewise. The proposition: on
  the enlarged basis of a Lévy driver, for n, m ≥ 1, T > 0, L, coefficients C, ξ₀ with the joint
  Borel measurability, Assumption 2.2 and Assumption 2.3 at L, and every (X, Y, Z, U) that is a
  continuous solution in 𝒮 (ContinuousSolution), reg(T, N) → 0 in [0, ∞] as N → ∞.
  Representation choices: τ → 0 read along the uniform grids τ = T/N, on which Reg is defined;
  Reg valued in [0, ∞] (the limit makes it finite for large N); Ž_i, Ǔ_i as conditional cell
  averages (b − a)⁻¹E[∫_{[a,b]} · ds | F_a]; the class 𝒮 as the dependency's weak solution with
  sup_t E|X_t|², sup_t E|Y_t|² < ∞ and an existential representative of the jump coefficient
  (pinned in B:sec2:solution-class); the joint Borel measurability of §2.2 an explicit
  hypothesis; n, m ≥ 1 and T > 0 assumed (degenerate cases excluded). Neither broader nor
  narrower. Changed since the earlier reading: Lemma 6.3 is now Lemma 5.3; the passage is
  unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_regvanish ed839d34f480cba16462c58f8cd22690 by=claude-auditor source=B:lem:regvanish@70356520cb4cde579b8199c77e47083bd8f8e1a7449efba504d8d0a7b6c79472 -->

* `APosteriori.PaperSpec.thm_cont` (`B:abstract`, `B:fig:regimes`, `B:intro:contributions`,
  `B:intro:opening`, `B:thm:cont`). Reading at `0f005307`. B:thm:cont (body.tex 863–874; this
  clause is the first assertion, the rate at 875–881 being rem_cont_rate): under Assumptions
  2.2–2.5 and 5.4 on the standing Brownian–Poisson basis there are 0 < c ≤ C < ∞ and τ₀ > 0 with
  (c Eπ − C(ω(τ)² + Reg(τ)))₊ ≤ Dc ≤ C(Eπ + ω(τ)² + Reg(τ)) for every 0 < τ < τ₀, ω of (5.3) and
  Reg of (5.2) both vanishing as τ → 0, the constants depending on those of Theorem 4.1 and on the
  continuous solution's L²-moment bound; Dc is Definition 5.1, against the unique solution of
  §5's preamble. B:abstract (master 32–33): the estimate extends to continuous time up to a
  remainder vanishing with the mesh. B:intro:opening (4–6) and B:intro:contributions (118–119): the
  same extension. B:fig:regimes (1596–1601): the plot illustrates Theorem 5.6, and "its lower bound
  is vacuous when Eπ = 0", which the proposition's lower bound c·0 − K(…) = 0 in [0, ∞] bears out;
  the rest of the caption is empirical. The proposition: τ₀ a function of (L, T, ‖G‖, c_G, α, β₁,
  β₂, compare m n) and c, K functions of those and of freezeMoment (T(1 + 2(sup_t E|X_t|² +
  sup_t E|Y_t|²)) + 2(E∫|Z|² + E∫‖U‖²)), fixed first; on the enlarged basis, n, m ≥ 1, T > 0,
  under joint Borel measurability, Assumptions 2.2–2.5 and CoeffTimeRegular, for every solution
  (X, Y, Z, U) of (1.1) in 𝒮: τ₀ > 0, 0 < c ≤ K < ∞, ω(T/N)² + Reg(T/N) → 0 as N → ∞, and for every
  N with T/N < τ₀ and every candidate Θ, c Eπ − K(ω(T/N)² + Reg(T/N)) ≤ Dc ≤ K(Eπ + ω(T/N)² +
  Reg(T/N)), with truncated subtraction in [0, ∞] for (·)₊. Representation choices: τ = T/N on
  uniform grids, "as τ → 0" as N → ∞ (the vanishing of the sum gives each term's); ω, Reg and Dc in
  [0, ∞]; "the L²-moment bound" as the functional freezeMoment; τ₀ independent of the moment
  (consistent with "depend on those of Theorem 4.1"); every solution in 𝒮, not only the unique one;
  no Convention 3.1 hypothesis, as printed (Remark 3.2's first paragraph supplies it under 5.4).
  Change since the earlier reading: Theorem 6.7 is now 5.6 (Assumption 6.4 → 5.4) and absorbs the
  former Remark 6.8 as its last sentence, which is rem_cont_rate; the first assertion is unchanged.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_cont ed839d34f480cba1bc0b6f5034ece1ba by=claude-auditor source=B:thm:cont@9967c19295e94fb2b87ed7c60296b15cf870c48282f70785dad1a75c207764ab source=B:abstract@1edf5c0e79389fd7531d3522abb3bf698c0d8f51534ddf6bfb93371667484de0 source=B:intro:opening@c386c9738dfc27f101dd6f8196fee34d2ed6691e9d9e49aa4e066756e201ec59 source=B:intro:contributions@4e1051df1c29a028265edf83fb78e4cee040f722a20231c833f163110b1a0521 source=B:fig:regimes@d0848edb3a368272e0168556ce571548ca31fe522ab74e9f1ffe3b9252dc6d44 -->

* `APosteriori.PaperSpec.rem_cont_rate` (`B:abstract`, `B:intro:contributions`,
  `B:sec5:rate-condition`, `B:thm:cont`). Reading at `0f005307`. B:thm:cont (body.tex 863–881):
  under Assumptions 2.2–2.5 and 5.4 on the standing Brownian–Poisson basis there are
  0 < c ≤ C < ∞ and τ₀ > 0 with (c Eπ − C(ω(τ)² + Reg(τ)))₊ ≤ Dc ≤ C(Eπ + ω(τ)² + Reg(τ)) for
  0 < τ < τ₀ (5.5), the constants depending on those of Theorem 4.1 and on the solution's
  L²-moment bound; its last sentence (875–881) adds: if moreover ω(τ) = O(τ^{1/2}) and
  Reg(τ) = O(τ) as τ ↓ 0, then for a possibly smaller τ₀ and a possibly larger C, depending also
  on these regularity bounds, (c Eπ − Cτ)₊ ≤ Dc ≤ C(Eπ + τ) (5.6), the c being that of (5.5); the
  proof (913–915) gets (5.6) from R_τ = O(τ). B:abstract (aposteriori_master.tex 32–35): the
  continuous remainder "becomes O(τ) when the coefficient time modulus is O(τ^{1/2}) and the
  solution has first-order path regularity", first-order path regularity being Reg(τ) = O(τ) by
  body.tex 917–918. B:intro:contributions (body.tex 118–120): item (B), the same with "the
  path-regularity modulus is O(τ)". B:sec5:rate-condition (body.tex 917–922): "The condition
  Reg(τ) = O(τ) in (5.6) is imposed separately", i.e. it is a hypothesis of the rate assertion,
  not derived from the assumptions; 918–921 discuss cited work (not formal); 921–922 is
  prop_benchreg_moduli. The proposition: there are functions τ₀ of (L, T, ‖G‖, c_G, α, β₁, β₂,
  rank case), c and K of these and of the moment constant freezeMoment
  (T(1 + 2(sup E|X|² + sup E|Y|²)) + 2(E∫|Z|² + E∫‖U‖²)), and K_rate of these and of (K_ω, K_R),
  such that for every σ-finite ν, n, m ≥ 1, d, T > 0, coefficients with the joint Borel
  measurability of §2.2, Assumptions 2.2, 2.3, 2.4 (rank G = min(m, n)), 2.5 and 5.4
  (CoeffTimeRegular), and every continuous solution in 𝒮: (a) 0 < τ₀, 0 < c ≤ K < ∞ and the
  two-sided bound (5.5) on every grid T/N < τ₀ for every candidate in 𝒮_π; (b) for all K_ω,
  K_R ≥ 0, if eventually in N both ω(T/N) ≤ K_ω (T/N)^{1/2} and Reg(T/N) ≤ K_R T/N, then
  c ≤ K_rate < ∞ and, eventually in N, every candidate has c Eπ − K_rate T/N ≤ Dc ≤
  K_rate (Eπ + T/N), with the same c. Representation choices: O(·) as an explicit constant, K_rate
  a function of it; both rate hypotheses read along τ = T/N eventually in N (for Reg the only
  reading, Reg being defined per grid; for ω equivalent to the real-variable rate because ω is
  nondecreasing in τ); "a possibly smaller τ₀" as an existential N₀, uniform over candidates (the
  O-thresholds are themselves unspecified, so no explicit formula is lost); constants as
  existential functions of the named data; (·)₊ as truncated subtraction in [0, ∞]; Eπ through
  ofReal of the real estimator (nonnegative). τ₀ of (5.5) independent of the moment, which the
  paper permits it to depend on (a mild strengthening). Convention 3.1 is not assumed (Remark 3.2
  gives it under Assumption 5.4), as in the theorem. All four passages agree with (b); the
  abstract's "first-order path regularity" is the hypothesis Reg = O(τ) itself. Unchanged in
  substance from the earlier readings (then Remark 6.8 / Theorem 6.7). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_cont_rate ed839d34f480cba187fef5dea0650d02 by=claude-auditor source=B:thm:cont@9967c19295e94fb2b87ed7c60296b15cf870c48282f70785dad1a75c207764ab source=B:abstract@1edf5c0e79389fd7531d3522abb3bf698c0d8f51534ddf6bfb93371667484de0 source=B:intro:contributions@4e1051df1c29a028265edf83fb78e4cee040f722a20231c833f163110b1a0521 source=B:sec5:rate-condition@20534db9a0426d2660bfd92fb2afabbd2e528f15cba74f8a740767b2bbe592a3 -->

* `APosteriori.PaperSpec.prop_benchreg_moduli` (`B:prop:benchreg`, `B:sec5:rate-condition`).
  Reading at `0f005307`. B:prop:benchreg (body.tex 1000–1005): for the linear benchmark of §6.1.1
  (body.tex 929–943: b = ā G⁺G EX − β₁GᵀY, σ = σ₀ − β₁GᵀZ, h(e) = h₀ − β₁GᵀU(e),
  f = β₂GX + c̄ G EX, g = GX + Ḡ G EX, T = 1, one mark of mass ν(E), the reported settings, each
  admissible by Remark D.1) and for its weighted infinite-activity variant of §6.1.5 (body.tex
  1143–1169: E = (0, 1], ν = Λe⁻² de, profile χ_∞(e) = eχ(e), scalar G = 1), the path-regularity
  modulus (5.2) satisfies Reg(τ) = O(τ). The proof (appendices.tex 873–927) treats both profiles
  (H₀ = h₀ or h₀χ_∞ ∈ L²(ν)) and shows (i) integrand projection error ≤ T L_*² τ² and (ii)–(iii)
  state and value increments O(τ). B:sec5:rate-condition (body.tex 921–922): "We verify this
  condition [Reg(τ) = O(τ)] for the affine benchmarks in Proposition 6.2". The proposition: for
  every σ-finite ν on a countably generated E, n, m ≥ 1, d, T > 0, G of full rank, β₁ > 0,
  β₂ ≥ 0 with β₂ > 0 if m > n, c̄ ≥ 0, Ḡ ≥ 0, ā²c_G/4 < (β₂ + c̄)β₁, every σ₀ ∈ ℝ^{n×d},
  h₀ ∈ L²(ν; ℝⁿ), ξ₀, and every continuous solution in 𝒮 of benchCoeffs (the printed
  coefficients, G⁺G as the orthogonal projection onto (ker G)^⊥, EX as the state mean of the
  law), there are finite K_S, K_I, K_R with, for every N, the state part of Reg(T/N) ≤ K_S T/N,
  the integrand part ≤ K_I (T/N)² and Reg(T/N) ≤ K_R T/N. Representation choices: O(τ) as a
  bound uniform over all N with constants depending on the instance and solution; the two
  benchmarks as one family indexed by (ν, h₀, parameters) — the single mark is ν = ν(E)δ_{e₀}
  with constant h₀, the infinite-activity variant ν = Λe⁻² de with floor h₀χ_∞ and G = 1; general
  dimensions and horizon. Broader than printed: every dimension, horizon, σ-finite ν and floor,
  and the two proof-step bounds (state O(τ), integrand O(τ²)) are added as conjuncts — both are
  printed in the proof, so they are consistent with the passage. The parameter range contains
  every reported setting (ā = c̄ = Ḡ ∈ {0.2, 0.15}, β₁ = β₂ ∈ {1, 2, 0.3}, the three rank regimes,
  σ₀ = 0, each meeting the determinant condition at its c_G), so the printed proposition is an
  instance; it is not exactly Remark D.1's range (see Findings: c̄ ≥ 0 is an added restriction),
  which does not narrow the printed claim. Changed since the earlier reading: Proposition 8.2 →
  6.2, and the infinite-activity extension (formerly a separate Remark D.1) is now in the
  proposition and its proof; the proposition covers it as before. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_benchreg_moduli ed839d34f480cba134b21a65f1948b94 by=claude-auditor source=B:prop:benchreg@8d25e26e430955b2d47bc3ccff81f332c18e31ebd6d6890f532b59883453524e source=B:sec5:rate-condition@20534db9a0426d2660bfd92fb2afabbd2e528f15cba74f8a740767b2bbe592a3 -->

* `APosteriori.PaperSpec.prop_benchreg_continuous` (`B:prop:benchreg`). Reading at `0f005307`.
  B:prop:benchreg (body.tex 1000–1005): Reg(τ) = O(τ) "so (5.6) holds on these instances", for
  the linear benchmark and its weighted infinite-activity variant; the proof's last sentence
  (appendices.tex 925–926) adds that the coefficients are time independent, so ω ≡ 0 and
  ω(τ)² + Reg(τ) = O(τ). (5.6) is (c Eπ − Cτ)₊ ≤ Dc ≤ C(Eπ + τ) on 0 < τ < τ₀ (body.tex 879–881).
  The proposition: in the parameter range of prop_benchreg_moduli, for every
  ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ) and every continuous solution in 𝒮 of the benchmark, there are τ₀ > 0 and
  0 < c ≤ K < ∞ such that on every grid with 0 < T/N < τ₀ every candidate in 𝒮_π satisfies
  c Eπ − K T/N ≤ Dc ≤ K(Eπ + T/N) (truncated subtraction). Representation choices: constants per
  instance and solution; c any positive constant rather than the c of Theorem 5.6's first
  assertion — no loss, since lowering c keeps (5.5) and (5.6) true, so a c for each gives a
  common one; the family reading of prop_benchreg_moduli (single mark, infinite-activity floor,
  general dimensions, horizon, σ-finite ν); ξ₀ ∈ L²(ℱ₀) is the datum part of Assumption 2.2, the
  rest of Assumptions 2.2–2.5 and 5.4 following from the parameter range. Broader than the printed
  instances in the same way as prop_benchreg_moduli, and its parameter-range note applies.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_benchreg_continuous ed839d34f480cba1efcbd46233496c1a by=claude-auditor source=B:prop:benchreg@8d25e26e430955b2d47bc3ccff81f332c18e31ebd6d6890f532b59883453524e -->

* `APosteriori.PaperSpec.rem_lawplugin` (`B:rem:lawplugin`). Reading at `0f005307`.
  B:rem:lawplugin (appendices.tex 844–866, Remark C.3): conditional on the training and pilot data,
  the candidate and ϱ^A are fixed and expectations are over fresh scoring noise (845–847); with
  C_eff and C_rel the efficiency and reliability constants of Theorem 4.1, K_μ := C L_μ(1 + T), C
  the universal constant of Proposition C.2, and 𝒲 := 𝒲(ϱ^A), on grids satisfying the
  reliability restriction C_eff⁻¹(√Eπ^plug − K_μ𝒲)₊² ≤ Dπ ≤ C_rel(√Eπ^plug + K_μ𝒲)² (848–859).
  The proposition: ∃ K > 0, ∃ functions τ₀, C_rel of (L, T, ‖G‖, c_G, α, β₁, β₂, rank case) and
  C_eff of (L, T), such that over every Lévy driver on the enlarged basis, n, m ≥ 1, T > 0, and
  coefficients with joint Borel measurability, Assumptions 2.2, 2.3 (L), rank G = min(m, n) and
  2.5 (G, α, β₁, β₂): τ₀, C_rel, C_eff > 0, and for every L_μ ≥ 0 with C.1, every N with
  Convention 3.1 (L, β₁, β₂) and T/N < τ₀, every exact discrete solution Θπ with X₀ = ξ₀ a.s.,
  every candidate Θ and every fixed ϱ, ρ:
  C_eff⁻¹ max(√EpiPlug − K L_μ(1 + T)𝒲, 0)² ≤ Dπ(Θ, Θπ) ≤ C_rel(√EpiPlug + K L_μ(1 + T)𝒲)².
  Representation choices: the printed K_μ is K·L_μ(1 + T) with K existential, not identified with
  the constant of `prop_lawbridge`; C_eff, C_rel, τ₀ existential with the dependencies of Theorem
  4.1 rather than its named constants; the node constants of Convention 3.1 equal those of
  Assumptions 2.3 and 2.5; the conditioning of 845–847 read as fixed Θ, ϱ, ρ with expectations
  under P (the sample split is `rem_lawplugin_sample_split`). Lines 860–861 are
  `rem_lawplugin_no_dimension_free_rate`; 863–865 describe a protocol. Since the earlier reading
  the passage names Theorem 4.1 throughout. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_lawplugin ed839d34f480cba1abfae3663bff83ec by=claude-auditor source=B:rem:lawplugin@fd8f9858933f3596ad06783518b32d4e98ebd07d90618a79040b27e5e4cd9415 -->

* `APosteriori.PaperSpec.rem_lawplugin_sample_split` (`B:rem:lawplugin`). Reading at
  `0f005307`. B:rem:lawplugin (appendices.tex 845–847): conditional on the realised training and
  independent pilot data, the candidate and ϱ^A are fixed; expectations are over fresh scoring
  noise, whose empirical means estimate Eπ^plug(ϱ^A). The proposition: for probability spaces
  (Θs, Q), (Ξ, P) and F jointly measurable and Q ⊗ P-integrable,
  E_{Q⊗P}[F | first coordinate] = ∫ F(θ, x) P(dx) a.s. Representation choices: the training and
  pilot randomness is the first factor and the independent scoring batch the second (independence
  as a product measure); F is a squared residual, or its batch mean over i.i.d. scoring paths, so
  each empirical mean is conditionally unbiased for the corresponding term of Eπ^plug(ϱ^A) at the
  frozen θ (the last step by linearity and identical distribution). Broader than printed: an
  abstract freezing lemma of which the printed sentence is an instance. "Estimate" is read only as
  conditional unbiasedness of each mean: no consistency, and nothing about the maximum over nodes,
  which the docstring disclaims. Since the earlier reading the passage is unchanged.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_lawplugin_sample_split ed839d34f480cba183f486fee2ee9818 by=claude-auditor source=B:rem:lawplugin@fd8f9858933f3596ad06783518b32d4e98ebd07d90618a79040b27e5e4cd9415 -->

* `APosteriori.PaperSpec.rem_lawplugin_no_dimension_free_rate` (`B:rem:lawplugin`). Reading at
  `0f005307`. B:rem:lawplugin (appendices.tex 860–861): Proposition C.2 supplies no rate for 𝒲;
  under the stated Lipschitz assumptions on general W₂-law dependence no dimension-free algebraic
  rate follows. The proposition: for every N ≥ 1 there are d and μ ∈ P₂(ℝᵈ) with E|X|² ≤ 1 such
  that W₂(μ, (1/N) Σₖ δ_{xₖ}) ≥ 1/2 for every x₁, …, x_N ∈ ℝᵈ. So no bound W₂(μ, μ̂_N) ≤ C N^{−r}
  with C depending only on a second-moment bound holds uniformly in dimension, even for the best
  equal-weight N-point law. Representation choices: "general W₂-law dependence" read through a
  law input that is an N-point empirical law; ℝᵈ in place of H; the moment bound normalised to 1;
  every configuration rather than an expectation. The Lipschitz assumptions do not enter: 𝒲 is a
  W₂ distance between laws, which they do not control. "The proposition supplies no rate" (860)
  describes Proposition C.2's form. Since the earlier reading the passage is unchanged.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_lawplugin_no_dimension_free_rate ed839d34f480cba12c713951e53842ee by=claude-auditor source=B:rem:lawplugin@fd8f9858933f3596ad06783518b32d4e98ebd07d90618a79040b27e5e4cd9415 -->

* `APosteriori.PaperSpec.tab_certcard_scalar` (`B:macros:apocert`, `B:rem:direct-benchmark-mono`,
  `B:subsec:benchmark-protocol`). Reading at `0f005307`. B:subsec:benchmark-protocol (body.tex
  945–955, with the scalar couplings ā = c̄ = Ḡ = 0.2 of line 940): the base setting
  β₁ = β₂ = 1, the settings β₁ = β₂ = 2 and 0.3 and the case σ₀ = 0 each satisfy Assumption 2.5
  through the 2×2 matrix of Remark D.1 at their own c_G, with β̂ᵢ of that remark and α = 1.
  B:rem:direct-benchmark-mono (appendices.tex 1009–1053): the determinant condition "holds for
  every reported setting"; β̂ᵢ = min{βᵢ, λ_min}, α = 1; the settings β₁ = β₂ = 1, 2, 0.3 at
  c_G = ν(E) = 1. B:macros:apocert (results-macros.tex 3–8): coupling 0.2 (line 3) and β = 1, 2,
  0.3 (lines 6–8). The proposition: over every filtered probability space, σ-finite ν, T > 0,
  σ₀ ∈ ℝ^{1×1}, h₀ ∈ L²(ν; ℝ) and β ∈ {1, 2, 3/10}, with λ = β + (1 − √2)/10: λ > 0, λ is the
  least eigenvalue of the matrix at G = 1, ā = c̄ = 1/5, β₁ = β₂ = β, and the scalar benchmark
  (G = 1, ā = c̄ = Ḡ = 1/5, β₁ = β₂ = β) satisfies Assumption 2.5 with α = 1 and β̂₁ = β̂₂ = λ.
  Representation choices: the scalar sweeps as n = m = d = 1 with G = 1 (so c_G = 1, as Remark
  6.1 and "c_G = 1" of Remark D.1 print); β̂ᵢ = min{β, λ_min} written as λ_min, equal since
  (1 − √2)/10 < 0; T, ν (one mark, ν(E) = 1 in the paper), σ₀ (covering σ₀ = 0) and h₀
  quantified; the closed form of λ_min is an extra, true conjunct. Broader only in the data.
  Changed since the earlier reading: Table 10's scalar rows are no longer printed; the settings
  are now the prose of §6.1.1 and Remark D.1, with the same values; the docstring (revised during
  this reading) speaks of "the scalar settings" and quotes "which holds for every reported
  setting", and matches the term. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.tab_certcard_scalar ed839d34f480cba116562170791a244a by=claude-auditor source=B:rem:direct-benchmark-mono@7c9c3c0b490da0f10d97891ed0afc875209fa9446ca82866d8d733ca52c464de source=B:subsec:benchmark-protocol@2ff6a824d93ef8e32798bcc86626d2de3c7f93c0f45a4b63455e41c7e9c9a167 source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 -->

* `APosteriori.PaperSpec.tab_certcard_rank_geometry` (`B:macros:apocert`,
  `B:rem:direct-benchmark-mono`, `B:ssec:rank`, `B:subsec:benchmark-protocol`). Reading at
  `0f005307`. B:subsec:benchmark-protocol (body.tex 945–955, with lines 941–942: the vector rank
  cases use ā = c̄ = Ḡ = 0.15 and β₁ = β₂ = 1): the three rank regimes m < n, m = n, m > n each
  satisfy Assumption 2.5, "each setting meets that condition at its own c_G".
  B:rem:direct-benchmark-mono (appendices.tex 1009–1053): the determinant condition holds for
  every reported setting; "Each vector rank case is checked with its own c_G = s_min(G)⁻²"
  (line 1051). B:ssec:rank (body.tex 1517–1532): the family is evaluated in the three admissible
  rank regimes (n, m) = (2, 1), (2, 2), (1, 2) (the rest of the passage is other clauses').
  B:macros:apocert (results-macros.tex 3–8): β = 1 (line 6). The proposition, closed: for
  G_wide = (1, 1/2) ∈ ℝ^{1×2}, G_square = ((1, 3/10), (1/5, 1)) and G_tall = (1, 1/2)ᵀ ∈ ℝ^{2×1},
  the ranks are 1, 2, 1 and (3/20)²c_G/4 < (1 + 3/20)·1 for each, c_G = s_min(G)⁻² from the
  smaller Gram matrix. Representation choices: the three matrices are not printed anywhere in the
  manuscript (only their shapes, line 1519); they are taken from the paper's benchmark code,
  which is not in this repository, so the proposition can be read against the passages only up to
  that data; exact rationals; "full possible rank" is Assumption 2.4; Assumption 2.5 itself for
  these cases is rem_joint_admiss applied to them (Ḡ = 0.15 ≥ 0, c̄ = 0.15 ≥ 0, β₂ = 1 > 0), not
  this clause. Neither broader nor narrower than the printed claim, given the data. Changed since
  the earlier reading: Table 10's rank row is no longer printed; the passages state the same
  settings in prose; the docstring (revised during this reading) quotes line 1051 and matches the
  term, and the module header now says the matrices are not printed. Verdict: faithful with
  representation choices (depends on unprinted data; see Findings).
  <!-- spec-review: APosteriori.PaperSpec.tab_certcard_rank_geometry ed839d34f480cba1715fafb754846f98 by=claude-auditor source=B:rem:direct-benchmark-mono@7c9c3c0b490da0f10d97891ed0afc875209fa9446ca82866d8d733ca52c464de source=B:subsec:benchmark-protocol@2ff6a824d93ef8e32798bcc86626d2de3c7f93c0f45a4b63455e41c7e9c9a167 source=B:ssec:rank@eba6d5cf5e560b07faacead1b0424a9725b2c0e43f36f05a1766189f7e0f22f0 source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 -->

* `APosteriori.PaperSpec.rem_direct_benchmark_mono_floors` (`B:macros:apocert`, `B:macros:mono`,
  `B:rem:direct-benchmark-mono`). Reading at `0f005307`. B:rem:direct-benchmark-mono
  (appendices.tex 1048–1050): for β₁ = β₂ = 1, 2, 0.3 at c_G = ν(E) = 1 the computed eigenvalue
  floors are 0.95, 1.95, 0.25 (couplings 0.2 of the scalar sweeps, body.tex 940).
  B:macros:apocert (results-macros.tex 3–8): coupling 0.2 and β = 1, 2, 0.3. B:macros:mono
  (figs/aposteriori_mono.tex 1–4): the floors 0.95, 1.95, 0.25 (line 4, 0.84, is other
  clauses'). The proposition: with λ(β) the least eigenvalue of [[β + 1/5, −1/10], [−1/10, β]]
  (G = 1, ā = c̄ = 1/5), 0.95 ≤ λ(1) < 0.96, 1.95 ≤ λ(2) < 1.96, 0.25 ≤ λ(3/10) < 0.26.
  Representation choices: a "computed floor" is the two-decimal truncation of λ_min (a lower
  bound within 0.01); ν(E) does not enter the 2×2 matrix. Values check: λ(β) = β + (1 − √2)/10,
  i.e. 0.9586, 1.9586, 0.2586. Changed since the earlier reading: Remark D.2 is now Remark D.1;
  same values; the docstring (revised during this reading) quotes lines 1048–1050 verbatim.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_direct_benchmark_mono_floors ed839d34f480cba1f3401436164f15a3 by=claude-auditor source=B:rem:direct-benchmark-mono@7c9c3c0b490da0f10d97891ed0afc875209fa9446ca82866d8d733ca52c464de source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_schur` (`B:rem:fulllaw-dissipation`). Reading at
  `0f005307`. B:rem:fulllaw-dissipation (appendices.tex 1056–1080): the 4×4 dissipation matrix of
  the full-tuple benchmark, channels ordered (X, Y, Z, U), M = [[β₂, −λ_X√c_G/2, 0, 0],
  [−λ_X√c_G/2, β₁ − λ_Y, −λ_Z/2, −λ_Uν(E)/2], [0, −λ_Z/2, β₁, 0], [0, −λ_Uν(E)/2, 0, β₁ν(E)]];
  by a Schur complement on the diagonal (Z, U) block, positivity reduces to
  β₂[(β₁ − λ_Y) − (λ_Z² + λ_U²ν(E))/(4β₁)] > λ_X²c_G/4. The proposition: for all real β₁, β₂,
  ν(E), c_G, λ's with β₁ > 0, β₂ > 0, ν(E) > 0, c_G ≥ 0, fulllawDissipation (the printed M entry
  by entry) is positive definite iff that strict inequality holds. Representation choices:
  "positivity" is Matrix.PosDef; ν(E) and c_G are real parameters; β₂ > 0 is needed for the
  equivalence and implicit in the remark (β₂ = 1 there); β₁ > 0, ν(E) > 0 make the (Z, U) block
  invertible. Changed since the earlier reading: Remark D.3 is now Remark D.2; the matrix and the
  Schur sentence are as the earlier reading recorded. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_dissipation_schur ed839d34f480cba1eaf3084e9254dde3 by=claude-auditor source=B:rem:fulllaw-dissipation@ae7decf48c7df4f7a858606a40e0e89baf2426680d9e04d7e904cdf37566333d -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr` (`B:macros:fulllaw`, `B:macros:mono`,
  `B:rem:fulllaw-dissipation`, `B:ssec:fulllaw-setup`). Reading at `0f005307`.
  B:rem:fulllaw-dissipation (appendices.tex 1074–1079): at β₁ = β₂ = ν(E) = c_G = 1 and
  (λ_X, λ_Y, λ_Z, λ_U) = (0.15, 0.10, 0.08, 0.06), λ_min(M) = (38 − √17)/40 ≈ 0.8469223594 with
  certified two-decimal lower bound 0.84. B:ssec:fulllaw-setup (body.tex 1042–1070): at those
  couplings the smallest eigenvalue "exceeds the lower bound 0.84". B:macros:fulllaw
  (figs/aposteriori_fulllaw.tex 5): the weights. B:macros:mono (figs/aposteriori_mono.tex 1–4):
  0.84 (line 4). The proposition: (38 − √17)/40 is the least element of the real spectrum of
  fulllawDissipation 1 1 1 1 0.15 0.10 0.08 0.06, and 0.84 < (38 − √17)/40. Representation
  choices: λ_min as IsLeast of the real spectrum of the matrix; "exceeds" strict; the ≈ value and
  the two-decimal window are the sibling clause's. Values check: M − I has the Y row/column
  (−0.075, −0.1, −0.04, −0.03), whose nonzero eigenvalues solve μ² + 0.1μ − 0.008125 = 0, so
  λ = 0.95 ± √17/40. Changed since the earlier reading: B:fig:admiss is no longer printed; the
  remaining passages carry the same values. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_dissipation_min_corr ed839d34f480cba10c6fe7f963a8d0cc by=claude-auditor source=B:rem:fulllaw-dissipation@ae7decf48c7df4f7a858606a40e0e89baf2426680d9e04d7e904cdf37566333d source=B:ssec:fulllaw-setup@96b01fc8639cf94d766bfd98fc8c9cf71a734c5f2db8e69813fd7eb84a5c65ff source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a source=B:macros:fulllaw@179fdc2f393bef515c1d09d2ef90751ab0c364abce77f1f2866e498b4f2ee022 -->

* `APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum` (`B:macros:fulllaw`, `B:macros:mono`,
  `B:rem:fulllaw-dissipation`). Reading at `0f005307`. B:rem:fulllaw-dissipation (appendices.tex
  1074–1079): at β₁ = β₂ = ν(E) = c_G = 1 and the weights of B:macros:fulllaw
  (figs/aposteriori_fulllaw.tex 5), the spectrum is {1, 1, (38 − √17)/40, (38 + √17)/40}, so
  λ_min(M) = (38 − √17)/40 ≈ 0.8469223594 with certified two-decimal lower bound 0.84
  (B:macros:mono, line 4). The proposition: the characteristic polynomial of that matrix is
  (X − 1)²(X − λ₋)(X − λ₊), λ± = (38 ± √17)/40; |λ₋ − 0.8469223594| < 5·10⁻¹¹; and
  0.84 ≤ λ₋ < 0.85. Representation choices: the spectrum with multiplicity via the
  characteristic polynomial; "≈" as agreement to ten decimals (λ₋ = 0.84692235936…, rounding to
  0.8469223594); "certified two-decimal lower bound" as the window [0.84, 0.85); that λ₋ is the
  minimum is read off the factorisation (λ₋ < 1 < λ₊) and stated by the sibling clause. Changed
  since the earlier reading: B:fig:admiss no longer printed; values unchanged. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_fulllaw_dissipation_spectrum ed839d34f480cba18ed06de1d6b04c65 by=claude-auditor source=B:rem:fulllaw-dissipation@ae7decf48c7df4f7a858606a40e0e89baf2426680d9e04d7e904cdf37566333d source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a source=B:macros:fulllaw@179fdc2f393bef515c1d09d2ef90751ab0c364abce77f1f2866e498b4f2ee022 -->

* `APosteriori.PaperSpec.fulllaw_certificate_assumption25` (`B:rem:fulllaw-dissipation`,
  `B:ssec:fulllaw-setup`). Reading at `0f005307`. B:ssec:fulllaw-setup (body.tex 1042–1070): the
  scalar full-tuple benchmark n = m = d = 1, G = 1, b = 𝔪_t − β₁Y with
  𝔪_t = λ_X EX_t + λ_Y EY_t + λ_Z EZ_t + λ_U E∫_E U_t dν, σ = σ₀ − β₁Z, h(e) = h₀ − β₁U(e),
  f = β₂X, g(x, ρ) = x (β₁ = β₂ = 1, σ₀ = h₀ = 0.5, ν(E) = 1, T = 1); "Assumption 2.5 again holds
  directly": the 4×4 dissipation matrix is given in Remark D.2 and at these couplings its least
  eigenvalue exceeds 0.84. B:rem:fulllaw-dissipation (appendices.tex 1056–1068): the direct
  construction of Remark D.1 extends to this benchmark through the printed 4×4 matrix M. The
  proposition: over every filtered probability space and finite ν on a countably generated E
  with ν(E) > 0, for all T, β₁ > 0, β₂ > 0, λ's, σ₀, h₀ ∈ L²(ν; ℝ): if M (with c_G = 1 and
  ν(E)) is positive definite, there are b₁, b₂ > 0 with Assumption 2.5 (G = 1, α = 1, b₁, b₂)
  for these coefficients. Representation choices: ν finite, so that ∫_E U dν is defined on
  L²(ν); the mean statistic uses ∫_E m_U(μ) dν, equal to E∫_E U dν; c_G = 1 because G = 1; the
  interior constants are existential (the passages print none for this benchmark; Remark D.1's
  construction would give min{βᵢ, λ_min(M)}); α = 1 is not printed for this benchmark but is the
  value g = x gives; weights, β's, σ₀, h₀, T free. Broader in the data. The instance at the
  printed parameters is the composition of this clause with rem_fulllaw_dissipation_min_corr (a
  symmetric matrix with positive least eigenvalue is positive definite); no clause states that
  instance or that step. Changed since the earlier reading: B:fig:admiss is no longer printed;
  the other passages say the same. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.fulllaw_certificate_assumption25 ed839d34f480cba18b44bb63af641258 by=claude-auditor source=B:rem:fulllaw-dissipation@ae7decf48c7df4f7a858606a40e0e89baf2426680d9e04d7e904cdf37566333d source=B:ssec:fulllaw-setup@96b01fc8639cf94d766bfd98fc8c9cf71a734c5f2db8e69813fd7eb84a5c65ff -->

* `APosteriori.PaperSpec.prop_pert` (`B:intro:contributions`, `B:prop:pert`). Reading at
  `0f005307`. B:prop:pert (body.tex 499–512, with the perturbed scheme and its data at 480–497):
  under Assumptions 2.2–2.5, Θπ the exact discrete solution and Θ' ∈ 𝒮_π a solution of (3.3)–(3.4)
  (coefficients along Θ' at its own laws μ'ᵢ = Law(X'ᵢ, Y'ᵢ, Z'ᵢ, U'ᵢ); ℱ_{tᵢ}-measurable
  square-integrable χᵢ, γᵢ, ηᵢ, φᵢ and ζ ∈ L²(ℱ_T)), there are τ_stab > 0 and C_stab < ∞ depending
  only on L, T, ‖G‖, c_G, α, β₁, β₂ and the rank case such that, for τ < τ_stab, the left side of
  (3.5) is at most C_stab(E|δX₀|² + E|ζ|² + 𝒫); Convention 3.1 (363–365) puts the discrete
  stability result at the node representatives. B:intro:contributions (115–117): Theorem 4.1 rests
  on this estimate and both discrete results are proved here. The proposition: τ_stab, C_stab are
  functions of (L, T, ‖G‖, c_G = s_min(G)⁻², α, β₁, β₂, compare m n), fixed first; on the enlarged
  basis, n, m ≥ 1, T > 0, under joint Borel measurability and Assumptions 2.2–2.5 (rank G =
  min(m, n)): τ_stab > 0, and for every N ≥ 1 with Convention31 (same L, G, β₁, β₂) and T/N <
  τ_stab, every exact solution Θπ, all perturbation data (HVecPert: adapted, square integrable,
  ζ at the last node; (γ_{a·}, η_a) one ℝᵈ ⊕₂ L²(ν) integrand per forward coordinate) and every
  Θ' ∈ 𝒮_π (an HVecTuple) with IsPerturbedScheme and Follows: Dπ(Θπ, Θ') ≤ C_stab(Σ_a E|δX_{a,0}|²
  + Σ_c E|ζ_c|² + Σᵢ τ(Σ_a E|χ_{a,i}|² + Σ_a E‖(γ, η)_{a,i}‖² + Σ_c E|φ_{c,i}|²)); the last sum is
  𝒫, since ‖(γ_a, η_a)‖² = |γ_a|² + ‖η_a‖²_{L²(ν)}, and Dπ(Θπ, Θ') is the left side of (3.5).
  Representation choices: constants as functions quantified first; the rank case as compare m n;
  Convention 3.1 at the grid with the constants of the assumptions; the coefficients of the
  perturbed scheme through Follows. The contributions sentence asks nothing more. Change since the
  earlier reading: none bearing on the statement. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba14c3c357584d16cb7 by=claude-auditor source=B:prop:pert@83da049bf74b949694e862f35fc2f0d7c543ba836eb7173324720d1fbcb96fce source=B:intro:contributions@4e1051df1c29a028265edf83fb78e4cee040f722a20231c833f163110b1a0521 -->

* `APosteriori.PaperSpec.thm_wp` (`B:intro:contributions`, `B:thm:wp`). Reading at `0f005307`.
  B:thm:wp (body.tex 518–523; Theorem 3.6, formerly 3.8): under Assumptions 2.2–2.5 and Convention
  3.1 there is τ₀ > 0 such that for every τ < τ₀ the Euler scheme (3.1)–(3.2) has a unique solution
  Θπ ∈ 𝒮_π. B:intro:contributions (115–117): well-posedness of the exact discrete comparator,
  proved here. The proposition: on the enlarged basis, n, m ≥ 1, T > 0, under joint Borel
  measurability and Assumptions 2.2–2.5 (rank G = min(m, n)), there is τ₀ > 0 such that for every
  N ≥ 1 with Convention31 (same L, G, β₁, β₂) and T/N < τ₀ an exact discrete solution with X₀ = ξ₀
  exists, and every exact discrete solution in 𝒮_π with X₀ = ξ₀ agrees with it a.s. in X, Y, the
  integrand pair (Z, U) and M at every node. Representation choices: τ₀ after the data (the theorem
  states no dependence); Convention 3.1 at the grid with the assumption constants; uniqueness in
  𝒮_π, componentwise a.s. Change since the earlier reading: renumbering only. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_wp ed839d34f480cba124fd69790cad6514 by=claude-auditor source=B:thm:wp@3d73bb7b14fa260bc492fc13666774d59273f26f67dafcff5ae48b6aef7b8a6a source=B:intro:contributions@4e1051df1c29a028265edf83fb78e4cee040f722a20231c833f163110b1a0521 -->

* `APosteriori.PaperSpec.sec2_reps_flows` (`B:sec2:reps`). Reading at `0f005307`. B:sec2:reps
  (body.tex 153–161): with predictable representatives of Z and U fixed in their L² classes,
  coefficient identities involving Z, U and the law flows s ↦ μ_s, s ↦ μ_s⁻ are understood dt-a.e.;
  the flows are Borel and the identities do not depend on the representatives ([CWPpaper, Lemma
  A.1]); 158–161 describe how this is used and claim nothing further. This clause carries the Borel
  flows. The proposition: on any filtered probability space, for every (X, Y, Z, U) with
  CadlagPredTuple (X, Y adapted with every path càdlàg, Z, U predictable, each coordinate of finite
  dt ⊗ dP energy on [0, T]), s ↦ Law(Θ_s) and s ↦ Law(Θ_s⁻) (lawP2, Θ⁻ = (X₋, Y₋, Z, U)) are
  measurable into P₂(ℋ) with the Borel σ-algebra of the Hilbert-norm W₂; for a.e. s ∈ [0, T] they
  are the image laws of Θ_s and Θ_s⁻; and μ_s = μ_s⁻ for a.e. s. Representation choices: the
  canonical flow (the law when Θ_s ∈ L², δ₀ otherwise); every path càdlàg; finite energy rather
  than the sup bound of 𝒮 (a superset of 𝒮); the a.e. agreement μ = μ⁻ is added (true for càdlàg
  tuples, not printed in this passage). Unchanged since the earlier reading. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_reps_flows ed839d34f480cba11a2b3651abedff76 by=claude-auditor source=B:sec2:reps@37e5b7976ffa9a8bcc3ccfcec118ff2ce704fa6ca87aa3e185f3d3fb13ea97d2 -->

* `APosteriori.PaperSpec.sec2_reps_invariant` (`B:sec2:reps`). Reading at `0f005307`. B:sec2:reps
  (body.tex 153–161), as above; this clause carries "the identities are independent of the chosen
  representatives". The proposition: for any X, Y, any Z = Z' dP ⊗ dt-a.e. on [0, T], U = U'
  dP ⊗ dt ⊗ ν-a.e., and flows ρ, ρ' equal for a.e. s to the image laws of the tuples (X, Y, Z, U)
  and (X, Y, Z', U'): ρ = ρ' for a.e. s, and for every map ψ(s, θ, μ), ψ(s, Θ_s(ω), ρ_s) =
  ψ(s, Θ'_s(ω), ρ'_s) for dP ⊗ dt-a.e. (ω, s). Representation choices: broader than printed (no
  predictability, càdlàg property or Borel measurability of ρ is assumed, ψ arbitrary); the
  evaluations at Θ⁻, μ⁻ are covered by taking X₋, Y₋ for X, Y; "identities understood dt-a.e." are
  identities between such evaluations, which this invariance carries. Unchanged since the earlier
  reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_reps_invariant ed839d34f480cba1abc25862f5a8ac4f by=claude-auditor source=B:sec2:reps@37e5b7976ffa9a8bcc3ccfcec118ff2ce704fa6ca87aa3e185f3d3fb13ea97d2 -->

* `APosteriori.PaperSpec.sec3_kw_unique` (`B:sec3:kw-unique`). Reading at `0f005307`.
  B:sec3:kw-unique (body.tex 356–357): in (3.2), (Z^π_i, U^π_i, ΔM^π_i) is the unique
  Kunita–Watanabe decomposition of ΔY^π_i + f_i τ, by Lemma 3.4 (446–467: Z, U ℱ_{tᵢ}-measurable and
  square integrable, ΔM square integrable, ℱ_{tᵢ₊₁}-measurable and admissible). The proposition: on
  the enlarged basis, for every τ > 0, N, cell i and real R, two decompositions IsKWDecomp of R
  (R = Z·ΔWᵢ + ∫U ΔÑᵢ + ΔM a.s., with those measurability, integrability and admissibility
  conditions and the genuine compensated integral) agree a.s. in Z, U and ΔM. Representation
  choices: coordinatewise (R scalar), equivalent to the ℝᵐ form; any τ, not only T/N; no
  hypothesis on R (no Eᵢ[R] = 0), which is broader. Not stated by any clause: that the scheme's
  triple is such a decomposition of ΔY^π_i + f_i τ; it follows from (3.2) and the admissibility
  built into 𝒮_π (HVecTuple's M_mart and M_orth, through isAdmissibleIncr_iff), so it is a short
  consequence of the definitions rather than a gap of substance. Change since the earlier reading:
  the claim now pins only the sentence 356–357. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.sec3_kw_unique ed839d34f480cba160f306a87f854aa6 by=claude-auditor source=B:sec3:kw-unique@734001581d494b84315f19954c8499ee78e667f22fa6ec48b6f22a2e30b8c8ec -->

* `APosteriori.PaperSpec.sec6_discrete_martingale_vanishes` (`B:sec6:martingale-vanishes`).
  Reading at `0f005307`. B:sec6:martingale-vanishes (body.tex 861): after the proof of
  Proposition 5.5, "In particular, E|M^π_N|² → 0 as τ → 0", read off Proposition 5.5 (body.tex
  809–820: under Assumptions 2.2–2.5 and 5.4 on the standing basis, with Θ the unique continuous
  solution and Θ^π the exact discrete Euler solution, for all small τ the discretisation error
  including E|M^π_N|² is ≤ C(ω(τ)² + Reg(τ))) with ω(τ) → 0 (Assumption 5.4) and Reg(τ) → 0
  (Lemma 5.3). The proposition: for every σ-finite ν, n, m ≥ 1, d, T > 0, coefficients with the
  joint Borel measurability, Assumptions 2.2, 2.3, 2.4 (full rank), 2.5 and 5.4, and a continuous
  solution in 𝒮 with datum ξ₀: for every ε > 0 there is N₀ with ∑_c E|M_{c,N}|² ≤ ε for every
  N ≥ N₀ and every exact discrete solution on the grid T/N started a.s. at ξ₀. Representation
  choices: τ → 0 along τ = T/N; uniformity over all exact discrete solutions (unique on fine grids
  by Theorem 3.6, so harmless); a continuous solution is a hypothesis although the conclusion does
  not mention it (Proposition 5.5 presupposes it; its existence is the cited result at the head of
  §5, body.tex 740–743); existence of Θ^π is not asserted (Theorem 3.6's clause); E|·|² is the sum
  over backward coordinates. Hypotheses exactly those of Proposition 5.5. Verdict: faithful with
  representation choices. Docstring: see Findings.
  <!-- spec-review: APosteriori.PaperSpec.sec6_discrete_martingale_vanishes ed839d34f480cba1f594d9d295f83aed by=claude-auditor source=B:sec6:martingale-vanishes@6e998044e35fcff3c964ac4e72654ec18135a5461e4cec18b93d7e7e471a3f26 -->

* `APosteriori.PaperSpec.sec8_benchmark_projector` (`B:sec8:linear-benchmark`). Reading at
  `0f005307`. B:sec8:linear-benchmark (body.tex 929–943): the benchmark is the monotone linear
  MV-FBSDEJ with b = ā G⁺G EX − β₁ Gᵀ Y, σ = σ₀ − β₁ Gᵀ Z, h(e) = h₀ − β₁ Gᵀ U(e), f = β₂ G X +
  c̄ G EX, g = G X + Ḡ G EX over T = 1 with a single mark of mass ν(E) (929–936); G⁺ is the
  Moore–Penrose pseudoinverse, so G⁺G is the orthogonal projector onto (ker G)^⊥, and every
  mean-field coupling factors through G (938–939); the reported settings ā = c̄ = Ḡ = 0.2 (scalar
  sweeps) and 0.15 (vector rank cases, β₁ = β₂ = 1) (939–942); the mean field enters only through
  EX ∈ ℝⁿ, giving the state-law specialisation of §2.2 (942–943). This clause is "every mean-field
  coupling factors through G" with the projector property. The proposition states, for all n, m
  and every real G ∈ ℝ^{m×n}, with P := `kerPerpProj G` the orthogonal projection of ℝⁿ onto
  (ker G)^⊥: P ∘ P = P, P* = P, ‖Px‖ ≤ ‖x‖ and G(Px) = Gx for every x, and Gx = Gy ⇒ Px = Py. The
  last conjunct is the factorisation of ā G⁺G EX through G EX (a map constant on the fibres of G
  factors through G); c̄ G EX and Ḡ G EX have the form G EX in `benchCoeffs` itself.
  Representation choices: G⁺G read as `kerPerpProj G`, whose identity with the Moore–Penrose
  product is the sibling clause `sec8_benchmark_pinv`; idempotence, self-adjointness and the norm
  bound hold of every orthogonal projection, so these conjuncts restate the printed "orthogonal
  projector" (the norm bound is the one Appendix D uses) rather than add content; every G, no rank
  hypothesis. Since the earlier reading: the passage moved from §8.1.1 (body.tex 1171–1185) to
  §6.1.1; the sentence read is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_projector ed839d34f480cba1409da2bd48e8ef05 by=claude-auditor source=B:sec8:linear-benchmark@23d2bcf301640e41ecc3ba4e893ca884a1a0cca0eece8756d8951217cbf9e214 -->

* `APosteriori.PaperSpec.sec8_benchmark_pinv` (`B:sec8:linear-benchmark`). Reading at
  `0f005307`. B:sec8:linear-benchmark (body.tex 929–943, as above); this clause is "Here G⁺ is the
  Moore–Penrose pseudoinverse, so G⁺G is the orthogonal projector onto (ker G)^⊥" (938). The
  proposition states, for all m, n and every real G ∈ ℝ^{m×n}: there is exactly one H ∈ ℝ^{n×m}
  with G H G = G, H G H = H, (G H)ᵀ = G H, (H G)ᵀ = H G; and for every such H the map x ↦ H G x on
  Euclidean ℝⁿ (`GX (H * G)`) equals `kerPerpProj G`, the orthogonal projection onto (ker G)^⊥.
  Uniqueness is stated, so "the" pseudoinverse is the Moore–Penrose inverse and not a chosen
  inverse; all G contains the benchmark's full-rank G. Representation choices: G⁺ characterised by
  the four Penrose equations; the projector as a continuous linear map on Euclidean ℝⁿ. Since the
  earlier reading: relocation (§8.1.1 → §6.1.1); the sentence read is unchanged in content.
  Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_pinv ed839d34f480cba1336ed9d1fdd27e20 by=claude-auditor source=B:sec8:linear-benchmark@23d2bcf301640e41ecc3ba4e893ca884a1a0cca0eece8756d8951217cbf9e214 -->

* `APosteriori.PaperSpec.sec2_state_law_marginal` (`B:sec8:linear-benchmark`,
  `B:subsec:fulllaw`). Reading at `0f005307`. B:subsec:fulllaw (body.tex 183–185): the state-law
  case is recovered by restricting the interior law argument to Law(X_s), and every result then
  holds with the Wasserstein terms on P₂(ℝⁿ). B:sec8:linear-benchmark (929–943; the bearing sentence
  942–943): the benchmark's mean field enters only through EX ∈ ℝⁿ, giving the state-law
  specialisation of §2.2. The proposition: for every probability space and n, m, d, (1) W₂(μ^X,
  μ'^X) ≤ W₂(μ, μ') for all μ, μ' ∈ P₂(ℋ) (Euclidean W₂ on P₂(ℝⁿ) against the Hilbert-norm W₂ on
  P₂(ℋ)); (2) (Law Θ)^X = Law X for square-integrable Θ; (3) δ₀^X = δ₀. Representation choices:
  "restricting the law argument to Law(X_s)" is realised through the X-marginal margX, whose three
  properties are what lets a state-law Lipschitz bound, law and origin value become the full-tuple
  ones with the same constants. This is a supporting fact: by itself it states neither passage's
  assertion, which are carried with the sibling clauses (sec2_state_law_transfer, _mono and _eval
  for B:subsec:fulllaw; sec8_benchmark_state_law for B:sec8:linear-benchmark), and it contradicts
  neither. Unchanged since the earlier reading (§2.3 → §2.2 in the benchmark sentence). Verdict:
  faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_marginal ed839d34f480cba1eb72b3b4ba22df78 by=claude-auditor source=B:subsec:fulllaw@86627de03b07972d42767b88acdbb10cec786e3ef1d7aa904db0f50efccea48b source=B:sec8:linear-benchmark@23d2bcf301640e41ecc3ba4e893ca884a1a0cca0eece8756d8951217cbf9e214 -->

* `APosteriori.PaperSpec.sec8_benchmark_state_law` (`B:sec8:linear-benchmark`). Reading at
  `0f005307`. B:sec8:linear-benchmark (body.tex 929–943, as above); this clause is "The mean field
  enters only through EX ∈ ℝⁿ, giving the state-law specialisation of §2.2" (942–943), where §2.2
  (lines 163–199) recovers the state-law case by restricting the interior law argument to
  Law(X_s), the Wasserstein terms then on P₂(ℝⁿ). The proposition states, for every σ-finite
  countably generated (E, ν), all n, m, d, every G ∈ ℝ^{m×n}, ā, c̄, Ḡ, β₁, β₂, σ₀ ∈ ℝ^{n×d} and
  h₀ ∈ L²(ν; ℝⁿ): `benchCoeffs` = `ofStateLaw` (b̃, σ̃, h̃, f̃, g) with b̃(t, θ, ρ) = ā G⁺G 𝔟(ρ) −
  β₁ Gᵀ y, σ̃ = σ₀ − β₁ Gᵀ z, h̃ = h₀ − β₁ Gᵀ u, f̃ = β₂ G x + c̄ G 𝔟(ρ), g(x, ρ) = G x + Ḡ G 𝔟(ρ),
  where `ofStateLaw` evaluates each interior map at the X-marginal μ^X of the tuple law μ and
  𝔟(ρ) is the barycentre of ρ ∈ P₂(ℝⁿ). So the benchmark is a state-law system whose law enters
  only through the state mean. Representation choices: "enters only through EX" read as the
  existence of state-law coefficients that read ρ only through 𝔟(ρ) and lift to the benchmark;
  EX in `benchCoeffs` is the X-channel of the tuple-law mean (interior) and the barycentre of the
  terminal law (terminal); G⁺G as `kerPerpProj G`; general ν, h₀ and all parameters, with no rank
  hypothesis (the reported settings 0.2, 0.15, β = 1 are instances, stated in other claims). Since
  the earlier reading: relocation (§8.1.1 → §6.1.1); the sentence now reads "giving the state-law
  specialisation of §2.2", the content read is unchanged. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_benchmark_state_law ed839d34f480cba1b32db6042a5c5351 by=claude-auditor source=B:sec8:linear-benchmark@23d2bcf301640e41ecc3ba4e893ca884a1a0cca0eece8756d8951217cbf9e214 -->

* `APosteriori.PaperSpec.sec8_affine_M_zero` (`B:sec8:Mmode`). Reading at `0f005307`.
  B:sec8:Mmode (body.tex 977–981): since Y^π_{i+1} = P_{i+1} X^π_{i+1} + p_{i+1} with deterministic
  P_{i+1}, p_{i+1} (the affine relation of the exact discrete reference of the linear benchmark,
  957–975), the centred one-step increment of Y^π is a linear combination of ΔWᵢ and ΔÑᵢ, so the
  Kunita–Watanabe remainder vanishes and M^π ≡ 0 (977–979); perturbing only that channel gives
  Dπ = Eπ = E|M̂_N|² (979); hence the M-mode has effectivity 1 for every benchmark with an affine
  exact solution (979–980); the M-mode uses increments ε(2τ)^{−1/2}((ΔWᵢ^{(1)})² − τ) e₁ (980–981).
  This clause is the first sentence. The proposition states, on the enlarged Brownian–Poisson basis
  (any Lévy driver D, 𝒢₀ independent of it), for n, m ≥ 1, T > 0, every N ≥ 1, every G, ā, c̄, Ḡ,
  σ₀, h₀ ∈ L²(ν; ℝⁿ) and β₁, β₂ ≥ 0: every vector tuple Θπ over the grid drivers that solves the
  Euler scheme (`IsScheme`: the forward and backward relations with the martingale increment, and
  the terminal condition) and follows `benchCoeffs` (coefficients at tᵢ, the node state and its
  law) has M^π_{c,k} = 0 a.s. at every coordinate c and node k. Representation choices: the exact
  discrete solution as any scheme solution following the coefficients (initial datum free,
  existence not asserted); the affine relation is the printed reason, not a hypothesis, so the
  statement concludes M^π ≡ 0 from the scheme alone, which is broader than the sentence (every G and
  mean-field coefficient, every N, no mesh restriction); β₁, β₂ ≥ 0 are not printed in the sentence
  but hold at every reported setting (β₁ = β₂ > 0) and are the sign conditions of Assumption 2.5.
  The coefficient systems of §6.1.4 (h₀χ) and §6.1.5 (h₀χ_∞) are `benchCoeffs` with that
  h₀ ∈ L²(ν), so they are covered as well. Since the earlier reading: the passage moved from
  body.tex 1218–1222 to 977–981, "no reliability constant C can be smaller than 1" is no longer
  printed and the M-mode increment sentence is new here; the first sentence is unchanged. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_affine_M_zero ed839d34f480cba1020b95e2a594d96d by=claude-auditor source=B:sec8:Mmode@271636a212f481d9d3e8cbccabeadfbbf8f5c6140f0ac28e46492c58f61e4659 -->

* `APosteriori.PaperSpec.sec8_Mmode` (`B:sec8:Mmode`). Reading at `0f005307`. B:sec8:Mmode
  (body.tex 977–981, as above); this clause is "Perturbing only that channel therefore gives Dπ =
  Eπ = E|M̂_N|²" (979) and the effectivity 1 that follows (979–980). The proposition states, for
  n, m ≥ 1, T > 0, N ≥ 1, any coefficients C, any scheme solution Θπ following C whose orthogonal
  martingale vanishes a.s. at every node, and any bare candidate Θ (with an admissible M̂, M̂₀ = 0)
  having X̂ = X^π, Ŷ = Y^π and (Ẑ, Û) = (Z^π, U^π): Dπ(Θ, Θπ) = Σ_c E|M̂_{c,N}|² and
  Eπ(Θ; C, ξ₀ = X^π₀) = Σ_c E|M̂_{c,N}|². Effectivity Dπ/Eπ = 1 follows whenever E|M̂_N|² > 0;
  the ratio itself is not stated. "For every benchmark with an affine exact solution" is read as
  the hypothesis M^π ≡ 0, discharged by `sec8_affine_M_zero` (linear benchmark and the §6.1.4,
  §6.1.5 coefficient systems), by the M = 0 conjunct of `sec8_fulllaw_reference` (§6.1.2) and,
  per the scope note, by `sec8_inventory_reference` (not read here); no clause states the general
  implication "affine exact solution ⇒ M^π ≡ 0". Representation choices: ξ₀ read as the exact
  solution's X^π₀ (`IsScheme` does not fix the initial value; the exact solution has X^π₀ = ξ₀);
  the perturbed M̂ admissible by construction (`HVecCand`); any C, no standing assumption needed.
  The M-mode increment sentence (980–981) is not this clause: its admissibility is, per the scope
  note, ε(2τ)^{−1/2} times the witness of `sec3_orthogonal_witness` (not read here). Since the
  earlier reading: as for `sec8_affine_M_zero`; this clause is unchanged. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_Mmode ed839d34f480cba1896e80480260aabd by=claude-auditor source=B:sec8:Mmode@271636a212f481d9d3e8cbccabeadfbbf8f5c6140f0ac28e46492c58f61e4659 -->

* `APosteriori.PaperSpec.sec8_fine_reference` (`B:sec8:fine-reference`,
  `B:sec9:fine-reference-error`). Reading at `0f005307`. B:sec8:fine-reference (body.tex
  1016–1020): to evaluate Theorem 5.6 the continuous solution is approximated by a fine Euler
  tuple at N_fine and the coarse-to-fine error is the proxy for Dc (protocol); "On this affine
  benchmark that reference is itself an O(τ_fine) approximation of the continuous solution"
  (1019–1020), "this" being the linear benchmark of §6.1.1. B:sec9:fine-reference-error (body.tex
  1605 – 1607 col. 32): "The fine reference is itself an Euler tuple with its own continuous-time
  error of order τ_fine = T/N_fine, so the plotted error is a coarse-to-fine proxy for Dc"; it
  fixes the scale of the first passage: the reference's continuous-time error, its Dc, is
  O(τ_fine). The proposition: in the parameter range of prop_benchreg_moduli (any σ-finite ν,
  h₀ ∈ L²(ν), T > 0, dimensions), for every ξ₀ ∈ L²(Ω, ℱ₀; ℝⁿ) and every continuous solution in 𝒮
  of the benchmark, there are τ₀ > 0 and K < ∞ such that for every N with T/N < τ₀ every exact
  discrete (Euler) solution started a.s. at ξ₀ has Dc ≤ K T/N. Representation choices:
  "O(τ_fine) approximation" on the Dc scale (squared L² errors), as §7.1.4 states it; "as
  τ_fine → 0" as an existential threshold; the reference as every exact discrete solution (the
  population object the simulation approximates, M ≡ 0 here); constants per instance. Broader than
  the printed protocol instance (T = 1, one mark, reported parameters), which it covers; the
  parameter-range note of prop_benchreg_moduli applies. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_fine_reference ed839d34f480cba11123e6e44054e0c0 by=claude-auditor source=B:sec8:fine-reference@3db799b851dd8158f98bc12239b15f7ef5f258557b048b0fe0e1eafbda80da20 source=B:sec9:fine-reference-error@032263555d7f8dfe4a7009ffd6b58d48c6f3c98860d828ca04449d6bf249056e -->

* `APosteriori.PaperSpec.sec8_fulllaw_reference` (`B:ssec:fulllaw-setup`). Reading at
  `0f005307`. B:ssec:fulllaw-setup (body.tex 1042–1070): for n = m = d = 1, G = 1 and the statistic
  𝔪_t = λ_X EX_t + λ_Y EY_t + λ_Z EZ_t + λ_U E∫_E U_t dν, the coefficients b = 𝔪_t − β₁Y,
  σ = σ₀ − β₁Z, h(e) = h₀ − β₁U(e), f = β₂X, g(x, ρ) = x at β₁ = β₂ = 1, σ₀ = h₀ = 0.5, ν(E) = 1,
  T = 1 (1042–1053); the statistic enters only the forward drift (1053–1054); the exact discrete
  solution is affine, Yᵢ = AᵢXᵢ + Cᵢ, with Aᵢ the scalar Riccati recursion of §6.1.1 (A_N = 1,
  Aᵢ = (A_{i+1} + β₂τ)/(1 + β₁τA_{i+1})), Zᵢ, Uᵢ the corresponding deterministic feedbacks
  ((1 + β₁A_{i+1}) Zᵢ = A_{i+1} σ₀, likewise for U), and x̄ᵢ := EXᵢ, Cᵢ solving 𝔪ᵢ = λ_X x̄ᵢ +
  λ_Y(Aᵢx̄ᵢ + Cᵢ) + λ_Z Zᵢ + λ_U ν(E) Uᵢ, x̄_{i+1} = x̄ᵢ + τ(𝔪ᵢ − β₁(Aᵢx̄ᵢ + Cᵢ)),
  (1 + β₁τA_{i+1}) Cᵢ = C_{i+1} + τA_{i+1}𝔪ᵢ from x̄₀ = EX₀, C_N = 0 (1054–1066); the fixed point
  in (x̄, C) is computed by Picard iteration (1066–1067); Assumption 2.5 via the 4×4 matrix
  (1068–1070, sibling clauses). The proposition states, for every finite countably generated
  (E, ν), Lévy driver with d = 1 on the enlarged basis, T, N with τ = T/N > 0, β₁, β₂ ≥ 0, λ's,
  σ₀, h₀ ∈ L²(ν), every A with A_N = 1 and the Riccati recursion, and every scheme solution Θ
  following `correctedFullTupleCoeffs` (exactly the printed coefficients, the statistic read on
  the mean of the tuple law): the denominators 1 + τβ₁A_{i+1}, 1 + β₁A_{i+1} are ≥ 1; there is C
  with C_N = 0 such that a.s. Y_k = A_kX_k + C_k at every node; Zᵢ = κ_{i+1}σ₀ and
  Uᵢ(e) = κ_{i+1}h₀(e) ν-a.e., κ = A/(1 + β₁A); M ≡ 0; and with x̄_k = EX_k and 𝔪ᵢ = λ_X x̄ᵢ +
  λ_Y(Aᵢx̄ᵢ + Cᵢ) + λ_Z κ_{i+1}σ₀ + λ_U κ_{i+1}∫_E h₀ dν both printed recursions hold.
  Representation choices: λ_U ν(E) Uᵢ written λ_U ∫_E Uᵢ dν (equal at a single mark with constant
  h₀); general parameters (the printed values are an instance); the exact solution as any scheme
  solution, existence not asserted; x̄₀ = EX₀ is the k = 0 case of x̄_k = EX_k; the uniqueness of
  the solution of the coupled recursion, presupposed by "the resulting fixed point", is not stated
  (only that the exact solution's (x̄, C) solve it). The M = 0 conjunct goes beyond this passage
  and is what `sec8_Mmode` needs for §6.1.2. Since the earlier reading: relocation (§8.1.2,
  1283–1312 → §6.1.2, 1042–1070); content unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_fulllaw_reference ed839d34f480cba1c05ee7d770370ab6 by=claude-auditor source=B:ssec:fulllaw-setup@96b01fc8639cf94d766bfd98fc8c9cf71a734c5f2db8e69813fd7eb84a5c65ff -->

* `APosteriori.PaperSpec.sec8_sine_monotonicity` (`B:ssec:sine`). Reading at `0f005307`.
  B:ssec:sine (body.tex 1074–1107): to test an exact discrete solution with a nonzero orthogonal
  martingale, take X_{i+1} = Xᵢ + σ₀ΔWᵢ + h₀ΔÑᵢ, f(x) = β₂x, g(x) = ax + c_sin sin(kx)
  (1074–1080); g′(x) = a + c_sin k cos(kx) ≥ a − c_sin k = 0.4 > 0, so the terminal monotonicity
  holds with α = 0.4, and β₁ = 0, β₂ = 0.5 put the benchmark in the square-case β₁ = 0 branch of
  Assumption 2.5 (1082–1088); the forward equation is decoupled; sin(kX_N) makes M^π nonzero
  (1090–1093); φ, Ψᵢ, Aᵢ and the closed forms (1093–1104); the protocol (1106–1107). This clause is
  1082–1088. The proposition states, for any filtered probability space, σ-finite countably
  generated (E, ν), T, σ₀, h₀ ∈ L²(ν) and reals with ε (= c_sin) ≥ 0, k ≥ 0, a − εk > 0, β₂ > 0:
  a − εk ≤ a + εk cos(kx) for every x (the printed slope bound) and `sineCoeffs` (b = 0, σ = σ₀,
  h = h₀, f = β₂x, g = ax + ε sin(kx): the printed system) satisfies Assumption 2.5 with G = 1,
  α = a − εk, β₁ = 0 and β₂, the admissibility of the constants included (m = n = 1, the square
  case). Representation choices: c_sin written ε; the sign convention ε, k ≥ 0 loses no case (the
  printed bound needs c_sin k ≥ 0, and (c_sin, k) ↦ (−c_sin, −k) leaves g unchanged); general
  parameters, so the printed α = 0.4, β₂ = 0.5 are an instance, and no clause states these numbers.
  Since the earlier reading: relocation (§8.1.3 → §6.1.3, 1074–1107); the clause text is unchanged.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_monotonicity ed839d34f480cba1bda3dfca3f4692c7 by=claude-auditor source=B:ssec:sine@fce5beb9196a7614c2ab7f7c603c88e1d25a5839a4e7767def1c591d79c3cd9e -->

* `APosteriori.PaperSpec.sec8_sine_reference` (`B:ssec:sine`). Reading at `0f005307`.
  B:ssec:sine (body.tex 1074–1107, as above); this clause is 1093–1104: with φ :=
  E[e^{ik(σ₀ΔWᵢ + h₀ΔÑᵢ)}], Ψᵢ := φ^{N−i}, Aᵢ := a + β₂(T − tᵢ), Ψ_N = 1, the exact value process
  is Y^π_i = AᵢXᵢ + c_sin Im(Ψᵢ e^{ikXᵢ}), with Z^π_i, U^π_i from the conditional identities of
  Lemma 3.4, evaluated in closed form through the one-step characteristic function. The
  proposition states, for every enlarged basis with d = 1 and σ-finite ν, T > 0, all β₂, a, ε, k,
  σ₀, h₀ ∈ L²(ν), N ≥ 1 and every scheme solution Θ following `sineCoeffs`, almost surely:
  Y_j = A_jX_j + ε Im(Ψ_j e^{ikX_j}) at every node (`sineYbar`, A_j = a + β₂(T − jT/N),
  Ψ_j = φ^{N−j}, φ = exp(τψ(k)), ψ(k) = −k²σ₀²/2 + ∫(e^{ikh₀} − 1 − ikh₀) dν); (Zᵢ, Uᵢ) =
  `sineZbar`: Zᵢ = A_{i+1}σ₀ + εkσ₀ Re(Ψᵢe^{ikXᵢ}), Uᵢ = A_{i+1}h₀ + ε[Im(Ψᵢe^{ikXᵢ})(cos(kh₀) − 1)
  + Re(Ψᵢe^{ikXᵢ}) sin(kh₀)]; and M_{i+1} − Mᵢ = `sineDMbar` = ε Im(Ψ_{i+1}e^{ikXᵢ}Rᵢ), Rᵢ the
  one-step remainder. Representation choices: φ written through the Lévy–Khintchine exponent,
  which equals the printed expectation (`integral_exp_sineCell`, a library lemma outside the
  proposition), and the single-mark h₀ΔÑᵢ generalised to ∫h₀ dÑ; the closed forms of Z, U are the
  formaliser's, since the passage prints none: I checked them against Lemma 3.4 (Zᵢ =
  τ⁻¹Eᵢ[Y_{i+1}ΔWᵢ] with E[e^{ikξ}ΔW] = ikσ₀τφ; the jump identity with E[e^{ikξ}∫a dÑ] =
  τφ∫a(e^{ikh₀} − 1) dν), and they agree; the closed form of ΔM goes beyond the passage; any
  initial value, every grid, no hypothesis on the parameters. Since the earlier reading: relocation
  (§8.1.3 → §6.1.3); the clause text is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_reference ed839d34f480cba1aa37f85393b43c0b by=claude-auditor source=B:ssec:sine@fce5beb9196a7614c2ab7f7c603c88e1d25a5839a4e7767def1c591d79c3cd9e -->

* `APosteriori.PaperSpec.sec8_sine_nonzero_M` (`B:ssec:sine`). Reading at `0f005307`.
  B:ssec:sine (body.tex 1074–1107, as above); this clause is 1090–1093: because sin(kX_N) makes the
  centred one-step backward increment contain components orthogonal to the spans of ΔWᵢ and ΔÑᵢ,
  the Kunita–Watanabe remainder M^π is nonzero (with the purpose sentence 1074–1075). The
  proposition states, for every enlarged basis with d = 1 and σ-finite ν, T > 0, all β₂, a, σ₀,
  h₀ ∈ L²(ν), ε ≠ 0, k ≠ 0 with σ₀ ≠ 0 or sin(kh₀) not ν-a.e. zero, every N ≥ 1 and every scheme
  solution Θ following `sineCoeffs` (any initial value): E|M^π_N|² > 0. Representation choices:
  "nonzero" as E|M^π_N|² > 0, equivalent for a martingale with M₀ = 0 to M^π ≢ 0 (the paper
  reports E|M^π_N|² = 1.7·10⁻⁴ at N = 80, line 1615); the hypotheses ε ≠ 0, k ≠ 0 and the noise
  condition are the formaliser's, as the passage prints no values of σ₀, h₀, c_sin, k for §6.1.3
  (only a − c_sin k = 0.4), but some nondegeneracy is needed (c_sin = 0, or σ₀ = 0 with h₀ = 0,
  gives M^π ≡ 0) and the reported positive M-energy shows the instance is nondegenerate; the
  condition is sufficient, and whether it is the weakest one is not asked by the passage; broader
  in mark measure, grid (a single step included) and initial datum. Since the earlier reading:
  B:fig:mmart no longer reads this declaration (its record is archived), so B:ssec:sine is its only
  passage; the clause text is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_nonzero_M ed839d34f480cba12b530aff6a001b98 by=claude-auditor source=B:ssec:sine@fce5beb9196a7614c2ab7f7c603c88e1d25a5839a4e7767def1c591d79c3cd9e -->

* `APosteriori.PaperSpec.sec8_contmark_basis` (`B:sec9:offprofile`, `B:ssec:contmark`,
  `B:ssec:matched`). Reading at `0f005307`. B:ssec:contmark (body.tex 1111–1139): E = [0, 1], ν = Λ
  de (Λ = 1 printed), h(e) = h₀χ(e) − β₁U(e) with χ(e) = 1 + (√2/2)cos(πe); candidate U-fields are
  represented in the orthonormal cosine basis of L²([0, 1], de), so their L²(ν) norms and
  compensated-Poisson second moments are computed exactly in that basis; besides χ, one perturbs
  along a basis direction orthogonal to it, which changes the shape of Uᵢ while leaving its
  component along the exact profile intact. B:ssec:matched (body.tex 1666–1688, lines 1668–1670 for
  this clause): U_∥ is χ and U_⊥ is φ₂(e) = √2 cos(2πe), orthogonal to χ in L²(ν). B:sec9:offprofile
  (body.tex 1632): every jump structure except the single mark admits an off-profile mark-shape
  perturbation; for continuous marks this is a nonzero φ_j orthogonal to χ, the exact integrand
  being along χ (sec8_contmark_reference). The proposition states: for every Λ > 0, with ν = Λ·Leb
  restricted to [0, 1], φ₀ = 1 and φ_j(e) = √2 cos(jπe): every φ_j lies in L²(ν); ∫φ_jφ_k dν = Λδ_jk
  for all j, k ∈ ℕ; χ = φ₀ + ½φ₁ pointwise; and ∫φ_jχ dν = 0 for every j ≥ 2. Representation
  choices: orthonormality in L²([0, 1], de) read as the Gram ΛI in L²(Λ de) (Λ = 1 is
  orthonormality); "basis" read as orthonormal system, the completeness of the cosine system not
  being stated (no printed computation needs it, candidates being finite expansions; see Findings);
  a nonzero off-profile direction from ∫φ_j² dν = Λ > 0. Compared with 7bff188a: the passages are
  unchanged in content (§7.1.7 reworded); B:tab:jumpladder no longer names this declaration, its
  caption having been rewritten. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_basis ed839d34f480cba1af87957220dcc8ea by=claude-auditor source=B:ssec:contmark@b03b713b78a73eadf019ab7f7f5a7c2df86867dc351e118e912b6b13b56e47fb source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:ssec:matched@220710852cc5b46ad16f11d9914bf828d3911ef6cbe085fd1d8a08bf81250a25 -->

* `APosteriori.PaperSpec.sec8_infmark_measure` (`B:ssec:infmark`). Reading at `0f005307`.
  B:ssec:infmark (body.tex 1143–1160): E = (0, 1], ν = Λe⁻² de (Λ = 1 printed through
  `\infLambdaVal`); ν(E) = ∞, ∫_E e ν(de) = ∞, ∫_E e² ν(de) = Λ; multiplication by ρ(e) = e is an
  isometry L²(ρ²ν) → L²(ν) since ρ²ν = Λ de. The proposition states, for every Λ > 0, with nuInf Λ
  the measure Λe⁻² de on (0, 1] taken on ℝ: total mass ∞; ∫⁻ e dν = ∞ (as a lower integral of ofReal
  e); ∫⁻ e² dν = Λ; ν with density e² equals Λ·Leb on (0, 1]; and ∫⁻|e f(e)|² dν = ∫⁻|f|² d(ρ²ν) for
  every measurable f. Representation choices: E as ℝ with ν carried by (0, 1] (so ofReal e = e on
  the support); the isometry as the squared-norm identity on measurable functions, which gives the
  isometry on L² classes; general Λ > 0. The attached passages B:rem:benchreg-inf and
  B:rem:finiteinf of the 7bff188a reading are not printed at this revision. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_measure ed839d34f480cba115afe80e79db79c7 by=claude-auditor source=B:ssec:infmark@610bf49a8825f58aa23ef3de83cb5b0c7317a57e6bd6cf992fb8e38e07c06880 -->

* `APosteriori.PaperSpec.sec8_infmark_gram` (`B:sec9:offprofile`, `B:ssec:infmark`). Reading at
  `0f005307`. B:ssec:infmark (body.tex 1153–1160): with φ_j the cosine basis of §6.1.4, the weighted
  features q_j(e) = eφ_j(e) have Gram (⟨q_j, q_k⟩_{L²(ν)})_{j,k} = ΛI, ν = Λe⁻² de on (0, 1].
  B:sec9:offprofile (body.tex 1632): at infinite activity the features q₂, q₃ ∈ V₄ are nonzero and
  orthogonal to the exact integrand, which lies along q₀ + ½q₁ (sec8_infmark_integrand); this
  declaration supplies the orthogonality and the norms. The proposition states: for every Λ > 0 and
  all j, k ∈ ℕ, q_j ∈ L²(nuInf Λ) and ∫q_jq_k dν = Λδ_jk. Representation choices: all indices (J = 4
  an instance), general Λ > 0, ν on ℝ carried by (0, 1]. Compared with 7bff188a: B:rem:benchreg-inf
  (not printed) and B:tab:jumpladder (caption rewritten) are no longer attached; the remaining
  passages are unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_gram ed839d34f480cba1d2c252fa3d006ef8 by=claude-auditor source=B:ssec:infmark@610bf49a8825f58aa23ef3de83cb5b0c7317a57e6bd6cf992fb8e38e07c06880 source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 -->

* `APosteriori.PaperSpec.sec8_infmark_integrand` (`B:sec9:offprofile`, `B:ssec:infmark`). Reading at
  `0f005307`. B:ssec:infmark (body.tex 1162–1169): for the driving profile χ_∞(e) = eχ(e), the
  affine decoupling Yᵢ = AᵢXᵢ + pᵢ has the same form (Aᵢ the scalar Riccati recursion of §6.1.1 at G
  = 1), and the exact jump integrand Uᵢ(e) = A_{i+1}h₀χ_∞(e)/(1 + β₁A_{i+1}) lies in V_J = span{q₀,
  …, q_{J−1}}, J = 4. B:sec9:offprofile (body.tex 1632): the exact integrand lies along q₀ + ½q₁, so
  q₂, q₃ are off-profile. The proposition states: for every Λ > 0, Lévy driver with intensity nuInf
  Λ, grid τ = T/N > 0, the benchmark at n = m = 1, G = 1 with β₁, β₂ ≥ 0, any ā, c̄, Ḡ, σ₀ and a
  jump floor h₀ ∈ L²(ν) equal ν-a.e. to h·χ_∞, A_N = 1 and Aᵢ = (A_{i+1} + τβ₂)/(1 + τβ₁A_{i+1}):
  every exact discrete solution has Y_k = A_kX_k + p_k a.s. with a constant p_k at every node, and,
  almost surely, for ν-a.e. e, Uᵢ(e) = κᵢhχ_∞(e) = κᵢh q₀(e) + ½κᵢh q₁(e) with κᵢ = A_{i+1}/(1 +
  β₁A_{i+1}). Representation choices: the Lean h is the printed scalar h₀ and the Lean h₀ is the
  field h₀χ_∞; the reference is the exact discrete solution over the full infinite-activity driver
  (no cutoff), as printed; membership in V₄ is the explicit expansion in span{q₀, q₁} ⊆ V₄; general
  Λ, parameters and mesh. Compared with 7bff188a: B:rem:benchreg-inf, B:rem:finiteinf and
  B:tab:jumpladder are no longer attached; lines 1162–1169 are unchanged. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_integrand ed839d34f480cba19c3fef537c158028 by=claude-auditor source=B:ssec:infmark@610bf49a8825f58aa23ef3de83cb5b0c7317a57e6bd6cf992fb8e38e07c06880 source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 -->

* `APosteriori.PaperSpec.sec8_infmark_cov` (`B:ssec:infmark`). Reading at `0f005307`. B:ssec:infmark
  (body.tex 1178–1179): the small-jump channel (0, η] contributes the closed-form covariance Σ(η) =
  O(η) on V_J; the next sentence fixes the cell covariance as τΣ(η), so Σ(η) is the per-unit-time
  covariance of the small-jump feature increments, the Gram (∫_{(0,η]} q_jq_k dν)_{jk}. The
  proposition states: for every Λ > 0, every η ∈ [0, 1] and all j, k ∈ ℕ, |∫_{(0,η]} q_jq_k d(nuInf
  Λ)| ≤ 2Λη. Representation choices: Σ(η) as that Gram (markGram on Ioc 0 η); O(η) as an explicit
  bound uniform in j, k on [0, 1], stronger than the asymptotic statement on V₄; "closed-form" is a
  description, not formalised. The integrand is ν-integrable on (0, η], so the bound is not on a
  default value. Unchanged since 7bff188a. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_cov ed839d34f480cba1ac0dfbf04182a931 by=claude-auditor source=B:ssec:infmark@610bf49a8825f58aa23ef3de83cb5b0c7317a57e6bd6cf992fb8e38e07c06880 -->

* `APosteriori.PaperSpec.sec8_infmark_completion` (`B:sec9:second-moments`, `B:ssec:infmark`).
  Reading at `0f005307`. B:ssec:infmark (body.tex 1179–1189): each cell carries the small-jump
  contribution through a Gaussian increment of covariance τΣ(η), these increments being independent
  across cells and of ΔW; for integrands in V_J the completed increments satisfy the identities of
  Definition 3.3 with respect to the full Lévy measure, for every η (the jump identities:
  conditional mean zero, conditional orthogonality to ΔWᵢ, conditional covariance τ∫aa′ᵀ dν, for
  square-integrable F_{tᵢ}-measurable integrands); every field of the experiment lies in V_J, so the
  direct jump contributions keep their second moments. B:sec9:second-moments (body.tex 1641–1645):
  the covariance-completed cutoff increments have the second moments required over the feature span.
  The proposition states: for τ > 0, Λ > 0, 0 < η < 1 on a probability space, let L : Fin 4 → Ω → ℝ
  be measurable and square integrable, W a measurable square-integrable scalar, G measurable with
  law N(0, τΣ(η)), m a sub-σ-algebra with E[L_j | m] = 0, E[L_jL_k | m] = τΓ(η)_jk (Γ the Gram on
  (η, ∞)) and E[W L_j | m] = 0, and G independent of m ∨ σ(L) ∨ σ(W); then for m-measurable
  coefficient vectors a, b with E∫(∑a_jq_j)² dν < ∞ and E∫(∑b_kq_k)² dν < ∞, writing S = L + G:
  E[∑a_jS_j | m] = 0, E[W∑a_jS_j | m] = 0 and E[(∑a_jS_j)(∑b_kS_k) | m] = τ∫(∑a_jq_j)(∑b_kq_k) dν
  for the full ν. Representation choices: one cell with node σ-algebra m, independence across cells
  encoded as G independent of m; the exactly simulated compensated large-jump increments enter only
  through their conditional moments, taken as hypotheses (they hold for the compensated Poisson
  integrals over (η, 1], which is not derived here), so the statement is broader than printed in L;
  a scalar W and scalar integrands, the vector identities following coordinatewise; integrands in V₄
  through their feature coordinates. Hypothesis read beyond the literal text: G is assumed
  independent of the same-cell large-jump increments L and of the whole node σ-algebra m, while the
  passage says only "independent across cells and of ΔW"; the covariance identity needs at least
  E[L_jG_k | m] = 0, so this is the construction's implicit independence (see Findings). The
  Brownian identities of Definition 3.3 (E_i ΔWᵢ = 0, E_i ΔWᵢΔWᵢᵀ = τI) are untouched by the
  completion and not restated. Unchanged since 7bff188a, where the reading was faithful without the
  independence note. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completion ed839d34f480cba143e3bfa58cbda809 by=claude-auditor source=B:ssec:infmark@610bf49a8825f58aa23ef3de83cb5b0c7317a57e6bd6cf992fb8e38e07c06880 source=B:sec9:second-moments@03e574d5aca16ffe19cd65705600c7b82f199663acaa231531aa10e0dcf04099 -->

* `APosteriori.PaperSpec.sec8_infmark_offprofile` (`B:ssec:infmark`). Reading at `0f005307`.
  B:ssec:infmark (body.tex 1192–1198): discarding the sub-η marks instead of completing them would
  charge mark-shape errors at the truncated Gram ΛI − Σ(η) only, so scoring the full-measure Dπ
  against its Eπ (the estimator of the truncated drive) inflates the off-profile ratio over matched
  scoring by exactly Λ/(Λ − Σ(η)₂₂) = 1 + O(η). The proposition states: for Λ > 0, 0 ≤ η < 1, any
  measure space, any j, N, τ and coefficients aᵢ, with σ_jj = ∫_{(0,η]} q_j² dν, S = ∑ᵢτ∫aᵢ² dP,
  Dfull = ∑ᵢτ∫∫(aᵢq_j)² dν dP and Dtrunc the same over (η, ∞): Dfull = ΛS, Dtrunc = (Λ − σ_jj)S, Λ −
  σ_jj > 0, Dfull/E = Λ/(Λ − σ_jj)·(Dtrunc/E) for every real E, 1 ≤ Λ/(Λ − σ_jj), and Λ/(Λ − σ_jj) ≤
  1 + 4η for η ≤ 1/4. This carries the claim clause: the energy of δUᵢ = aᵢq_j in L²(ν) and in
  L²(ν|_{(η,∞)}), and the factor 1 + O(η). Representation choices: Σ(η)₂₂ generalised to every index
  j (q₂, 0-based, the printed off-profile direction); O(η) made explicit as 1 + 4η for η ≤ 1/4.
  Framing: the fourth conjunct and the docstring put the truncation on the Dπ side ("the term
  ∑ᵢτE‖δUᵢ‖² of Dπ is … (Λ − Σ(η)ⱼⱼ)S in L²(ν|_{(η,∞)})", "against any estimator value Eπ the
  full-measure ratio is … times the truncated one"), whereas in the passage Dπ stays full-measure
  and the truncated Gram enters Eπ. The factor is the same, since for an integrand-only perturbation
  Eπ is (1 + β₁²) times that energy; the inflation with the estimator itself is stated by
  sec8_infmark_truncated_scoring, and the conjunct here is the identity Dfull = Λ/(Λ − σ_jj)·Dtrunc
  divided by a common number (see Findings). The 7bff188a reading recorded this framing as a
  representation choice; the text is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_offprofile ed839d34f480cba18149ce8ff25ae911 by=claude-auditor source=B:ssec:infmark@610bf49a8825f58aa23ef3de83cb5b0c7317a57e6bd6cf992fb8e38e07c06880 -->

* `APosteriori.PaperSpec.sec8_infmark_truncated_scoring` (`B:ssec:infmark`). Reading at `0f005307`.
  B:ssec:infmark (body.tex 1192–1198): with the sub-η marks discarded, the estimator charges
  mark-shape errors at the truncated Gram ΛI − Σ(η), so that the full-measure Dπ scored against that
  Eπ has an off-profile ratio inflated over matched scoring (§7.1.6: covariance-completed drive,
  full-measure scoring) by exactly Λ/(Λ − Σ(η)₂₂). The proposition states: for Λ > 0, 0 ≤ η < 1, T ≥
  0, on a probability space with a filtration, take grid drivers D over ℝ ⊕₂ L²(ν) and Dη over ℝ ⊕₂
  L²(ν_η), ν_η = ν|_{(η,∞)}, both of step T/N; exact discrete solutions Θπ over D and Θπη over Dη of
  the scalar benchmark (n = m = d = 1, G = 1) with the same ā, c̄, Ḡ, β₁, β₂, σ₀ and initial datum
  ξ₀ and jump floors h₀ ∈ L²(ν), h₀η ∈ L²(ν_η); candidates Θ, Θη with the exact states and
  martingales and jump integrands Uᵢ + aᵢv, v = ∑_k w_kq_k ∈ V₄. Then, with S = ∑ᵢτEaᵢ²: Dπ =
  Λ|w|²S, the matched estimator Eπ is (1 + β₁²)Λ|w|²S, the truncated one is (1 + β₁²)wᵀ(ΛI −
  Σ(η))wS, and for w = e_j, Dπ/Eπ_trunc = Λ/(Λ − Σ(η)_jj)·Dπ/Eπ_matched. Representation choices:
  matched scoring as grid drivers isometric on all of ℝ ⊕₂ L²(ν), an exact full-measure drive; the
  covariance-completed drive of the experiment agrees with it on V₄ only (sec8_infmark_completion),
  which suffices because every field involved lies in V₄; truncation as the benchmark over ν_η on
  drivers isometric for L²(ν_η), with its own jump floor h₀η not tied to h₀ (immaterial for an
  integrand-only perturbation, by Remark 6.1); Dπ against the full-measure exact solution; general
  mark shape w and index j (j = 2 the printed q₂); Eπ of Definition 3.7 and Dπ of (1.2), numbers
  correct at 0f005307. Unchanged since 7bff188a, whose reading cited the estimator as Definition 3.9
  (the number then). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_truncated_scoring ed839d34f480cba19b9cdb485bc867a0 by=claude-auditor source=B:ssec:infmark@610bf49a8825f58aa23ef3de83cb5b0c7317a57e6bd6cf992fb8e38e07c06880 -->

* `APosteriori.PaperSpec.sec8_infmark_rate` (`B:macros:infmark`, `B:ssec:infmark`). Reading at
  `0f005307`. B:ssec:infmark (body.tex 1171–1176): with a cutoff η the marks e > η are simulated
  explicitly, and at η = `\infEpsVal` their number per unit time per path has mean ∫_η^1 Λe⁻² de =
  Λ(η⁻¹ − 1) = `\infRateVal`, with Λ = `\infLambdaVal` (line 1145). B:macros:infmark
  (figs/aposteriori_infmark.tex 9–11): `\infLambdaVal` = 1, `\infEpsVal` = 10^{-3}, `\infRateVal` =
  999, printed at body.tex 1145, 1173 and 1175. The proposition states: for Λ > 0 and 0 < η ≤ 1, the
  interval integral ∫_η^1 Λ/e² de = Λ(η⁻¹ − 1), the mass ν((η, ∞)) = Λ(η⁻¹ − 1), and, for every
  Poisson random measure N of intensity dt ⊗ ν and 0 ≤ s ≤ t, E N((s, t] × (η, ∞)) = (t − s)Λ(η⁻¹ −
  1); and at Λ = 1, η = 1/1000 the integral, the formula 1·(1000 − 1) and the mass all equal 999.
  Representation choices: the mean number per unit time per path as the expected count of the
  Poisson random measure over a time interval divided by its length; η = 10⁻³ as the real 1/1000.
  The macro values match the pinned instance; the other statements of the benchmark take general Λ >
  0. Unchanged since 7bff188a. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_rate ed839d34f480cba1c0f641df8a27a628 by=claude-auditor source=B:ssec:infmark@610bf49a8825f58aa23ef3de83cb5b0c7317a57e6bd6cf992fb8e38e07c06880 source=B:macros:infmark@853a2760c854ca31f3c8580525e4032ee095f201e16ffe0b23f0a965fb147f89 -->

* `APosteriori.PaperSpec.sec8_nig_asymptotic` (`B:ssec:nigmark`). Reading at `0f005307`.
  B:ssec:nigmark (body.tex 1204–1246; this clause is 1213–1216): for the one-type symmetric NIG
  Lévy measure ν₀(de) = (δα/π) K₁(α|e|)/|e| de on ℝ∖{0} (1207–1212), K₁ the modified Bessel
  function of the second kind, the passage asserts K₁(z) ∼ z⁻¹ at the origin and hence
  ν₀(de) ∼ (δ/π)|e|⁻² de near e = 0, "the same small-jump exponent as Λe⁻²" of §6.1.5. The
  normalisation δ = α (1213) does not enter: the asymptote is printed with δ. The proposition
  states z·K₁(z) → 1 as z → 0⁺ and, for all α, δ > 0, e²·n(e) → δ/π as e → 0 with e ≠ 0, where
  n(e) = (δα/π) K₁(α|e|)/|e| for e ≠ 0 and n(0) = 0. Representation choices: K₁ is defined by its
  integral representation ∫_{t>0} e^{−z cosh t} cosh t dt, the standard one for z > 0 (the only
  arguments used are α|e| > 0); "∼" is read as a ratio limit of densities, equivalent to the
  printed asymptote since δ/π ≠ 0; the limit is two-sided on the punctured neighbourhood, matching
  ℝ∖{0}; α, δ > 0 are the implicit NIG parameter ranges, and general δ has the printed δ = α as an
  instance. The comparison with Λe⁻² is a reading of the exponent −2 and needs no further clause.
  Neither broader nor narrower than printed. Changed since the earlier reading (old body.tex
  1451–1498): the Figure 11 passage (B:fig:jumpenergy) is no longer attached; the text of this
  clause is unchanged in substance. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_asymptotic ed839d34f480cba1c1550c9966b42813 by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_nig_moments` (`B:macros:nigmark`, `B:ssec:nigmark`). Reading at
  `0f005307`. B:macros:nigmark (figs/aposteriori_nigmark.tex 6–8): line 8 defines
  \nigTypeEnergyVal = 1, printed at body.tex 1219 as the value of ∫e² ν₀(de) = δ/α under δ = α;
  this declaration carries the value δ/α, the normalisation δ = α being sec8_nig_types (line 6,
  J = 4, is sec8_nig_types; line 7, the path count, is protocol). B:ssec:nigmark (body.tex
  1216–1220): on each type ν₀(ℝ∖{0}) = ∞, ∫|e| ν₀(de) = ∞ and ∫e² ν₀(de) = δ/α = 1. The
  proposition states, for all α, δ > 0, that ν₀ is σ-finite, ν₀{0} = 0, ν₀(ℝ) = ∞, the lintegral
  of |e| against ν₀ is ∞ and the lintegral of e² is δ/α. Representation choices: ν₀ is a measure
  on ℝ with density 0 at the origin, so ν₀{0} = 0 and ν₀(ℝ) = ν₀(ℝ∖{0}); the integrals are
  lintegrals in [0, ∞], so "= ∞" is genuine; K₁ by its integral representation; at δ = α the
  value is ofReal 1 = 1, the printed type energy. σ-finiteness and ν₀{0} = 0 are extra
  conclusions. The docstring says "finite second moment" while the term gives the value δ/α: an
  understatement, not a mismatch. Changed since the earlier reading: B:fig:jumpenergy no longer
  attached; the moment display is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_moments ed839d34f480cba1cfcde84c8ae19b9e by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 source=B:macros:nigmark@735e8e9b660b90ea0c4b94926619b9130389171c5429bd36096947235255f89b -->

* `APosteriori.PaperSpec.sec8_nig_cutoff` (`B:ssec:nigmark`). Reading at `0f005307`.
  B:ssec:nigmark (body.tex 1223–1225, with 1216–1220): since e ∈ L²(ν₀) but ∫|e| ν₀(de) = ∞, the
  typewise jump integral is the L² limit of compensated truncations, and symmetry of ν₀ centres
  each truncation (the compensator ∫_{|e|>η} e ν₀(de) vanishes). The proposition states, for all
  α, δ > 0: for every η > 0, e is ν₀-integrable on {|e| > η} with integral 0; and the lintegral of
  e² over {|e| ≤ η} tends to 0 as η → 0⁺. Representation choices: truncation at the symmetric
  cutoff {|e| > η}; "centres" read as a zero compensator; the L² convergence is carried at the
  level of ν₀ by the vanishing omitted energy (which, by the isometry, is the L² distance of the
  truncation from the full integral) and at the level of the process by sec8_nig_process. Neither
  broader nor narrower than the measure-level part of the sentence. Changed since the earlier
  reading: line numbers only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_cutoff ed839d34f480cba1975abf47224aadbf by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_nig_exponent` (`B:ssec:nigmark`). Reading at `0f005307`.
  B:ssec:nigmark (body.tex 1223–1228): with no finite first moment available, symmetry gives the
  characteristic exponent ∫(cos(ue) − 1) ν₀(de) = δ(α − √(α² + u²)). The proposition states, for
  all real u and α, δ > 0, that cos(ue) − 1 is ν₀-integrable (so the Bochner integral is genuine,
  not the junk value 0) and that its integral is δ(α − √(α² + u²)); no first-moment hypothesis.
  Representation choices: the exponent is the cosine integral, the odd part removed by symmetry as
  printed; that it is the exponent of the cell law is supplied by sec8_nig_process with
  sec8_nig_mixture; general δ, the printed δ = α an instance. Changed since the earlier reading:
  line numbers only. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_exponent ed839d34f480cba13b79c53a0e4afed1 by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_nig_mixture` (`B:ssec:nigmark`). Reading at `0f005307`.
  B:ssec:nigmark (body.tex 1204, 1229–1232): every cell increment is sampled exactly, as a
  NIG(α, 0, 0, δτ) variable in the normal variance-mixture form √V ξ, V inverse-Gaussian and ξ
  standard normal, independent within each pair (and across types). The proposition states, for
  all α, δ, τ > 0, that the inverse-Gaussian law with density (a/√(2πv³)) e^{aα − a²/(2v) − α²v/2}
  on v > 0, a = δτ (mean a/α, shape a², checked against the standard IG(μ, λ) density), is a
  probability measure; that E e^{−u²V/2} = e^{δτ(α − √(α² + u²))}; and that under the product of
  this law with N(0, 1) the characteristic function of √V ξ is e^{δτ(α − √(α² + u²))}.
  Representation choices: NIG(α, 0, 0, δτ) is identified by its characteristic function
  e^{δτ(α − √(α²+u²))} (correct for β = μ = 0); independence of V and ξ is the product law;
  independence across types is sec8_nig_independent_types. Changed since the earlier reading:
  line numbers only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_mixture ed839d34f480cba181a9d7e0522a1942 by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_nig_process` (`B:ssec:nigmark`). Reading at `0f005307`.
  B:ssec:nigmark (body.tex 1204, 1223–1232): the typewise jump integral is the L² limit of
  compensated truncations, and its cell increment is exactly NIG(α, 0, 0, δτ), sampled as √V ξ.
  The proposition states, for all α, δ > 0, that ν₀ is σ-finite and, for every probability space,
  every Poisson random measure N with intensity dt ⊗ ν₀ on [0, ∞) × ℝ and every cell (a, b],
  0 ≤ a < b: the compensated integral J of the profile e over (a, b] is in L²(P) with mean 0 and
  E J² = (b − a)δ/α; the compensated integrals of the truncated profiles e·1{|e| > η} converge to
  J in L²(P) as η → 0⁺; and Law(J) is the law of √V ξ under IG(a = δ(b − a)) ⊗ N(0, 1).
  Representation choices: the cell is any (a, b], τ = b − a; J and the truncations are the
  library's compensated integral of a square-integrable deterministic profile (the L²(P) limit of
  compensated step integrals of simple profiles, with junk value 0 where no limit exists, which
  the variance clause excludes here); the truncations are therefore formed by that L² extension,
  not as the pathwise sum of the jumps exceeding η minus its (zero) compensator, and the agreement
  of the two is not part of the statement; NIG(α, 0, 0, δτ) is read through the mixture law, whose
  characteristic function is sec8_nig_mixture. Mean and variance are extra conclusions. Changed
  since the earlier reading: line numbers only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_process ed839d34f480cba1588671d19cbde0cd by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_nig_independent_types` (`B:ssec:nigmark`). Reading at `0f005307`.
  B:ssec:nigmark (body.tex 1204–1212, 1229–1232): on E = {1, …, J} × (ℝ∖{0}) with
  ν = ∑_j δ_j ⊗ ν₀, the disjoint types have independent, exactly sampled NIG(α, 0, 0, δτ) cell
  increments; the sampler pairs are independent across types. The proposition states, for all
  α, δ > 0 and every J, with ν = count(Fin J) ⊗ ν₀: ν is σ-finite and, for every Poisson random
  measure with intensity dt ⊗ ν and every cell 0 ≤ a < b, the compensated integrals L_j of the
  type features (k, e) ↦ 1{k = j} e are mutually independent and each has the law of √V ξ under
  IG(δ(b − a)) ⊗ N(0, 1). Mutual independence with these marginals is the docstring's "product of
  the one-type laws". Representation choices: Fin J × ℝ with 0-based types for
  {1, …, J} × (ℝ∖{0}) (ν₀{0} = 0); counting measure ⊗ ν₀ for ∑_j δ_j ⊗ ν₀; every J and δ, the
  printed J = 4, δ = α an instance; compensated integrals as in sec8_nig_process. The proposition
  concerns one cell: independence of the increments over disjoint cells, which exact sampling of
  the whole path also uses, is not stated; the passage does not state it either ("every cell
  increment", "independent … across types"), so this is not a mismatch. Changed since the earlier
  reading: line numbers; the old sentence on additive exponents is gone, the conclusion is the
  same. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_independent_types ed839d34f480cba1c7b8e5fdf1e02641 by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_nig_types` (`B:macros:nigmark`, `B:sec9:offprofile`,
  `B:ssec:nigmark`). Reading at `0f005307`. B:macros:nigmark (figs/aposteriori_nigmark.tex 6–8):
  line 6 sets J = 4 (printed at body.tex 1205 and in Table 2, 1262), line 8 the type energy 1
  under δ = α (body.tex 1219). B:sec9:offprofile (body.tex 1632): every jump structure except the
  single mark admits an off-profile mark-shape perturbation; for the NIG construction this needs a
  nonzero direction in L²(ν) orthogonal to the driving profile. B:ssec:nigmark (body.tex
  1205–1221, 1234–1246): J disjoint types each carrying ν₀ with δ = α; ν(E) = ∞ and
  ∫_E e² ν(de) = J; q_j(k, e) = 1{j = k} e satisfy ⟨q_j, q_k⟩_{L²(ν)} = δ_jk; the profile
  χ_NIG(j, e) = a_j e with a = (1, 0.7, 0.4, 0)/√1.65; the fourth type has zero driving
  coefficient and provides the off-profile direction. The proposition states, for every α > 0:
  for every J ≥ 1 and ν = count(Fin J) ⊗ NIG(α, δ = α), ν(univ) = ∞, the lintegral of e² is J,
  ∫ q_j q_k dν = δ_jk (Bochner integrals; the diagonal value 1 forces integrability, so it is a
  genuine L² inner product), and ∫ (a_j e)² dν(j, e) = ∑_j a_j² for every a : Fin J → ℝ; and at
  J = 4, ∫ q₄ · χ_NIG dν = 0 with the printed a (q₄ is index 3 of Fin 4). Each type's energy 1
  is the diagonal ⟨q_j, q_j⟩ = 1, the value \nigTypeEnergyVal; q₄ has norm 1 by orthonormality at
  J = 4, so it is the nonzero off-profile direction B:sec9:offprofile needs. Representation
  choices: Fin J × ℝ for {1, …, J} × (ℝ∖{0}), 0-based index; inner products as Bochner integrals
  of products; every J ≥ 1 with J = 4 the instance; the orthogonality of q₄ to χ_NIG holds
  pointwise because a₄ = 0, which is the printed reason. Changed since the earlier reading:
  B:tab:jumpladder is no longer attached (its caption now states only the single-mark necessity,
  sec8_contmark_single_mark); B:sec9:offprofile, line 1632, is unchanged in substance. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_types ed839d34f480cba13c1fcce313e6bdd9 by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:macros:nigmark@735e8e9b660b90ea0c4b94926619b9130389171c5429bd36096947235255f89b -->

* `APosteriori.PaperSpec.sec8_nig_profile` (`B:ssec:nigmark`). Reading at `0f005307`.
  B:ssec:nigmark (body.tex 1239–1246): the typewise profile χ_NIG(j, e) = a_j e with
  (a₁, a₂, a₃, a₄) = (1, 0.7, 0.4, 0)/√1.65, and "the fourth type has zero driving coefficient".
  The proposition, without hypotheses, takes exactly that vector on Fin 4 (decimal literals are
  exact reals) and states ∑_j a_j² = 1 (1 + 0.49 + 0.16 = 1.65) and a₄ = 0 (index 3). The unit
  norm is not printed as a sentence but is the evident purpose of the printed /√1.65; with the
  energy identity of sec8_nig_types it gives ‖χ_NIG‖_{L²(ν)} = 1. The evaluated fields
  h_i = γ_i a_j e, U_i = u_i a_j e (1244–1245) are sec8_riccati_feedback_explicit, not this
  clause. Changed since the earlier reading: line numbers only. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_profile ed839d34f480cba1781c836086231d35 by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_riccati_feedback_explicit` (`B:sec8:riccati-ref`, `B:ssec:nigmark`).
  Reading at `0f005307`. B:sec8:riccati-ref (body.tex 957–975): for the linear benchmark of §6.1.1
  (b = āG⁺G𝔼X − β₁GᵀY, σ = σ₀ − β₁GᵀZ, h = h₀ − β₁GᵀU, f = β₂GX + c̄G𝔼X, g = GX + ḠG𝔼X, a single
  mark, the β₁ > 0 branch of Assumption 2.5), the exact discrete solution is affine, Yᵢ = PᵢXᵢ + pᵢ,
  with P_N = G, Pᵢ = (I + β₁τP_{i+1}Gᵀ)⁻¹(P_{i+1} + β₂τG); the integrands solve the implicit
  feedback Zᵢ = P_{i+1}σᵢ, Uᵢ = P_{i+1}hᵢ, hence (I + β₁P_{i+1}Gᵀ)Zᵢ = P_{i+1}σ₀ and (I +
  β₁P_{i+1}Gᵀ)Uᵢ = P_{i+1}h₀, and both systems are uniquely solvable along the positive Riccati
  branch because I + β₁P_{i+1}Gᵀ has eigenvalues at least 1. The explicit inverse form is not
  printed; it is the unique solution that the printed systems and their solvability determine.
  B:ssec:nigmark (body.tex 1204–1246, lines 1239–1246 for this clause): the affine decoupling and
  pointwise Kunita–Watanabe calculation apply with the typewise profile χ_NIG(j, e) = a_j e, so
  hᵢ(j, e) = γᵢa_j e and Uᵢ(j, e) = uᵢa_j e with deterministic scalars γᵢ, uᵢ. At n = m = 1, G = 1,
  ν = ∑_j δ_j ⊗ ν₀ and h₀ = h·χ_NIG ∈ L²(ν), the proposition gives Uᵢ = (1 +
  β₁P_{i+1})⁻¹P_{i+1}h·χ_NIG ν-a.e., which is the U form with deterministic uᵢ; the h form is then
  hᵢ = h₀ − β₁Uᵢ by the coefficient. The proposition states: for every probability space carrying a
  Lévy driver (Brownian motion of dimension d and a Poisson random measure of σ-finite intensity ν
  on a countably generated mark space), an initial σ-field 𝒢₀ independent of the driver filtration,
  a grid τ = T/N > 0, any G ∈ ℝ^{m×n}, any ā, c̄, Ḡ, any β₁, β₂ ≥ 0, σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ),
  any P with P_N = G and the printed recursion, and every vector tuple over the enlarged grid
  drivers that solves the scheme and follows the benchmark coefficients: at every step i, almost
  surely, the m×d matrix of Brownian integrand parts equals (I + β₁P_{i+1}Gᵀ)⁻¹P_{i+1}σ₀ (σ₀ read as
  an n×d matrix) and, for ν-a.e. e, the jump integrand Uᵢ(e) ∈ ℝᵐ equals (I +
  β₁P_{i+1}Gᵀ)⁻¹P_{i+1}h₀(e). Representation choices: an exact discrete solution is an HVecTuple
  with IsScheme and Follows, quantified universally (no existence is asserted); Zᵢ is assembled row
  by row from the Brownian components of the backward coordinates' integrands; h₀ is a general L²(ν;
  ℝⁿ) jump floor instead of the printed constant at a single mark, which also covers the
  mark-dependent profiles of §6.1.4–§6.1.6; β₁ ≥ 0 instead of β₁ > 0; Mathlib's matrix inverse, its
  invertibility being the content of the sibling sec8_riccati_solvable. Broader than printed in G,
  the parameters, the mesh, the mark measure and the profile; the printed benchmark and the NIG
  profile are instances. Compared with the reading at 7bff188a: lines 957–975 are textually
  unchanged and the NIG paragraph was reworded without changing what it takes from this clause; same
  verdict. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_feedback_explicit ed839d34f480cba1a706663165d983d6 by=claude-auditor source=B:sec8:riccati-ref@4208d88c01df8a3291bf2ae1ba5df608b90eddd081b761cca3ec901208f17f6a source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_inventory_optimality` (`B:ssec:lqinv`). Reading at `0f005307`.
  B:ssec:lqinv (body.tex 1414–1440): the optimality system of the control problem (dynamics and J
  at 1419–1427) is a fully coupled MV-FBSDEJ (1414–1415); the mean-field Pontryagin principle gives
  u⋆ = −R⁻¹Y and, with p = 2Y, the displayed Hamiltonian system (1428–1437); −āE[Y] is the
  mean-field adjoint of the crowding term −ām (1438–1440). The proposition: for n = d = 1, a Lévy
  driver on the enlarged basis, σ-finite ν, T > 0, any κ, ā, σ₀, h₀, ξ₀ and R, Q, Q̄, Q_T, Q̄_T > 0,
  every solution (X, Y, Z, U) in 𝒮 of `inventoryCoeffs` (driver with −āE[Y]) and u⋆ = −Y/R, and
  every du progressive with E∫|du|² < ∞ and dx progressive, a.s. continuous, E sup|dx|² < ∞ with
  dx_t = ∫₀ᵗ (−κ dx_s − ā E[dx_s] + du_s) ds a.s.: J(X + dx, u⋆ + du) − J(X, u⋆) = J(dx, du) and
  J(X, u⋆) ≤ J(X + dx, u⋆ + du), J the printed objective (no factor 1/2). Representation choices:
  the principle in verification form; competitors parametrised as u⋆ + du with states X + dx (same
  ξ₀ and noise, so their difference solves the variation equation); J(dx, du) ≥ R E∫|du|² makes the
  optimiser unique; the adjoint relation is carried by the presence of −āE[Y], without which the
  cross term does not vanish; the necessary-condition derivation is not stated; ν σ-finite with
  h₀ ∈ L²(ν). Existence of a solution is `sec8_inventory_continuous_wellposed`. Since the earlier
  reading only line numbers moved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_optimality ed839d34f480cba143fa3354f7e4f605 by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 -->

* `APosteriori.PaperSpec.sec8_inventory_continuous` (`B:ssec:lqinv`). Reading at `0f005307`.
  B:ssec:lqinv (body.tex 1413–1463): the Hamiltonian system (1431–1437)
  dX = [−κX − ām − R⁻¹Y]dt + σ₀dW + h₀dÑ, m = EX, −dY = [−κY − āEY + Q(X − m) + Q̄m]dt − ZdW
  − UdÑ, Y_T = Q_T(X_T − m_T) + Q̄_T m_T; "a two-Riccati state-feedback decoupling" (1414–1416,
  shared with other clauses); "The exact solution is affine, Y_t = P_t(X_t − m_t) + Π_t m_t,
  Z_t = P_tσ₀, U_t = P_th₀, with (P, Π) solving two scalar Riccati equations" (1443–1447). The
  Riccati equations are not printed. Appendix D.2 (appendices.tex 998–999) takes cost positivity
  Q, Q̄, R, Q_T, Q̄_T > 0. The proposition: for T > 0, R > 0, Q, Q̄ > 0, Q_T, Q̄_T ≥ 0, any κ, ā,
  σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ), σ-finite ν: (a) P′ = 2κP + P²/R − Q, P(T) = Q_T and
  Π′ = 2(κ + ā)Π + Π²/R − Q̄, Π(T) = Q̄_T have solutions on [0, T] (derivatives within [0, T]);
  (b) for any such P, Π and every solution (X, Y, Z, U) of inventoryCoeffs (the printed system,
  coordinatewise on ℝⁿ) in the companion paper's solution class, on each coordinate, a.s. for all
  t ∈ [0, T], Y_t = P_t(X_t − m_t) + Π_t m_t with m_t = EX_t, and for a.e. t, a.s., Z_t = P_tσ₀
  and U_t(e) = P_th₀(e) for ν-a.e. e. I rederived both equations from the ansatz (matching the
  X − m and m parts of dY = −f dt + Z dW + U dÑ): they are the right ones. Representation choices:
  the Riccati equations supplied; general n, d and σ-finite ν with h₀ a mark function (the
  printed model is n = d = 1 with one mark of rate ν(E)); integrands identified dt⊗dP-a.e. and
  ν-a.e.; "the exact solution" read as every solution in the companion paper's class (expected
  path supremum finite, a subset of 𝒮), which by uniqueness in 𝒮 (head of §5 with Appendix D.2)
  is the exact solution; the parameter hypotheses contain the cost-positive model (Q_T, Q̄_T ≥ 0
  broader). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_continuous ed839d34f480cba194ff56fedfea1066 by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 -->

* `APosteriori.PaperSpec.sec8_inventory_continuous_wellposed` (`B:ssec:lqinv`). Reading at
  `0f005307`. B:ssec:lqinv (body.tex 1443–1447): "The exact solution is affine, …" presupposes
  that the Hamiltonian system (1431–1437) has exactly one solution; the basis is the head of §5
  (body.tex 740–743: under Assumptions 2.2–2.5 the continuous system has a unique solution in 𝒮,
  cited) with 1462–1463, which defer the verification of Assumptions 2.2–2.5 to Appendix D.2
  (cost positivity Q, Q̄, R, Q_T, Q̄_T > 0, appendices.tex 998–999; n = m = d = 1). The
  proposition: for d ≥ 1, n ≥ 1, T > 0, R, Q, Q̄, Q_T, Q̄_T > 0, any κ, ā, σ₀, h₀ ∈ L²(ν; ℝⁿ),
  σ-finite ν and every ξ₀ ∈ L²(Ω, 𝒢₀; ℝⁿ), the inventory system has a solution in the companion
  paper's class, and any two have X and Y indistinguishable on [0, T] and
  E∫₀ᵀ|Z¹ − Z²|² dt = 0, E∫₀ᵀ‖U¹ − U²‖²_{L²(ν)} dt = 0, coordinatewise. Representation choices: the
  existence and uniqueness that the definite article presupposes, stated in the companion paper's
  class (uniqueness in the larger 𝒮 is the cited standing result); the datum 𝒢₀-measurable (the
  σ-algebra of the initial enlargement, the companion paper's datum class); general n, d, ν, d ≥ 1
  matching the printed Brownian model; the parameter hypotheses are Appendix D.2's cost
  positivity. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_continuous_wellposed ed839d34f480cba1988c279e015af7e3 by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 -->

* `APosteriori.PaperSpec.sec8_inventory_reference` (`B:ssec:lqinv`). Reading at `0f005307`.
  B:ssec:lqinv (body.tex 1414–1416 and 1451–1459): an exact discrete reference for X, Y, Z, U;
  P_N = Q_T, Pᵢ = ((1 − κτ)P_{i+1} + τQ)/(1 + κτ + τP_{i+1}/R), Π_N = Q̄_T,
  Πᵢ = ((1 − (κ + ā)τ)Π_{i+1} + τQ̄)/(1 + (κ + ā)τ + τΠ_{i+1}/R), m_{i+1} = mᵢ(1 − τ(κ + ā + Πᵢ/R))
  from m₀ = E X₀, Y^πᵢ = Pᵢ(X^πᵢ − mᵢ) + Πᵢmᵢ, Z^πᵢ = P_{i+1}σ₀, U^πᵢ = P_{i+1}h₀. The proposition:
  on the Lévy grid drivers of the enlarged basis, τ = T/N > 0, any n, d, σ₀, h₀ ∈ L²(ν; ℝⁿ), κ, ā,
  R > 0, Q, Q̄, Q_T, Q̄_T ≥ 0, 1 + κτ > 0 and 1 + (κ + ā)τ > 0: if P, Π satisfy the printed
  recursions and m the printed mean recursion from m₀ = E X₀ for an exact discrete solution Θ of
  `inventoryCoeffs`, then all denominators are positive, E X_k = m_k, Y_k = P_k(X_k − m_k) + Π_k m_k
  a.s., Zᵢ = P_{i+1}σ₀ and Uᵢ = P_{i+1}h₀ (ν-a.e.) a.s., and M_k = 0 a.s., coordinatewise. I
  checked the recursions against the scheme: the centred and mean parts of Yᵢ = Eᵢ[Y_{i+1}] + τfᵢ
  give the P and Π recursions and the m recursion with Πᵢ, and the Kunita–Watanabe projection of
  P_{i+1}(σ₀ΔWᵢ + h₀ΔÑᵢ) gives Z, U and M = 0. Representation choices: the vector system
  coordinatewise with scalar parameters (n = d = 1 an instance); ν σ-finite, h₀ general; costs ≥ 0
  with R > 0; M = 0 added (used by Figure 6); X is determined by the scheme, not in closed form.
  The grid condition is not printed: it makes the printed divisions well defined and is needed in
  general (for 1 + κτ ≤ 0 the denominator 1 + κτ + τQ_T/R can vanish), holds on every grid when
  κ, κ + ā ≥ 0, and since the canonical κ, ā are not printed no printed case is shown excluded;
  it is narrower than an unconditional reading only on coarse grids with κ < 0 or κ + ā < 0.
  Since the earlier reading only line numbers moved. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_reference ed839d34f480cba1feefa9adc7135751 by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 -->

* `APosteriori.PaperSpec.sec8_inventory_wellposed` (`B:ssec:lqinv`). Reading at `0f005307`.
  B:ssec:lqinv (body.tex 1414–1416, 1451–1459): "the exact discrete reference" presupposes that
  the scheme has an exact discrete solution and that it is the one the recursions describe. The
  proposition: in the setting and under the grid conditions of `sec8_inventory_reference`, for
  every ξ₀ ∈ L² measurable for the enlarged filtration at time 0 there is an exact discrete solution
  Θ of `inventoryCoeffs` with X₀ = ξ₀, and every exact discrete solution with X₀ = ξ₀ a.s. agrees
  with it a.s. in X, Y, the integrands and M. With `sec8_inventory_reference` the printed
  reference is that solution. Representation choices as for `sec8_inventory_reference`. Stronger
  than printed: existence and uniqueness on every grid with the two conditions, where the general
  Theorem 3.6 gives them for τ < τ₀; the inventory passage prints no condition. Since the earlier
  reading only line numbers moved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_wellposed ed839d34f480cba1f6575acf77700cb1 by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 -->

* `APosteriori.PaperSpec.app_inventory_admissible` (`B:app:inv-admiss`, `B:ass:offdiag`,
  `B:conv:nodewise`, `B:ssec:lqinv`). Reading at `0f005307`. B:app:inv-admiss (appendices.tex
  965–1004, Appendix D.2): the inventory benchmark satisfies Assumptions 2.2–2.5 (965–966), with
  G = 1 (scalar n = m = d = 1, Assumption 2.4 with c_G = 1), over law-consistent inputs, with
  β₁ = 0, β₂ = min{Q, Q̄} > 0 and α = min(Q_T, Q̄_T) > 0 under cost positivity
  Q, Q̄, R, Q_T, Q̄_T > 0 alone (998–999), β₁ = 0 being admissible because n = m (995–997).
  B:ass:offdiag (appendices.tex 790–799, Assumption C.1): its last sentence, every benchmark
  coefficient is globally Lipschitz in its measure argument and so satisfies C.1. B:conv:nodewise
  (body.tex 359–367, Convention 3.1): the discrete results use representatives satisfying the
  inequalities at every node with constants uniform in the grid, and for the benchmark
  coefficients the hypotheses hold for every t ∈ [0, T]. B:ssec:lqinv (body.tex 1447–1449): h₀ is
  independent of U, so the model lies in the β₁ = 0, G-injective branch of Assumption 2.5. The
  proposition: over every filtered probability space and σ-finite countably generated (E, ν), for
  n ≥ 1, any d, T > 0, any κ, ā, σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ), R, Q, Q̄, Q_T, Q̄_T > 0 and
  ξ₀ ∈ L²(Ω, ℱ₀), the coefficients `inventoryCoeffs` (b = −κx − ā m_X(μ) − R⁻¹y, σ = σ₀, h = h₀,
  f = −κy − ā m_Y(μ) + Q(x − m_X(μ)) + Q̄ m_X(μ), g = Q_T(x − 𝔟(ρ)) + Q̄_T 𝔟(ρ): the system of
  §6.2.4) satisfy the joint Borel measurability of §2.2, Assumption 2.2, Assumption 2.3 with
  L = max(|κ| + |R|⁻¹ + |Q| + 2|ā| + |Q̄ − Q|, |Q_T| + |Q̄_T − Q_T|), Assumption 2.5 with G = I_n,
  α = min(Q_T, Q̄_T), β₁ = 0, β₂ = min(Q, Q̄) (its admissibility field included), Convention 3.1
  on every N with (L, 0, min(Q, Q̄)), Assumption C.1 with L_μ = L, and Assumption 5.4
  (`CoeffTimeRegular`). Each passage is a conjunct: D.2 the 2.2/2.3/2.5 block; C.1 its conjunct;
  Convention 3.1 the node conditions on every grid with grid-uniform constants (the "every t"
  sentence at its own strength is `app_inventory_admissible_every_t`); §6.2.4 the β₁ = 0, G = I,
  m = n, α, β₂ > 0 branch. Representation choices: the vector system with G = I_n and scalar
  parameters, n = d = 1 an instance; h₀ any element of L²(ν) and ν σ-finite (the paper: a Poisson
  process of rate ν(E)); an explicit L where the paper prints none, reused as L_μ; diagonal inputs
  as the law-consistent inputs. Stronger than D.2 prints: joint Borel measurability, Convention
  3.1, C.1 and time regularity are not in D.2 (they come from §2.2, Convention 3.1, Assumption C.1
  and the remark after Assumption 5.4 that time-independent coefficients give ω ≡ 0, body.tex
  806–807). The full rank of G = 1 (Assumption 2.4, c_G = 1) is not a conjunct; it is a fact about
  the identity matrix. Since the earlier reading ("faithful") only line numbers moved.
  Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba18109451ad06b2889 by=claude-auditor source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 source=B:app:inv-admiss@22e64c1b2e8c88b4d040a9f7a72394e67e8689e4660678a7b7db3e78418d1b90 -->

* `APosteriori.PaperSpec.sec8_inventory_hamiltonian` (`B:ssec:lqinv`). Reading at `0f005307`.
  B:ssec:lqinv (body.tex 1428–1430): the Pontryagin principle gives u⋆ = −R⁻¹Yₜ with the adjoint
  normalised as pₜ = 2Yₜ. The proposition: for R > 0 and all y, u ∈ ℝ,
  Ru² + 2yu − (R(−y/R)² + 2y(−y/R)) = R(u + y/R)², and Ru² + 2yu ≤ its value at −y/R exactly when
  u = −y/R: the control part Ru² + pu of the Hamiltonian of the printed J (no factor 1/2), p = 2y,
  is uniquely minimised at −y/R. Optimality for J is `sec8_inventory_optimality`. Since the earlier
  reading only line numbers moved. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_hamiltonian ed839d34f480cba144a73b67f846b44f by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 -->

* `APosteriori.PaperSpec.app_inventory_beta1_forced` (`B:app:inv-admiss`, `B:ssec:lqinv`).
  Reading at `0f005307`. B:app:inv-admiss (appendices.tex 994): the additive noise leaves no δZ, δU
  on the left of (2.7), so β₁ = 0 is forced. B:ssec:lqinv (body.tex 1447–1449): h₀ is independent
  of U, so the model lies in the β₁ = 0 branch. The proposition: over every filtered probability
  space and σ-finite ν, for n, d ≥ 1, T > 0, all κ, ā, R, Q, Q̄, Q_T, Q̄_T, σ₀, h₀ and α, β₁, β₂, if
  `inventoryCoeffs` satisfies Assumption 2.5 with G = I_n and (α, β₁, β₂), then β₁ = 0.
  Representation choices: the vector system with G = I_n; no cost positivity needed; the forcing
  comes from the Brownian channel (d ≥ 1), so it holds even for ν = 0. The §6.2.4 sentence gives
  the jump channel as the reason, which alone forces β₁ = 0 only when ν ≠ 0; with d = 1 in the
  paper's model both give the printed conclusion. Since the earlier reading only line numbers
  moved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_beta1_forced ed839d34f480cba1dbcd5c9bc4f08a12 by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 source=B:app:inv-admiss@22e64c1b2e8c88b4d040a9f7a72394e67e8689e4660678a7b7db3e78418d1b90 -->

* `APosteriori.PaperSpec.sec8_inventory_jump_nonzero` (`B:ssec:lqinv`). Reading at `0f005307`.
  B:ssec:lqinv (body.tex 1416–1417): the jump integrand is nonzero at every interior node, so the
  U-component of Dπ is tested nontrivially; by 1459 it is U^πᵢ = P_{i+1}h₀. The proposition: in
  the setting of `sec8_inventory_reference`, with R > 0, Q, Q̄, Q̄_T ≥ 0, Q_T > 0, 1 + κτ > 0,
  κτ < 1 (or κτ ≤ 1 and Q > 0), h₀ ≠ 0 and any ā: for every exact discrete solution and every
  i < N, a.s. some coordinate of Uᵢ is nonzero, and Σ_c E‖U_{c,i}‖² > 0. Representation choices:
  "interior node" read as every step i < N (Uᵢ exists for i < N; i = 0 included); "tested
  nontrivially" read as positive energy of U^πᵢ, so a candidate with Û = 0 has D_U > 0; the
  hypotheses h₀ ≠ 0, Q_T > 0 and the grid condition are not printed but are needed in general
  (κτ = 2, Q_T = 1, τQ = 1 give P_{N−1} = 0, so U_{N−2} = 0); the canonical parameters are not
  printed. Since the earlier reading only line numbers moved. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_inventory_jump_nonzero ed839d34f480cba15665970f17cc2ce4 by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 -->

* `APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr` (`B:fig:matched`,
  `B:rem:exact-effectivity`). Reading at `0f005307`. B:rem:exact-effectivity (body.tex 983–998):
  on the scalar state-law affine benchmark (m = n = d = 1, G = 1), perturbing only Z and U by
  arbitrary square-integrable F_{t_i}-measurable integrands with X, Y, M unchanged, and with
  A = Σ_i τ E(|Ẑ_i − Z_i|² + ‖Û_i − U_i‖²_{L²(ν)}): Dπ = A, Eπ = (1 + β₁²)A, so
  Dπ/Eπ = (1 + β₁²)⁻¹ whenever A > 0; the identity also holds with a deterministic mark-dependent
  jump profile. B:fig:matched (body.tex 1707–1710, Figure 3): the integrand effectivity on the
  continuous-mark benchmark (§7.1.7: h(e) = h₀χ(e) − β₁U(e), ν = Λ de on [0, 1]) at N = 160,
  β₁ ∈ {0.3, 1, 2}, against the population prediction (1 + β₁²)⁻¹; the rest describes plotted
  output. The proposition: for every enlarged Lévy basis with d = 1 and σ-finite ν, T and N ≥ 1
  with T/N > 0, all ā, c̄, Ḡ, β₁, β₂, σ₀, h₀ ∈ L²(ν), ξ₀, every exact discrete solution Θπ of the
  benchmark with G = 1 (IsScheme, Follows, X₀ = ξ₀ a.s.) and every candidate Θ whose X, Y, M
  agree a.s. with those of Θπ at every node: if A = Σ_i (T/N) E‖Ẑ_i − Z_i‖² > 0 (the integrand
  is the pair (Z, U) ∈ ℝ ⊕₂ L²(ν), squared norm |Z|² + ‖U‖²), then Eπ > 0 and
  Dπ/Eπ = 1/(1 + β₁²). Representation choices: the exact solution is a hypothesis, not
  constructed; "unchanged" is a.s. equality at every node; Eπ uses the true ξ₀; benchmark
  parameters are free and no admissibility hypothesis is made; h₀ is any L²(ν) profile and ν any
  σ-finite measure, which covers the single-mark benchmark and the continuous-mark benchmark of
  Figure 3 (h₀χ ∈ L²(Λ de)); the identity holds on every grid, so at N = 160 and each plotted
  β₁ and integrand direction. Broader than printed only in the data. Changed since the earlier
  reading: Remark 8.1 is now Remark 6.1 (passage unchanged), and the figure is now Figure 3 with
  no panels. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr ed839d34f480cba18513cc687a8742c2 by=claude-auditor source=B:rem:exact-effectivity@66c40483cad19cc95090d4a7bc4ceb84f1a295b80868330007dd35668ff03797 source=B:fig:matched@2b6868ddca81fb515980a4771026581d502e0f860070d00a630a391e08fb4ec9 -->

* `APosteriori.PaperSpec.sec9_inventory_components` (`B:fig:inventory-components`). Reading at
  `0f005307`. B:fig:inventory-components (body.tex 1791–1795, Figure 6 caption): panel (b) shows
  the components D_X, D_Y, D_Z, D_U of (1.2); D_M = 0 since M̂ = M^π = 0; the jump term is
  D_U = Σᵢ τν(E) E|Ûᵢ − U^πᵢ|². The proposition: for finite ν, any n, m, d, the Lévy grid drivers
  of the enlarged basis with τ = T/N, and two candidates Θ, Θ' ∈ 𝒮_π whose jump integrands are the
  mark-constants uᵢ(ω), u'ᵢ(ω) and whose orthogonal martingales vanish identically:
  Dπ(Θ, Θ') = D_X + D_Y + D_Z + D_U + D_M, the five terms of (1.2) in order, with
  D_U = Σᵢ τ ν(E) Σ_c E|u_{c,i} − u'_{c,i}|², and D_M = 0. Representation choices: general
  candidates with mark-constant jump integrands (the inventory jumps are a Poisson process of rate
  ν(E), line 1440, and the solver outputs a scalar U); the hypotheses are pointwise in ω, whereas
  `sec8_inventory_reference` gives M^π = 0 and U^πᵢ = P_{i+1}h₀ only a.s., so applying the
  statement to the exact solution passes through an a.s. modification, which leaves Dπ unchanged.
  The checkpoint count and the bands (1792–1795) are figure content. Since the earlier reading
  the caption merged into Figure 6 with the same formulas. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_inventory_components ed839d34f480cba1693fcaed4270f57a by=claude-auditor source=B:fig:inventory-components@3a4145397eb9881b6e7dc8eb71c90b3e56761ebf6a0ec38e9828d82107d4c61e -->

* `APosteriori.PaperSpec.rem_omega_independent` (`B:sec5:omega-rate`, `B:sec9:omega-zero`).
  Reading at `0f005307`. B:sec5:omega-rate (body.tex 804–807, after Assumption 5.4): the norms in
  (5.3), the Hölder rate (sec5_omega_holder_rate), and "time-independent coefficients give
  ω ≡ 0" (806–807), this clause. B:sec9:omega-zero (body.tex 1585 from col. 36 – 1586): "Here
  ω ≡ 0 because the coefficients are time independent", for the linear benchmark of §7.1.4; its
  "because" is this implication, its instance (the benchmark is time independent) is
  rem_joint_admiss. The proposition: for every σ-finite ν on a countably generated E, n, m, d, T
  and coefficients C with b, σ, h, f equal at all s, t ∈ [0, T] for all θ ∈ H and μ ∈ P₂(H),
  timeModulus T C τ = 0 for every real τ. Representation choices (of the definition): ω is (5.3)
  with s, t ∈ [0, T], valued in [0, ∞], each coefficient normed in its value space (Euclidean,
  Euclidean on the n × d entries = Frobenius, L²(ν; ℝⁿ)); "time-independent" concerns b, σ, h, f
  (g carries no time). Unchanged since the earlier reading (then Remark 6.5). Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.rem_omega_independent ed839d34f480cba14f44509f3ca3fd3a by=claude-auditor source=B:sec9:omega-zero@32424df7145483d81377a67f7e295b2b6f0dfc4aaa0b294415e91ed3a65d46fd source=B:sec5:omega-rate@492508c41a75ef09f7b26e62c47a752a7af4dea1241849e4acf61a256644f1a4 -->

* `APosteriori.PaperSpec.sec8_contmark_single_mark` (`B:sec9:offprofile`, `B:ssec:contmark`,
  `B:tab:jumpladder`). Reading at `0f005307`. B:ssec:contmark (body.tex 1111 and 1133–1135): the
  benchmarks of §6.1.1–§6.1.3 carry a single jump mark, so Uᵢ has one degree of freedom per step,
  and an off-profile (pure mark-shape) error cannot arise in a single-mark model. B:sec9:offprofile
  (body.tex 1632): the single-mark benchmark is the one structure that admits no off-profile
  perturbation. B:tab:jumpladder (body.tex 1648–1649, Table 6 caption): an off-profile mark-shape
  perturbation requires more than one integrand degree of freedom, which is why the single-mark row
  reports none. The proposition states: for every measurable mark space E, mark e₀, mass c ≠ ∞ and
  nonzero χ ∈ L²(c δ_{e₀}): every g ∈ L²(c δ_{e₀}) equals rχ for some real r, and every δ ∈ L²(c
  δ_{e₀}) with ⟨δ, χ⟩ = 0 is zero. Representation choices: Mathlib L² classes; the deterministic
  integrand space, applied to Uᵢ(ω) ω by ω; any nonzero profile (the single-mark floor h₀ an
  instance); c = 0 vacuous, there being no nonzero χ. The caption is read at the only
  one-degree-of-freedom structure of its table; read on its own, "requires more than one integrand
  degree of freedom" is the general fact that in an integrand space of dimension at most one an
  element orthogonal to a nonzero profile vanishes, and the proposition states it only for the
  spaces L²(c δ_{e₀}) (narrower than that general form; see Findings). Compared with 7bff188a: the
  caption now reads "requires more than one integrand degree of freedom" instead of "exists only
  where the integrand has more than one degree of freedom", the same necessary condition. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_single_mark ed839d34f480cba15917f3d8c4804e68 by=claude-auditor source=B:ssec:contmark@b03b713b78a73eadf019ab7f7f5a7c2df86867dc351e118e912b6b13b56e47fb source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:tab:jumpladder@57de78fd7666a1c6fc589016dffe552409e2de3b8cd7d895110e4a7e11e53a29 -->

* `APosteriori.PaperSpec.sec9_matched_scaling` (`B:ssec:matched`). Reading at `0f005307`.
  B:ssec:matched (body.tex 1666–1674): on the continuous-mark benchmark (§6.1.4: n = m = d = 1,
  G = 1, ν = Λ de on [0, 1], h(e) = h₀χ(e) − β₁U(e)), one channel is perturbed along a direction
  scaled by ε = (d/D̂π(1))^{1/2} to a common target d; "For the Monte Carlo estimates D̂π, Êπ …
  Calibration and scoring share paths and the control-variate law convention. Both quantities
  scale quadratically, so their ratio is unchanged across targets to round-off." The proposition
  states, for the linear benchmark benchCoeffs with any G ∈ ℝ^{m×n}, ν, jump floor h₀ ∈ L²(ν; ℝⁿ)
  and parameters, an exact discrete solution Θπ (IsScheme, Follows, X₀ = ξ₀) on τ = T/N, a
  candidate Θ¹ and a candidate Θᵉ equal a.s. to Θπ + ε(Θ¹ − Θπ) in X, Y, the integrand pair
  (Z, U) ∈ ℝᵈ ⊕₂ L²(ν) and M: Dπ(Θᵉ) = ε² Dπ(Θ¹), Eπ(Θᵉ) = ε² Eπ(Θ¹) (Eπ at each candidate's own
  laws, Definition 3.7; Dπ of (1.2)), and for ε ≠ 0 the effectivities agree. The identity is
  true because the coefficients are affine in the state and in E X and the exact tuple has zero
  residuals. Representation choices: the population Dπ, Eπ stand for the Monte Carlo estimates
  D̂π, Êπ; at the population level the control-variate law input and the candidate's own law
  coincide, so the convention the sentence names is invisible to the proposition; "to round-off"
  is numerical. Broader in the benchmark (any linear benchmark; the continuous-mark one is the
  instance h₀ := h̄₀χ). The sampled identity the sentence literally asserts is not stated (see
  Findings). Changed since the earlier reading (old 1975–2016): the sentence now names the shared
  calibration/scoring paths and the control-variate law convention as the reason; numbers updated
  (§7.1.7, Definition 3.7, (1.2)). Verdict: faithful with representation choices (population
  reading).
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_scaling ed839d34f480cba18312dd7c4a2ca303 by=claude-auditor source=B:ssec:matched@220710852cc5b46ad16f11d9914bf828d3911ef6cbe085fd1d8a08bf81250a25 -->

* `APosteriori.PaperSpec.sec9_matched_shares` (`B:ssec:matched`). Reading at `0f005307`.
  B:ssec:matched (body.tex 1676–1679, 1682–1688; Table 7 at β₁ = 1, caption 1691): the three
  integrand directions Z, U_∥ = χ, U_⊥ = φ₂ contribute equally to the forward and backward
  cumulative defects at β₁ = 1 (and nothing to r₀ˣ, r_Tʸ); repeated at β₁ = 0.3 and 2 with
  β₂ = 1, "the residual shares follow the predicted ratio β₁² : 1, with Monte Carlo variation in
  the measured second moments". Context: Remark 6.1 (983–998), integrand-only perturbations by
  square-integrable F_{t_i}-measurable integrands, X, Y, M unchanged, A = ∑_i τ E(|δZ_i|² +
  ‖δU_i‖²_{L²(ν)}). The proposition states, for the scalar benchmark (m = n = d = 1, G = 1, any ν,
  h₀ ∈ L²(ν), ā, c̄, Ḡ, β₁, β₂, σ₀, T, N), an exact discrete solution Θπ with X₀ = ξ₀ and a
  candidate Θ whose X, Y, M equal those of Θπ a.s. (its integrands any square-integrable
  node-adapted ones, as HVecCand requires): E|X̂₀ − ξ₀|² = 0, E|Ŷ_N − g(X̂_N, Law X̂_N)|² = 0,
  maxᵢ E|Cˣᵢ|² = β₁² A and maxᵢ E|Cʸᵢ|² = A. For A > 0 the shares of Eπ = (1 + β₁²)A are 0, 0,
  β₁²/(1 + β₁²), 1/(1 + β₁²): ratio β₁² : 1, equal at β₁ = 1. Representation choices: the
  population terms are the "predicted" shares (the passage now says "predicted" itself); the
  measured shares are empirical; the integrand pair is one element of ℝ ⊕₂ L²(ν), so Z, U_∥,
  U_⊥ and mixtures are instances. Broader: any ν, profile, parameters and grid, the
  continuous-mark benchmark at β₁ ∈ {0.3, 1, 2}, β₂ = 1 an instance. Changed since the earlier
  reading: "shares are each 1/2" became "equally to the forward and backward defects", and
  "β₁² : 1 as follows from Appendix D.1" became "follow the predicted ratio β₁² : 1"; same
  content. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_shares ed839d34f480cba1d36424845c43e4c9 by=claude-auditor source=B:ssec:matched@220710852cc5b46ad16f11d9914bf828d3911ef6cbe085fd1d8a08bf81250a25 -->

* `APosteriori.PaperSpec.sec9_matched_M_only` (`B:ssec:matched`). Reading at `0f005307`.
  B:ssec:matched (body.tex 1677–1678): an M perturbation contributes "only to the cumulative
  backward defect" (of the four terms of Eπ). Context: §6.1.1 (977–981): the affine benchmarks
  have M^π ≡ 0, and the M-mode uses admissible increments ε(2τ)^{−1/2}((ΔW_i^{(1)})² − τ)e₁. The
  proposition states, for any coefficients C, n, m ≥ 1, T > 0, N, an exact discrete solution Θπ
  following C with M^π = 0 a.s., and a candidate Θ with the X, Y and integrands of Θπ and any
  admissible M̂: the initial residual (against X^π₀), the terminal residual and maxᵢ E|Cˣᵢ|²
  vanish, and maxᵢ E|Cʸᵢ|² = ∑_c E|M̂_{c,N}|². Representation choices: r₀ is measured against
  X^π₀, which is ξ₀ for the exact solution; the states are equal as functions (the printed
  perturbation keeps them); the value of the remaining term is the §6.1.1 identity. Broader: any
  coefficients whose exact solution has M^π = 0; the continuous-mark benchmark is one
  (sec8_affine_M_zero). "The X perturbation contributes to all four residual terms" is a
  measurement and no clause. Changed since the earlier reading: line numbers and wording
  ("defect" for "residual"). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_M_only ed839d34f480cba14091f09cf39f1eb7 by=claude-auditor source=B:ssec:matched@220710852cc5b46ad16f11d9914bf828d3911ef6cbe085fd1d8a08bf81250a25 -->

* `APosteriori.PaperSpec.sec9_matched_predictions` (`B:ssec:matched`). Reading at `0f005307`.
  B:ssec:matched (body.tex 1682–1685): "Remark 6.1 explains the integrand ratios. Repeating …
  with β₂ = 1 …, the feedback coefficients β₁ = 0.3 and 2 give predictions 1/1.09 ≃ 0.9174 and
  1/5 = 0.2", the prediction being the population effectivity (1 + β₁²)⁻¹ of Remark 6.1 (the
  caption of Figure 3, 1708–1709, says so). The proposition, without hypotheses, states over ℝ
  1/(1 + 0.3²) = 1/1.09, |1/1.09 − 0.9174| < 0.00005 (1/1.09 = 0.917431…), 1/(1 + 2²) = 1/5 and
  1/5 = 0.2. Representation choices: "≃ 0.9174" read as the value to the four printed decimals;
  the formula (1 + β₁²)⁻¹ is taken from Remark 6.1, whose population identity is
  rem_exact_effectivity_ratio_corr of B:rem:exact-effectivity, not a clause of this claim; the
  measured ranges (1685–1686) are empirical. Changed since the earlier reading: wording ("give
  predictions" for "the predicted effectivities are") and Remark 8.1 → 6.1. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_predictions ed839d34f480cba12ce3b633c61987d5 by=claude-auditor source=B:ssec:matched@220710852cc5b46ad16f11d9914bf828d3911ef6cbe085fd1d8a08bf81250a25 -->

* `APosteriori.PaperSpec.sec8_split_forward` (`B:sec9:heldout-estimator`,
  `B:sec9:pilot-forward`, `B:sec:deepsolver`). Reading at `0f005307`. B:sec:deepsolver (body.tex
  1271–1294, clause 1287–1290): the same frozen law propagates X̂ and evaluates the forward
  coefficients, so Cˣᵢ ≡ 0; the imposed initial condition gives r₀ˣ = 0; hence
  Eπ^plug = max_{i<N} E|Cʸᵢ|² + E|r_Tʸ|². B:sec9:pilot-forward (body.tex 1820): at the frozen
  pilot law the scoring and propagation laws coincide, so Cˣᵢ ≡ 0. B:sec9:heldout-estimator
  (body.tex 1858–1859): for the forward-simulated candidates of the held-out study the forward
  residuals vanish under the frozen pilot law and Eπ^plug is the terminal residual plus the largest
  mean-square cumulative backward defect. The proposition: on the Lévy grid drivers of the
  enlarged basis with τ = T/N, for any coefficients C, law flow ϱ ∈ P₂(H)^N, terminal law ρ, ξ₀
  and Θ ∈ 𝒮_π with X₀ = ξ₀ a.s. and X_{i+1} = Xᵢ + τ b(tᵢ, Θᵢ, ϱᵢ) + Iᵢ(σ, h)(tᵢ, Θᵢ, ϱᵢ) a.s.:
  Cˣᵢ(ϱ) = 0 a.s. for every i and coordinate, and
  Eπ^plug(ξ₀, ϱ, ρ) = E|Y_N − g(X_N, ρ)|² + max_{i<N} E|Cʸᵢ(ϱ)|². Representation choices: the
  frozen pilot input ϱ^A as a fixed law flow in P₂(H)^N, the pilot statistics E[X], E[Y] being its
  statistics (the benchmark coefficients see the law only through them); the same ϱ in
  propagation and scoring; expectations over the scoring noise with ϱ fixed (Remark C.3); the same
  increment `D.incr` in the recursion and in the residual; any coefficients, broader than "in
  every study". Since the earlier reading the passages moved; the held-out paragraph no longer
  restates Theorem 4.1 or Proposition C.2. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_forward ed839d34f480cba10488c94785666d5f by=claude-auditor source=B:sec:deepsolver@299c53653199fa37860eeefb459d995243a7dc8ed888880cb584baafac1b9486 source=B:sec9:pilot-forward@381672573d74515ee0ce0a0b7a1e8b08e2fbe5ea700de66b355f5c6e4acca887 source=B:sec9:heldout-estimator@e6678d8c1af75acea37223826abbe27ce34950465f9ba30114e05713856736a4 -->

* `APosteriori.PaperSpec.app_rank_floor` (`B:app:rank-closure`, `B:app:rank-floor`). Reading at
  `0f005307`. B:app:rank-closure (appendices.tex 196-201): Assumption 2.5 supplies β₁ > 0 when
  n > m and α, β₂ > 0 when m > n; Case A is n ≥ m with β₁ > 0 (G* injective), Case B is m ≥ n
  with α, β₂ > 0 (G injective); at n = m, β₁ > 0 or α + β₁ > 0 and β₁ + β₂ > 0 give α, β₂ > 0, so
  one case applies. B:app:rank-floor (appendices.tex 203-211): at n = m the estimate runs through
  the branch with the larger available coercivity floor, and μ⋆ := β₁ (n > m), min{α, β₂} (m > n),
  max{β₁, min{α, β₂}} (n = m); positivity of μ⋆ is presupposed ("available floor", and the later
  dependence of C_abs, C_stab on μ⋆⁻¹, lines 248, 259). The proposition (current file, md5
  `f3c2232a`) states, for all naturals n, m and reals α, β₁, β₂ with α, β₁, β₂ ≥ 0, α + β₁ > 0,
  β₁ + β₂ > 0, (m < n → β₁ > 0) and (n < m → α > 0 ∧ β₂ > 0): the case split `if m < n then β₁
  else if n < m then min α β₂ else max β₁ (min α β₂)` is positive. That is exactly the presupposed
  positivity of μ⋆ under the hypotheses the rank closure names ("Assumption 2.5 then supplies
  β₁ > 0 when n > m and α, β₂ > 0 when m > n" are the hypotheses rank_lt, rank_gt, not
  conclusions). Representation choices: μ⋆ inlined as that case split (exactly the display); bare
  dimensions with G abstracted (injectivity is ass_G's and app_rank_cases'); positivity read as
  presupposed by "available floor" and by μ⋆⁻¹. Nothing printed is lost by the absence of an
  "α > 0 where min{α, β₂} is the floor" conjunct: the sentence "Case B is invoked only with α > 0"
  is no longer printed, and wherever min{α, β₂} is the floor in use (m > n, or n = m with
  min{α, β₂} ≥ β₁) its positivity gives α, β₂ > 0. Changes: during this pass the file changed from
  a version (md5 `19560f57`) that also concluded α > 0 when n < m and when n = m with
  β₁ ≤ min α β₂ to the present one; the earlier readings were of that older version. The claim
  inventory has not followed: both clause names and the B:app:rank-floor scope note still describe
  the dropped α > 0 conjuncts (see Findings). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_rank_floor ed839d34f480cba1444f9097f8f188fe by=claude-auditor source=B:app:rank-closure@3104fbbd6c79fb9decd6047baf9270a0244ff5e7f4a669feec1398c7574ebd87 source=B:app:rank-floor@aa84a6e288623db36a07001281cd6bedc20324cd752944c3e525ba8a4c3a82b2 -->

* `APosteriori.PaperSpec.app_rank_cases` (`B:app:rank-closure`). Reading at `0f005307`.
  B:app:rank-closure (appendices.tex 196-201), as above: G* injective when n > m and G when m > n
  (Assumption 2.4), β₁ > 0 when n > m and α, β₂ > 0 when m > n (Assumption 2.5), Case A / Case B
  defined, and at n = m at least one case applies. The proposition states, for m, n ≥ 1, G of rank
  min(m, n) and constants with the sign and rank conditions of Assumption 2.5: (m < n → Gᵀ
  injective) ∧ (n < m → G injective) ∧ ((m ≤ n ∧ β₁ > 0 ∧ Gᵀ injective) ∨ (n ≤ m ∧ α > 0 ∧ β₂ > 0
  ∧ G injective)). At n ≠ m the disjunction is forced to the case the passage names (the other
  disjunct's dimension condition fails); at n = m it is the printed dichotomy, with G and Gᵀ both
  injective. Representation choices: Gᵀ as `ContinuousLinearMap.adjoint (GX G)`; m, n ≥ 1
  explicit; only the constants' conditions are assumed, not the monotonicity inequalities of
  Assumption 2.5 (broader, and all the passage uses). Changes since the earlier reading: the n = m
  dichotomy, formerly by Lemma A.1, is now argued inline (lines 200-201); the proposition matches
  it unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_rank_cases ed839d34f480cba132962c021d061637 by=claude-auditor source=B:app:rank-closure@3104fbbd6c79fb9decd6047baf9270a0244ff5e7f4a669feec1398c7574ebd87 -->

* `APosteriori.PaperSpec.app_wp_homotopy` (`B:app:wp`). Reading at `0f005307`. B:app:wp
  (appendices.tex 354-563), step (i), lines 362-403: E_λ replaces (b, σ, h, f, g) by the convex
  interpolation (1 − λ)G_lin + λG_sch with G_lin = (−β₁G*Y, −β₁G*Z, −β₁G*U, β₂GX, GX); the Lipschitz
  and monotonicity hypotheses are affine in the generator, so |δG^λ| ≤ L'|·| with
  L' = max{L, β₁‖G‖, β₂‖G‖, ‖G‖}, the interior monotonicity holds with the same β₁, β₂, and the
  terminal coercivity with (1 − λ) + λα ≥ α_* := min{1, α}; "therefore Proposition 3.5 holds for
  every E_λ, uniformly in λ, with L' and α_*", the resulting threshold is τ*_stab, and each E_λ has
  at most one solution in 𝒮_π. The proposition states, under the hypotheses of Theorem 3.6
  (enlarged basis, n, m ≥ 1, T > 0, joint Borel measurability, Assumptions 2.2-2.5 for C with
  L, α, β₁, β₂, G of full rank) and Convention 3.1 for C on a grid with N ≥ 1 steps, for every
  λ ∈ [0, 1], that C_λ = (linearGenerator G β₁ β₂).interp C λ is jointly Borel, satisfies
  Assumption 2.3 with L', Assumption 2.5 with (min 1 α, β₁, β₂) — admissible constants included —
  and Convention 3.1 on that grid with (L', β₁, β₂). Representation choices: the homotopy as the
  componentwise linear combination (1 − λ)·lin + λ·C, terminal function included; the conclusions
  as the printed assumption predicates. Narrower than the passage, which a sibling clause covers in
  part: the proposition stops at the transferred hypotheses. It does not conclude Assumption 2.2 for
  E_λ (true: its origin values are λ times C's, but Proposition 3.5 needs it), nor "Proposition 3.5
  holds for every E_λ uniformly in λ" nor "each E_λ has at most one solution" at τ*_stab; the
  uniform two-solution bound and the uniqueness appear in `lem_contstep` (not in this group) only
  below its own existentially chosen threshold, and the scope note names no clause for "at most one
  solution" (see Findings). Changes since the earlier reading: line numbers only; the earlier
  verdict was "faithful". Verdict: faithful with representation choices for what it states (the
  structural transfer); the stability/uniqueness conclusions of lines 399-403 are not stated by it.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_homotopy ed839d34f480cba1875ce71299ffc4e6 by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.app_wp_scalar_riccati` (`B:app:wp`). Reading at `0f005307`. B:app:wp,
  lines 419-441: one scalar recursion per singular value σ_k ≥ 0,
  d_i = (d_{i+1} + β₂τσ_k)/(1 + β₁τσ_k d_{i+1}), d_N = σ_k; valid in every rank case, d ≡ 0 along
  σ_k = 0; backward induction keeps d_i ≥ 0 with denominator ≥ 1; and, under τ‖G‖√(β₁β₂) ≤ 1,
  sup_{i,k} d_i ≤ K_P = max{‖G‖, √(β₂/β₁)} (β₁ > 0), (1 + β₂T)‖G‖ (β₁ = 0), independent of τ, N.
  The proposition states, for β₁, β₂, σ ≥ 0, T > 0, N ≥ 1, τ = T/N and any r : Fin (N+1) → ℝ with
  r_N = σ and that recursion: r_k ≥ 0 for all k; 1 ≤ 1 + β₁τσr_{i+1}; σ = 0 → r ≡ 0; and, if
  τσ√(β₁β₂) ≤ 1, r_k ≤ max{σ, √(β₂/β₁)} when β₁ > 0 and r_k ≤ (1 + β₂T)σ when β₁ = 0.
  Representation choices: σ is a free scalar, not tied to G; the mesh condition and the bound are
  per direction, with σ in place of ‖G‖ — since σ_k ≤ ‖G‖, the printed mesh condition implies the
  per-direction one and the per-direction bound is at most K_P, so the printed statement follows
  (stronger). Changes since the earlier reading: line numbers only. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_riccati ed839d34f480cba10a4f4896ece68b28 by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.app_wp_matrix_riccati` (`B:app:wp`). Reading at `0f005307`. B:app:wp,
  lines 406-441: P_N = G, P_i = (I + β₁τP_{i+1}G*)⁻¹(P_{i+1} + β₂τG), valid in every rank case;
  I + β₁τP_{i+1}G* = V(I + β₁τD_{i+1}Σᵀ)Vᵀ has eigenvalues 1 + β₁τσ_k d_{i+1} ≥ 1, so the inverted
  block exists unconditionally; and, under τ‖G‖√(β₁β₂) ≤ 1, sup_{0≤i≤N} ‖P_i‖ ≤ K_P,
  independent of τ, N. Lines 488-503 add the τ-free factor B_i := I + β₁P_{i+1}G*, unconditionally
  invertible with eigenvalues 1 + β₁σ_k d_{i+1} ≥ 1, so ‖B_i⁻¹‖ ≤ 1 (the scope note assigns 497-503
  to this clause). The proposition states, for every n, m, every G ∈ ℝ^{m×n} (no rank condition),
  β₁, β₂ ≥ 0, T > 0 and N ≥ 1: there are matrices P_0, …, P_N with P_N = G and that recursion
  (Mathlib's total matrix inverse), with, at every step, P_{i+1}Gᵀ positive semidefinite,
  I + β₁τP_{i+1}Gᵀ positive definite with spectrum in [1, ∞), and, if τ‖G‖√(β₁β₂) ≤ 1,
  ‖P_k‖ ≤ K_P for every k, norms being Euclidean operator norms, K_P as printed. Representation
  choices: no SVD in the statement (the diagonalisation is a proof step); the recursion's inverse is
  genuine because of the positive-definiteness conjunct; every G, which is broader ("every rank
  case"). Not stated: the τ-free B_i and ‖B_i⁻¹‖ ≤ 1 (lines 499-503); they follow in one line from
  the positive semidefiniteness of P_{i+1}Gᵀ, but the proposition does not say them (see Findings).
  Changes since the earlier reading: line numbers only; the B_i lines were not attributed to this
  clause before. Verdict: faithful with representation choices for lines 406-441; lines 499-503 not
  covered.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_matrix_riccati ed839d34f480cba17253ff258baa4fe3 by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.app_wp_complete` (`B:app:wp`). Reading at `0f005307`. B:app:wp, lines
  520-523: the admissibility constraints on M (conditional mean zero, the two conditional
  orthogonalities) are kernels of continuous linear maps on the finite product of L² spaces, hence
  closed, so 𝒮_π (with the norm of lines 357-362) is complete. The proposition states, for any
  probability space and grid drivers with a complete integrand space H: (1) if square-integrable
  M_j (j ∈ ℕ), each with M_0 = 0, E[ΔM_i | ℱ_i] = 0 and ⟪I_i U, ΔM_i⟫ = 0 for every
  square-integrable ℱ_i-measurable U, converge in L² to a square-integrable M' at every coordinate
  and node, then M' has the same three properties; (2) every sequence of candidates in 𝒮_π
  (`HVecCand`: adapted square-integrable X, Y, ℱ_i-measurable integrands, admissible M) that is
  Cauchy for Dπ converges in Dπ to a candidate. Representation choices: general grid drivers and H
  (the paper's basis is the Lévy instance with H = ℝᵈ × L²(ν), where unconditional orthogonality to
  every I_i U is the printed conditional orthogonality); Dπ as the squared 𝒮_π distance, its M term
  E|δM_N|² equal to max_i E|δM_i|² for admissible M; limits modulo a.s. equality; adaptedness of
  the limit is carried by (2), not (1), which follows the passage's list of constraints. Changes
  since the earlier reading: line numbers only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_complete ed839d34f480cba1d8fad6b019e51ced by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.app_wp_full_tuple_complete` (`B:app:wp`). Reading at `0f005307`.
  B:app:wp, lines 520-523, as for `app_wp_complete`: 𝒮_π, martingale channel included, is complete
  in the stability norm. The proposition is conjunct (2) of `app_wp_complete`: for general grid
  drivers with complete H, every Dπ-Cauchy sequence of candidates converges in Dπ to a candidate of
  the same class (admissibility kept in the limit). Representation choices as for
  `app_wp_complete`. Changes since the earlier reading: line numbers only. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_full_tuple_complete ed839d34f480cba1b6342a1646cc54e5 by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.lem_contstep` (`B:app:wp`, `B:lem:contstep`). Reading at `0f005307`.
  B:lem:contstep (appendices.tex 564–572, proof 573–615): in the setting of Appendix A.3
  (Theorem 3.6: Assumptions 2.2–2.5, Convention 3.1; τ < τ_wp by 525–530), if E_{λ₀} is well
  posed in 𝒮_π for every square-integrable adapted source, then so is E_{λ₀+c}, for every
  c ∈ (0, min(c⋆, 1 − λ₀)], with c⋆ = ½(K⋆_stab L_hom)⁻¹ > 0 independent of λ₀, K⋆_stab the
  source-to-𝒮_π Lipschitz constant of Proposition 3.5 (square root of its uniform squared
  constant), L_hom as defined above it. B:app:wp (appendices.tex 354–563) supplies what the lemma
  uses: the family E_λ, the convex combination (1 − λ)𝒢_lin + λ𝒢_sch against the linear monotone
  generator 𝒢_lin = (−β₁GᵀY, −β₁GᵀZ, −β₁GᵀU, β₂GX, GX) (362–372); step (i)'s uniform constants
  L′, α_* and threshold τ*_stab (373–403); "The same difference estimate makes the
  source-to-solution map 𝓘₀ uniformly Lipschitz" (517–518); τ_wp = min{τ*_stab,
  1/(‖G‖√(β₁β₂)), 1} (525–530); ‖s‖²_src, L_lin = ‖G‖max{1, β₁, β₂} and
  L_hom = (L + L_lin)√(10 max{1, T} + 4) (532–546); (A.10) and its derivation (547–563) are proof
  steps, pinned elsewhere. The proposition: there are functions τ₀, K of (L, T, ‖G‖, c_G, α, β₁,
  β₂, rank case) such that, under the joint Borel measurability and Assumptions 2.2, 2.3, 2.4,
  2.5, with L_lin and L_hom as printed: 0 < τ₀, 0 < K, 0 < L_hom, and on every grid satisfying
  Convention 3.1 (at L, G, β₁, β₂) with T/N < τ₀, (a) for every λ ∈ [0, 1], any two solutions of
  E_λ (Clam = (1 − λ)·linearGenerator + λ·C) with sources s, s′ and a.s. equal initial data have
  Dπ ≤ K²‖s′ − s‖²_src; (b) for every λ ∈ [0, 1], if E_λ is well posed (GridWP: for every source
  and every initial datum in L²(ℱ₀) a solution exists, unique up to Dπ = 0), so is E_{λ+c} for
  every c ∈ (0, min{1/(2K L_hom), 1 − λ}]. Representation choices: K⋆_stab is fixed by the
  property it is defined by (a), uniform in λ, the λ = 0 case reading 517–518, instead of being
  named as Proposition 3.5's constant; the mesh restriction τ < τ_wp as an existential threshold
  τ₀ — equivalent, τ*_stab being itself existential and lowerable; well posedness quantifies the
  initial datum as well as the source. This last choice makes the proposition the all-data form
  [∀ξ₀ WP(λ, ξ₀)] ⇒ [∀ξ₀ WP(λ + c, ξ₀)], logically weaker than a per-datum reading of the
  printed lemma (E_λ embeds the scheme with its X₀ = ξ₀, and the proof's 𝓘_{λ₀} takes only the
  source); the all-data form is what step (ii) supplies at λ = 0 (lines 509–517 vary the datum)
  and suffices for the iteration to Theorem 3.6. Unchanged since the earlier reading (Lemma A.2
  then). Verdict: faithful with representation choices (the datum quantification is listed in
  Findings for the coordinator's decision).
  <!-- spec-review: APosteriori.PaperSpec.lem_contstep ed839d34f480cba106f91dbc419c3f40 by=claude-auditor source=B:lem:contstep@1290e246296bc15e6dc81410c411e634afe3645ae58a40e4b8b0015a3d8bd047 source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.prop_wp_exist` (`B:app:wp`). Reading at `0f005307`. B:app:wp, lines
  354-366: "We prove the existence assertion of Theorem 3.6 by the standard continuation method",
  and "three facts give well-posedness of E_1 in 𝒮_π". Theorem 3.6 (body.tex 518-523): under
  Assumptions 2.2-2.5 and Convention 3.1 there is τ₀ > 0 such that for every τ < τ₀ the Euler scheme
  (3.1)-(3.2) admits a unique solution in 𝒮_π; this clause is its existence half. The proposition
  states, on the enlarged basis (𝒢₀ independent of the driver's filtration, usual augmentation),
  for n, m ≥ 1, T > 0, jointly Borel C, Assumptions 2.2-2.5 with L, α, β₁, β₂ and G of full rank:
  there is τ₀ > 0 such that for every N ≥ 1 with T/N < τ₀ at which Convention 3.1 holds there is a
  tuple Θπ (adapted, square integrable, admissible M) that solves the scheme with the coefficients
  evaluated at the nodes along its node states and their laws (`IsScheme` ∧ `Follows C T`), with
  X₀ = ξ₀ a.s. Representation choices: τ₀ chosen after the model (the weakest reading of "there
  is"); Convention 3.1 per grid with the constants L, β₁, β₂ of the assumptions; 𝒮_π as
  coordinatewise tuples with integrands in ℝᵈ ⊕₂ L²(ν); the Kunita–Watanabe decomposition carried
  by the admissibility of M; X₀ = ξ₀ almost surely; n, m ≥ 1 and T > 0 explicit. The
  "well-posedness" of line 366 includes uniqueness, which is `thm_wp`'s and (below its threshold)
  `lem_contstep`'s. Changes since the earlier reading: the separate existence statement
  (Proposition 3.7, B:prop:wp-exist) is no longer printed; the clause now reads the existence
  assertion of
  Theorem 3.6 through B:app:wp only, and the docstring cites Theorem 3.6. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_wp_exist ed839d34f480cba10cb10b350d73fffe by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.app_wp_tau_wp` (`B:app:wp`, `B:app:wp-steps`). Reading at `0f005307`.
  B:app:wp: step (i) names τ*_stab, the threshold of Proposition 3.5 with L' and α_* = min{1, α}
  (lines 399-402); lines 525-530: "for the continuation argument, take τ < τ_wp :=
  min{τ*_stab, 1/(‖G‖√(β₁β₂)), 1}, the middle entry read as +∞ when β₁β₂ = 0". B:app:wp-steps
  (appendices.tex 616-618): iterating Lemma A.1 reaches E_1, "proving existence in Theorem 3.6 with
  τ₀ = τ_wp". The proposition states (a) a pair (τ_stab, C_stab) satisfying `TwoSourceStability`
  exists, and (b) for every such pair, under the hypotheses of Theorem 3.6, with
  τ*_stab = τ_stab(L', T, ‖G‖, c_G, min(1, α), β₁, β₂, rank) and τ_wp = min{τ*_stab, 1} if
  β₁β₂ = 0, else min{τ*_stab, 1/(‖G‖√(β₁β₂)), 1}: τ_wp > 0, and on every grid N ≥ 1 with
  T/N < τ_wp at which Convention 3.1 holds there is an exact discrete solution in 𝒮_π with
  X₀ = ξ₀ a.s. Representation choices: τ*_stab read as the threshold of the two-source form of
  Proposition 3.5 (the form the proof of Lemma A.1 uses), for every valid threshold function rather
  than the specific one the proof of Proposition 3.5 builds — stronger, since the printed one is
  valid by that proof — with (a) guarding against vacuity; "+∞" as dropping the entry;
  Convention 3.1 per grid; ‖G‖ > 0 since G has full rank; the scheme and 𝒮_π as in
  `prop_wp_exist`. The step count of B:app:wp-steps is `app_wp_finite_continuation`'s (not in this
  group). Changes since the earlier reading: line numbers; "Proposition 3.7" is now "existence in
  Theorem 3.6"; the docstring, which at an intermediate state quoted a sentence not at
  `0f005307` ("Collecting the three restrictions met so far, take τ < τ_wp ...") and "proving
  Theorem 3.6 ...", now quotes the current text of lines 525-530 and 617-618. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_tau_wp ed839d34f480cba1db6d7b731621c219 by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a source=B:app:wp-steps@9ffc210403bdedadb00526b38c9ce4fdb2aaf7d675e0a61e5d13cedbbb755d91 -->

* `APosteriori.PaperSpec.app_wp_finite_continuation` (`B:app:wp-steps`). Reading at `0f005307`.
  B:app:wp-steps (appendices.tex 616–618): "Iterating Lemma A.1 from E₀ in steps of c⋆ reaches E₁
  in ⌈1/c⋆⌉ steps" (616–617), this clause; "proving existence in Theorem 3.6 with τ₀ = τ_wp"
  (617–618) is app_wp_tau_wp. The proposition: for every c > 0 and every predicate WP on ℝ with
  WP 0 and Lemma A.1's step property (WP λ ⇒ WP(λ + c′) for λ ∈ [0, 1] and
  c′ ∈ (0, min{c, 1 − λ}]): WP 1; WP(min{1, ic}) for every i ≤ ⌈1/c⌉; every increment
  min{1, (i + 1)c} − min{1, ic}, i < ⌈1/c⌉, lies in (0, c]; and min{1, ⌈1/c⌉c} = 1.
  Representation choices: the count is stated for an abstract predicate and step, the printed
  instance being WP = well posedness of E_λ (GridWP) and c = c⋆, with the step from lem_contstep;
  "steps of c⋆" as λᵢ = min{1, ic⋆}, the last step possibly shorter, as Lemma A.1's range
  (0, min{c⋆, 1 − λ₀}] allows. Unchanged since the earlier reading (Lemma A.2 then). Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_finite_continuation ed839d34f480cba1eb70df0815c207ec by=claude-auditor source=B:app:wp-steps@9ffc210403bdedadb00526b38c9ce4fdb2aaf7d675e0a61e5d13cedbbb755d91 -->

* `APosteriori.PaperSpec.app_inventory_pairing` (`B:app:inv-admiss`). Reading at `0f005307`.
  B:app:inv-admiss (appendices.tex 968–992): with G = 1, law-consistent inputs (x̄ = E[δX],
  ȳ = E[δY]) and δσ = δh = 0, δb = −κδX − āx̄ − δY/R and −δf = κδY + āȳ − Q(δX − x̄) − Q̄x̄; the κ-
  and ā-cross terms cancel (977–983) and E[⟨δb, δY⟩ + ⟨−δf, δX⟩] = −Q E|δX − x̄|² − R⁻¹E|δY − ȳ|²
  − Q̄x̄² − R⁻¹ȳ² (985–989), negative with no cross term (991–992). The proposition: on every
  probability space, for x, y ∈ L² with means m_x, m_y and all real κ, ā, R, Q, Q̄,
  E[(−κx − ām_x − y/R)y + (κy + ām_y − Q(x − m_x) − Q̄m_x)x]
  = −Q E(x − m_x)² − R⁻¹E(y − m_y)² − Q̄m_x² − R⁻¹m_y². With x = δX, y = δY this is the printed
  display; its right side is free of κ and ā for all values, which is both cancellations; its
  negativity under cost positivity is immediate. I checked the algebra. Representation choices:
  scalar; x, y any L² variables (every pair is a law-consistent difference). Since the earlier
  reading only line numbers moved. Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_pairing ed839d34f480cba153320cf01165ca13 by=claude-auditor source=B:app:inv-admiss@22e64c1b2e8c88b4d040a9f7a72394e67e8689e4660678a7b7db3e78418d1b90 -->

* `APosteriori.PaperSpec.app_inventory_without_adjoint` (`B:app:inv-admiss`). Reading at
  `0f005307`. B:app:inv-admiss (appendices.tex 1000–1001): the mean-field adjoint term cancels the
  cross term of the forward crowding coefficient; without it an additional restriction on ā would
  be required. The proposition: for n = d = 1, every filtered probability space and σ-finite ν,
  T, R, Q̄ > 0 with ā² ≥ 4Q̄/R and any κ, Q, Q_T, Q̄_T, σ₀, h₀, no (α, β₁, β₂) gives Assumption 2.5
  with G = 1 for `inventoryCoeffsNoAdjoint` (the driver without −ā m_Y). At deterministic inputs
  δX = a, δY = b the pairing is −(Q̄a² + āab + b²/R), which is ≥ 0 at some (a, b) ≠ 0 once
  ā² ≥ 4Q̄/R, against admissible constants. Representation choices: G = 1 as in D.2 (for scalar
  G = g ≠ 0 the case g > 0 rescales and g < 0 fails outright); "would be required" read as failure
  throughout a region of ā under cost positivity, stronger than the printed necessity; the
  restriction itself is not printed and not identified. Since the earlier reading only line
  numbers moved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_without_adjoint ed839d34f480cba146d481453f40eb5f by=claude-auditor source=B:app:inv-admiss@22e64c1b2e8c88b4d040a9f7a72394e67e8689e4660678a7b7db3e78418d1b90 -->

* `APosteriori.PaperSpec.app_inventory_reported_constants` (`B:app:inv-admiss`). Reading at
  `0f005307`. B:app:inv-admiss (appendices.tex 995–997 and 1003–1004): β₁ = 0 is admissible when
  n = m because the reliability estimate uses the G-injective case of Appendix A.1, whose floor
  min(α, β₂) is independent of β₁; the canonical parameters give β₂ = min{1.0, 0.8} = 0.8 and
  α = min{0.9, 0.7} = 0.7. The proposition: min(1, 4/5) = 4/5, min(9/10, 7/10) = 7/10,
  min(7/10, 4/5) = 7/10, and G = 1 on ℝ¹ is injective. Representation choices: the decimals as
  exact rationals; the canonical parameters are printed only through these minima, so the tie to
  the model (β₂ = min{Q, Q̄}, α = min(Q_T, Q̄_T)) is `app_inventory_admissible`; the G-injective
  branch rendered as injectivity of G = 1; the floor value 0.7 implied, not printed; that the floor
  of the G-injective case does not involve β₁ is a statement about the proof of Proposition 3.5,
  carried by the rank-floor claims, not here. Since the earlier reading only line numbers moved.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_reported_constants ed839d34f480cba1e8fe76fadd5ce22c by=claude-auditor source=B:app:inv-admiss@22e64c1b2e8c88b4d040a9f7a72394e67e8689e4660678a7b7db3e78418d1b90 -->

* `APosteriori.PaperSpec.def_Dpi_norm` (`B:sec3:Dpi-norm`). Reading at `0f005307`.
  B:sec3:Dpi-norm (body.tex 562–563, §3.3 after Definition 3.7): Dπ of (1.2) equals
  ‖Θ̂ − Θπ‖²_{𝒮_π}, the 𝒮_π norm (441–442) having maxᵢ E|Mᵢ|² where (1.2) has E|M_N|², equal for
  M ∈ ℳ_π by martingality (444). The proposition: on the enlarged basis, for every N ≥ 1 with
  T/N > 0 and all Θ, Θ' ∈ 𝒮_π, Dπ(Θ, Θ') = max_k Σ_a E|δX_{a,k}|² + max_k Σ_c E|δY_{c,k}|² +
  Σᵢ T/N (Σ_c E|δZ_{c·,i}|² + Σ_c E‖δU_{c,i}‖²_{L²(ν)}) + max_k Σ_c E|δM_{c,k}|², maxima over the
  nodes 0, …, N. Representation choices: the 𝒮_π norm of the difference is written out, not a
  separate norm object; the integrand pair split into its Brownian (.fst) and jump (.snd) parts.
  Broader than printed: any two elements of 𝒮_π, the printed identity being the instance Θ' = Θπ.
  Change since the earlier reading: the claim is now B:sec3:Dpi-norm (it was Definition 3.10 at
  7bff188a); the content is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.def_Dpi_norm ed839d34f480cba157190a4c79071c36 by=claude-auditor source=B:sec3:Dpi-norm@a486031c85590b72f9ec2a6f0e07c8f274f42fbff306693e3580ac464914ac18 -->

* `APosteriori.PaperSpec.sec5_omega_holder_rate` (`B:sec5:omega-rate`). Reading at `0f005307`.
  B:sec5:omega-rate (body.tex 804–807): the norms in (5.3) are Euclidean for b, f, Frobenius for σ
  and L²(ν; ℝⁿ) for h (804–805, realised by the value types of Coeffs in timeModulus);
  "Growth-weighted Hölder continuity in time with exponent 𝔞 > 0 gives ω(τ) = O(τ^𝔞)" (805–806),
  this clause; time independence (806–807) is rem_omega_independent. The paper does not define
  "growth-weighted Hölder continuity"; read against (5.3) it is ‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤
  K|t − s|^𝔞(1 + |θ| + W₂(μ, δ₀)). The proposition: for every σ-finite ν, n, m, d, T, a > 0,
  K_b, K_σ, K_h, K_f ≥ 0 and coefficients C with each ψ ∈ {b, σ, h, f} growth-weighted a-Hölder
  on [0, T] with its own constant (GrowthHolder: ‖ψ(t, θ, μ) − ψ(s, θ, μ)‖ ≤
  K_ψ|t − s|^a(1 + |θ|_H + W₂(μ, δ₀)) for s, t ∈ [0, T] and all θ, μ), there is K with
  ω(τ) ≤ Kτ^a for all τ > 0 near 0. Representation choices: that reading of the undefined notion,
  with the growth weight of (5.3) and each coefficient's own norm; one exponent, separate
  constants (the more general hypothesis); nonnegative constants (no loss: a bound with K_ψ < 0
  gives one with K_ψ = 0); O(τ^a) as an eventual bound in 𝓝[>]0. New at this revision (it
  replaces rem_omega_holder, whose explicit constant max_ψ K_ψ and half-order rate are no longer
  printed). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec5_omega_holder_rate ed839d34f480cba17261946b723bedf2 by=claude-auditor source=B:sec5:omega-rate@492508c41a75ef09f7b26e62c47a752a7af4dea1241849e4acf61a256644f1a4 -->

* `MVFBSDEJ.PaperSpec.ass_G` (`B:ass:G`, `B:app:rank-closure`, `B:tab:rankgeom`). Reading at
  `0f005307`. B:ass:G (body.tex 267-281, Assumption 2.4): a fixed G ∈ ℝ^{m×n} of full rank with
  Euclidean adjoint G*; with ‖G‖ the operator norm, |Gv| ≤ ‖G‖|v| and |G*v| ≤ ‖G‖|v|; its smallest
  singular value s_min(G) > 0, c_G := s_min(G)⁻²; "Then" |x|² ≤ c_G|Gx|² (m ≥ n),
  |y|² ≤ c_G|G*y|² (n ≥ m), and, when G* is injective, |Z|²_F ≤ c_G|G*Z|²_F and
  ‖U‖²_{L²(ν)} ≤ c_G‖G*U‖²_{L²(ν)}. The full rank is the assumption (the hypothesis
  `G.rank = min m n` of every statement using it); the displayed bounds are the claim.
  B:app:rank-closure (appendices.tex 196-201) uses it for "G* is injective when n > m and G is
  injective when m > n": each is the matching vector bound (G*y = 0 forces |y|² ≤ 0). B:tab:rankgeom
  (body.tex 1539-1541, Table 4 caption): kernel perturbations need m ≠ n; at m = n both ker G and
  ker G* are trivial, which is the two vector bounds together. The proposition states, for every
  m, n ≥ 1 and G : Matrix (Fin m) (Fin n) ℝ of rank min(m, n): 0 < sMin G; ‖Gv‖ ≤ ‖G‖‖v‖ and
  ‖Gᵀv‖ ≤ ‖G‖‖v‖ with ‖G‖ the operator norm of `GX G`; n ≤ m → |x|² ≤ (sMin G²)⁻¹|Gx|²;
  m ≤ n → |y|² ≤ (sMin G²)⁻¹|Gᵀy|²; and, if Gᵀ is injective, for every d and Z ∈ ℝ^{m×d}
  (Frobenius norm as the Euclidean norm on Fin m × Fin d) |Z|² ≤ c_G|GᵀZ|², and for every measure ν
  on any measurable space and U ∈ L²(ν; ℝᵐ), ‖U‖² ≤ c_G‖GᵀU‖² (Gᵀ acting mark by mark).
  Representation choices: full rank as rank = min(m, n); s_min as the square root of the least
  eigenvalue of GᵀG (n ≤ m) or GGᵀ (m < n), i.e. the smallest of the min(m, n) singular values;
  m, n ≥ 1 explicit; d and ν arbitrary (no σ-finiteness), which is broader; injectivity and trivial
  kernels are one-line consequences of the stated bounds, not stated as such. Not covered here: the
  caption's other half, that kernel directions exist in the two cases m ≠ n (rank–nullity), which
  the scope note delegates to the clauses of B:ssec:rank (not read in this group). Changes since the
  earlier reading: line numbers only (rank closure now 196-201, caption 1539-1541); the earlier
  verdict was "faithful". Verdict: faithful with representation choices.
  (B:app:rank-closure no longer holds this clause; the marker records the other two readings.)
  <!-- spec-review: MVFBSDEJ.PaperSpec.ass_G ed839d34f480cba1be3399b151b019fa by=claude-auditor source=B:ass:G@fdd3fe11597097350f864c921145411be460c2a036e7dbeeac1e25e83bf8812d source=B:tab:rankgeom@6dd5e6b730f1165b5603f3187542349f3d7b0e35e2811d7ba383d330fcfa47dc -->

* `APosteriori.PaperSpec.app_wp_linear_base_stab` (`B:app:wp`). Reading at `0f005307`. B:app:wp
  (appendices.tex 354–563; this clause reads step (ii), lines 405–518, with step (i), lines
  368–403, for its constants): the existence half of Theorem 3.6 is proved under that theorem's
  hypotheses (Assumptions 2.2–2.5, Convention 3.1; line 354). The linear endpoint E₀, the scheme of
  the generator (−β₁G*y, −β₁G*z, −β₁G*u, β₂Gx, Gx), "is well-posed with an arbitrary
  square-integrable adapted source (χᵢ, γᵢ, ηᵢ, φᵢ, ζ)" (455–457); the Riccati resolvents and the
  backward recursion for pᵢ give square-integrable adapted pᵢ, Zᵢ, Uᵢ and admissible Mᵢ for every
  such source, completing a tuple Θ ∈ 𝒮π (505–508). No mesh restriction is placed on these
  sentences (the inverted blocks exist "unconditionally", 433 and 500–503). Then, for τ < τ*_stab,
  Proposition 3.5 applied to the zero solution and Θ "with the uniform constants from step (i)"
  (L′ = max{L, β₁‖G‖, β₂‖G‖, ‖G‖} and α_* = min{1, α}, lines 380–402) gives
  ‖Θ‖²_𝒮π ≤ C(E|ξ₀|² + E|ζ|² + 𝒫) with C independent of τ and N (509–517). The proposition is a
  conjunction. (1) Some pair of functions (τ_stab, C_stab) of (L, T, ‖G‖, c_G, α, β₁, β₂, rank
  case) satisfies `TwoSourceStability`, Proposition 3.5 for two tuples with sources. (2) For every
  such pair, under the §2.2 joint Borel measurability, Assumption 2.2, Assumption 2.3 with L, full
  rank of G and Assumption 2.5 with (α, β₁, β₂) on the scheme coefficients C, with n, m ≥ 1, T > 0,
  and on every grid τ = T/N, N ≥ 1: (a) the scheme of the linear generator has, for every adapted
  L² source s and every ℱ₀-measurable L² initial datum, a solution with that initial value, unique
  up to Dπ = 0 (`GridWP`), with no mesh condition; (b) if Convention 3.1 holds for C with
  (G, L, β₁, β₂) on that grid and T/N < τ*_stab := τ_stab(L′, T, ‖G‖, c_G, min(1, α), β₁, β₂,
  rank), every solution Θ with source s satisfies maxₖ E|Xₖ|² + maxₖ E|Yₖ|² + Σᵢ τ(E|Zᵢ|²_F +
  E‖Uᵢ‖²) + E|M_N|² ≤ K(E|X₀|² + E|ζ|² + 𝒫(s)), with K := C_stab at the same arguments.
  Representation choices: "the resulting threshold" τ*_stab and the constant C are read as any pair
  valid for Proposition 3.5 in the two-source form in which the proof of Lemma A.1 uses the same
  τ*_stab (lines 576–578), evaluated at (L′, α_*); the base-case application itself (zero solution
  against Θ) needs only the printed one-source form, so a pair valid only for that form is not
  covered, which is consistent with the paper's single τ*_stab serving Lemma A.1 as well. Conjunct
  (1) asserts that two-source Proposition 3.5 so that (2) is not vacuous; it is printed in
  Proposition 3.5 and the proof of Lemma A.1, not in this passage. The source is `HVecPert`: χ, the
  H-valued forward-integrand defect (the row of γ, the coordinate of η), φ, ζ, with 𝒫(s) = Σᵢ τ
  E(|χᵢ|² + |γᵢ|²_F + ‖ηᵢ‖² + |φᵢ|²) and E|ζ|² = `s.pζ`; Zᵢ is the H-valued pair (row of Z,
  coordinate of U), so the integrand term is E|Zᵢ|²_F + E‖Uᵢ‖². Well-posedness is existence and
  uniqueness modulo Dπ = 0, which is a.s. agreement of every component (M through its martingale
  property). Solutions range over `HVecTuple` (adapted, L², admissible M), i.e. 𝒮π. Convention 3.1
  is imposed on the scheme coefficients C, not on the linear generator, and only for the bound:
  Theorem 3.6's hypothesis, read in context. Broader than the passage, plainly: (a) quantifies
  every ℱ₀-measurable L² initial datum, not only the model's ξ₀; and it asserts uniqueness on every
  grid, which is the literal reading of the unqualified "E₀ is well-posed" (455). The only
  uniqueness argument the passage prints is step (i)'s "at most one solution", below τ*_stab
  (402–403). Uniqueness on every grid follows from the channel matching of lines 457–499 applied to
  an arbitrary solution (Yᵢ − PᵢXᵢ obeys the offset recursion), which the passage does not spell
  out. The positivity of τ*_stab is not part of this proposition. `TwoSourceStability` yields it at
  data meeting the assumptions with (L′, α_*), which the linear generator does by
  `app_wp_homotopy` at λ = 0, and `app_wp_tau_wp`'s τ_wp > 0 implies it. "The same difference
  estimate makes the source-to-solution map 𝓘₀ uniformly Lipschitz" (517–518) is not stated here;
  it follows from (b) by linearity of E₀. Witness: `sec4_hypotheses` exhibits, at the §6.1.1
  linear benchmark (n = m = d = 1, G = 1, ν = δ₀, T = 1, Gaussian ξ₀), the §2.2 measurability,
  Assumptions 2.2–2.5 and Convention 3.1 on every grid with N ≥ N₀, i.e. every model hypothesis of
  (2) at an instance the manuscript intends. It does not exhibit T/N < τ*_stab, which holds for
  large N once τ*_stab > 0. What changed: the earlier `app_wp_linear_base` (rereads.md 750) had a
  constant K(‖G‖, β₁, β₂, T) under τ ≤ 1 and τ‖G‖√(β₁β₂) ≤ 1 for every coupling matrix. The
  manuscript now derives the bound from Proposition 3.5 below τ*_stab with step (i)'s constants,
  and this declaration follows it: existence and uniqueness on every grid, and the bound below
  τ*_stab with C_stab(L′, …, α_*, …). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_linear_base_stab ed839d34f480cba180e42475fa25beea by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.app_wp_scalar_map_printed` (`B:app:wp`, refuted clause). Reading at
  `0f005307`. B:app:wp (appendices.tex 435–447): under the mesh condition τ‖G‖√(β₁β₂) ≤ 1,
  sup‖Pᵢ‖ = sup d ≤ K_P, with K_P = max{‖G‖, √(β₂/β₁)} for β₁ > 0 and K_P = (1 + β₂T)‖G‖ for
  β₁ = 0. Then: "The scalar iteration x ↦ (x + β₂τσ_k)/(1 + β₁τσ_k x) is increasing on [0, ∞)
  precisely when β₁β₂τ²σ_k² ≤ 1. Under that condition it also leaves [0, K_P] invariant, the map
  lying below the identity above its fixed point √(β₂/β₁) ≤ K_P; backward induction from
  d_N = σ_k ≤ K_P gives the bound." In force: β₁, β₂ ≥ 0 with β₁ + β₂ > 0 (Assumption 2.5), σ_k a
  singular value of G, τ = T/N. The proposition states, for all β₁, β₂ ≥ 0, 0 ≤ σ ≤ g (g standing
  for ‖G‖), T > 0, N ≥ 1 and τ = T/N, (monotone on [0, ∞) ⇔ β₁β₂τ²σ² ≤ 1) ∧ (τg√(β₁β₂) ≤ 1 →
  β₁β₂τ²σ² ≤ 1 → the map sends [0, K_P] into [0, K_P]), K_P by the printed two-case formula in g.
  Representation choices: "increasing" is read as monotone (non-decreasing). This is the charitable
  reading, since at β₁β₂τ²σ² = 1 with σ > 0 the map is constant and a strict reading would make
  "precisely when" false. "Leaves invariant" is read as maps-into. The mesh condition is added as a
  further hypothesis, which only weakens the printed claim. g is any real ≥ σ; the refuting instance
  σ = g = 1 is G = (1). Fairness: the sentence carries no case restriction, K_P was defined just
  before with its β₁ = 0 branch, and the closing clause offers the invariance as the argument for
  "the bound", that is, for both branches of the display. At β₁ = 0, where Assumption 2.5 forces
  β₂ > 0, the map is x ↦ x + β₂τσ, which sends K_P to K_P + β₂τσ > K_P whenever σ > 0, on every
  grid. Read as printed, the sentence is false, and the proposition is not a strawman. A reasonable
  alternative reading exists. The fixed point √(β₂/β₁) that the sentence invokes exists only for
  β₁ > 0, so a reader may restrict the invariance sentence to β₁ > 0 (with the trivial
  β₁ = β₂ = 0). Under that reading the sentence is true, and it is the correction
  `app_wp_scalar_map` at K = K_P; the β₁ = 0 branch of the displayed bound is then left without
  an argument (it holds by summation, `app_wp_scalar_riccati`). Whichever reading a reader takes,
  one of the two clauses states it. Refutation: `not_app_wp_scalar_map_printed` instantiates β₁ = 0,
  β₂ = σ = g = T = 1, N = 1 (the map x ↦ x + 1 sends K_P = 2 to 3), parameters of n = m = 1,
  G = (1), α > 0 that Assumptions 2.4–2.5 admit; the failure does not depend on N = 1. Witness: none
  (refuted clause). What changed: the earlier reading of `app_wp_scalar_map` (B.md 2289) took the
  restricted reading ("the printed invariance of [0, K_P] cannot be meant there") and recorded the
  declaration as faithful; the β₁ = 0 branch is now stated as printed and refuted. Verdict: faithful
  with representation choices (a fair, charitable reading of the printed sentence; the refutation
  is not of a strawman).
  <!-- retired spec-review: APosteriori.PaperSpec.app_wp_scalar_map_printed ed839d34f480cba17448cd962e3d2a8d by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.app_wp_scalar_map` (`B:app:wp`, correction clause). Reading at
  `0f005307`. B:app:wp (appendices.tex 435–447): the sentence it corrects, quoted in the entry
  above; the printed justification is monotonicity, "the map lying below the identity above its
  fixed point √(β₂/β₁) ≤ K_P", and backward induction. The proposition states, for all
  β₁, β₂, σ ≥ 0 and τ > 0, (monotone on [0, ∞) ⇔ β₁β₂τ²σ² ≤ 1) ∧ for every K ≥ 0, if
  β₁β₂τ²σ² ≤ 1 and β₂ ≤ β₁K², the map sends [0, K] into itself. Intent: for β₁ > 0, β₂ ≤ β₁K² is
  K ≥ √(β₂/β₁), "above its fixed point". K_P = max{‖G‖, √(β₂/β₁)} is such a K, so the printed
  invariance of [0, K_P] is the instance K = K_P. For β₁ = β₂ = 0 every K qualifies (the identity
  map). For β₁ = 0 < β₂ none does, so the second conjunct is vacuous there, matching the
  refutation; the β₁ = 0 branch of the bound is left to `app_wp_scalar_riccati` (by summation), an
  argument the manuscript does not print. Strength: the printed argument (the map is monotone and
  nonnegative on [0, ∞), and f(K) ≤ K because the map lies below the identity above the fixed
  point) gives invariance of [0, K] for every K at or above the fixed point, and nothing more.
  Since f(K) ≤ K ⇔ (σ = 0 or β₂ ≤ β₁K²), the hypothesis is the argument's own and is sharp for
  σ > 0, so the correction is no stronger than what the manuscript argues. Generality: τ is any
  positive real (not only T/N), σ any nonnegative real (not tied to G), and K any admissible bound.
  The printed claim is the instance τ = T/N, σ = σ_k, K = K_P with β₁ > 0. The printed mesh
  condition τ‖G‖√(β₁β₂) ≤ 1 is not needed: it implies β₁β₂τ²σ_k² ≤ 1 because σ_k ≤ ‖G‖.
  "Increasing" is read as monotone, as in the printed clause. Witness:
  `app_wp_scalar_map_hypotheses` is `(0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1/10`, the sign hypotheses at
  β₁ = β₂ = σ = 1, τ = 1/10, an intended β₁ > 0 instance. It does not exhibit the antecedents of the
  invariance conjunct (1/100 ≤ 1, and K = 1 with 1 ≤ 1·1²), which hold there. What changed: the
  Lean term is the one earlier read as faithful against the printed sentence (B.md 2289). It is now
  named as the correction beside the refuted printed clause: the earlier reading's "cannot be meant
  there" is replaced by an explicit refutation. Verdict: faithful with representation choices (a
  correction true to the intent and no stronger than the printed argument).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_map ed839d34f480cba1a02f4417108ce698 by=claude-auditor source=B:app:wp@9f7bb82e00f375bf44ef23ae57fc96d397fbe3b25c0a464b7683b57829dc433a -->

* `APosteriori.PaperSpec.prop_lawbridge` (`B:prop:lawbridge`). Reading at `0f005307`.
  B:prop:lawbridge (appendices.tex 801–822): under Assumption C.1 (lines 790–799: for every
  t ∈ [0, T], θ ∈ H and μ, ϱ ∈ P₂(H), ‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μ W₂(μ, ϱ) for
  ψ ∈ {b, σ, h, f} in the norms of Assumption 2.3, and the analogous bound for g), for a candidate
  Θ̂ ∈ 𝒮π and any law flow ϱ = (ϱᵢ)_{i<N} ⊂ P₂(H), ϱ_N ∈ P₂(ℝⁿ), with Eπ^plug(ϱ) the estimator (3.8)
  with μ̂ᵢ replaced by ϱᵢ in every interior coefficient evaluation and Law(X̂_N) by ϱ_N, and
  𝒲(ϱ) = max{maxᵢ W₂(μ̂ᵢ, ϱᵢ), W₂(Law X̂_N, ϱ_N)}: with a universal C,
  |√Eπ^plug(ϱ) − √Eπ| ≤ C L_μ(1 + T)𝒲(ϱ), and consequently Eπ ≤ 2Eπ^plug(ϱ) +
  C L_μ²(1 + T)²𝒲(ϱ)² and Eπ^plug(ϱ) ≤ 2Eπ + C L_μ²(1 + T)²𝒲(ϱ)². Eπ is "defined for any candidate
  tuple" (body.tex 532–534) with the coefficients at the candidate's own laws (3.8, body.tex
  541–552). The proposition states that there is K > 0, chosen before the basis, the dimensions,
  the coefficients, the grid, the candidate and the flow, such that over the enlarged filtration of
  a Lévy driver, for coefficients C with the §2.2 joint Borel measurability and Assumption C.1 with
  L_μ, on every grid τ = T/N > 0, for every candidate Θ ∈ 𝒮π (`HVecCand`) along which b, (σ, h) and
  f at (tᵢ, Θᵢ, Law Θᵢ) (i < N, every coordinate) and g(X_N, Law X_N) are square integrable, and
  for every ξ₀ : Ω → ℝⁿ, ϱ : Fin N → P₂(H) and ρ ∈ P₂(ℝⁿ), the three displays hold with C = K and
  𝒲(ϱ) = `Θ.lawGap ϱ ρ`. Representation choices: one K serves the three displays, which is
  equivalent to separate universal constants (K = max(C₁, 2C₁²) covers a square-root constant C₁).
  K is universal, independent even of n, m, d and ν. Eπ, Eπ^plug and 𝒲 are `Epi`, `EpiPlug` and
  `lawGap` (coordinate sums; W₂ for the Hilbert norm on P₂(H) and the Euclidean norm on P₂(ℝⁿ);
  `EpiPlug` changes only the law arguments, at the same times and states). The presupposed
  finiteness of Eπ, which the printed square roots need, is imposed as the square integrability of
  the coefficient evaluations along the candidate. For Θ̂ ∈ 𝒮π this is equivalent to the
  finiteness of the four blocks of (3.8): each residual increment is b̂ᵢτ + Iᵢ(σ̂ᵢ, ĥᵢ) or f̂ᵢτ
  plus L² terms, and r_T is L² iff g(X̂_N, Law X̂_N) is. The joint Borel measurability (§2.2,
  body.tex 175) is the standing measurability that makes the evaluations measurable. ξ₀ is any map
  (the r₀ block is the same in both functionals), and L_μ is any real. Broader only in hypotheses:
  Assumptions 2.2–2.5 and Convention 3.1 are not assumed, and under the standing framework with the
  node conditions the L² hypotheses hold (the witness derives them from the node Lipschitz bound).
  The proposition is not narrower: when Eπ = ∞, the printed square-root bound has no meaning. The
  proof (823–842) is not pinned. Witness: `prop_lawbridge_hypotheses` exhibits, at the §6.1.1 linear
  benchmark (`sec4_hypotheses`' instance), the §2.2 measurability, Assumption C.1 with
  L_μ = max(|ā| + |c̄|‖G‖, |Ḡ|‖G‖), and on every grid with N ≥ N₀ the L² evaluations b, (σ, h), f
  and g along every candidate. That is every hypothesis, at an instance the manuscript intends
  ("Every benchmark coefficient … satisfies this bound", 797–798). What changed: the earlier
  reading (B.md 3407, rereads.md 2641) had the interior Lipschitz bound at the nodes and the
  terminal Lipschitz bound as hypotheses. These are now replaced by the weaker L² evaluations. The
  held-out paragraph (body.tex 1858–1861) no longer cites Proposition C.2, and the dropped "no
  quadratic bound" sentence took `prop_lawbridge_no_quadratic` out of the claim. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_lawbridge ed839d34f480cba16d445431fe34857d by=claude-auditor source=B:prop:lawbridge@7127158909dcca594ab122de5e19dda4b0326a91e1d0e2806cfe174715a3c12f -->

* `APosteriori.PaperSpec.rem_direct_benchmark_mono` (`B:rem:direct-benchmark-mono`). Reading at
  `0f005307`. B:rem:direct-benchmark-mono (appendices.tex 1009-1053, Remark D.1; it reads the
  linear benchmark of §6.1.1, body.tex 929-943, b = ā G⁺G 𝔼X − β₁Gᵀ Y, σ = σ₀ − β₁Gᵀ Z,
  h(e) = h₀ − β₁Gᵀ U(e), f = β₂GX + c̄G𝔼X, g = GX + ḠG𝔼X, in the β₁ > 0 branch of body.tex
  945-946, with G of full rank and c_G = s_min(G)⁻² from Assumption 2.4): with a = |G𝔼δX| and
  y = |Gᵀ𝔼δY|, |G⁺G𝔼δX| ≤ √c_G·a bounds the mean-field cross term by ā√c_G·a·y (1010-1013);
  M = [[β₂ + c̄, −ā√c_G/2], [−ā√c_G/2, β₁]]; with positive diagonal entries M is positive definite
  exactly when (β₂ + c̄)β₁ > ā²c_G/4 (1018-1019); writing λ_min = λ_min(M) > 0, the interior
  pairing is at most −β₂(E|GδX|² − a²) − β₁(E|GᵀδY|² − y² + E|GᵀδZ|²_F + E‖GᵀδU‖²) −
  (a, y)M(a, y)ᵀ, so Assumption 2.5 holds with β̂₁ = min{β₁, λ_min}, β̂₂ = min{β₂, λ_min}, α = 1,
  the terminal pairing being E|GδX_T|² + Ḡ|G𝔼δX_T|² (1020-1035). Lines 1037-1046 (Assumptions
  2.3 and C.1, Convention 3.1, ω ≡ 0) are `rem_joint_admiss`, read below; "which holds for every
  reported setting" (1019), the floors (1048-1050) and the rank cases (1051) are the other clauses
  of this claim; line 1052 points to Remark D.2. The proposition is a conjunction. (i) For all
  n, m, every G ∈ ℝ^{m×n} and all real ā, c̄, β₁, β₂ with β₁ > 0 and β₂ + c̄ > 0, the 2×2
  matrix with the printed entries (c_G written (s_min(G)²)⁻¹, √ the real square root) is
  `Matrix.PosDef` iff ā²c_G/4 < (β₂ + c̄)β₁. (ii) Over every filtered probability space, every
  σ-finite ν on a countably generated E, all n, m ≥ 1, d and T > 0, every G with
  rank G = min(m, n), all real ā, c̄, Ḡ, β₁, β₂ and all σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ): if β₁ > 0,
  β₂ ≥ 0, β₂ > 0 when n < m, Ḡ ≥ 0 and ā²c_G/4 < (β₂ + c̄)β₁, then λ_min > 0 (λ_min the closed
  form ((p + r) − √((p − r)² + 4q²))/2 of the smaller eigenvalue of M) and `benchCoeffs` satisfies
  Assumption 2.5 (terminal inequality for all F_T-measurable square-integrable X_T, X'_T, interior
  inequality for a.e. t ∈ [0, T] on 𝒟_t with the pairing integrable, admissible constants) with
  G, α = 1, min(β₁, λ_min), min(β₂, λ_min). Representation choices: (i) is stated at every G; at
  a rank-deficient G, c_G takes Lean's junk value 0⁻¹ = 0, which no printed use reaches. The
  benchmark is read over arbitrary T, ν, σ₀, h₀, n, m, d and real ā, c̄, not only the reported
  T = 1, single mark, σ₀ = h₀ = 0.5 or σ₀ = 0, and couplings 0.2 or 0.15; the printed settings are
  instances. The hypotheses Ḡ ≥ 0, β₂ ≥ 0 and β₂ > 0 when n < m are not printed. They are needed
  for the printed conclusion: for Ḡ < 0 the terminal pairing at a deterministic δX_T is
  (1 + Ḡ)|GδX_T|² and α = 1 fails, and β̂₂ must be admissible in Assumption 2.5. They hold at
  every reported setting (Ḡ = 0.2 or 0.15, β₂ ∈ {1, 2, 0.3}). The printed cross-term bound
  ā√c_G·a·y needs |ā| when ā < 0, but the spectrum of M depends on ā² only, so (ii) is right for
  every real ā. Neither the intermediate interior bound (1020-1028) nor the terminal-pairing
  identity (1035) is stated; (ii) states their conclusion. The witness
  `rem_direct_benchmark_mono_hypotheses` states that G = 1 has full rank, β₁ = 1 > 0,
  β₂ + c̄ = 6/5 > 0 and (1/5)²·c_G/4 < 6/5. This is the base scalar setting (β₁ = β₂ = 1,
  ā = c̄ = 0.2), which meets every hypothesis of (i). It does not state n, m, T > 0, β₂ ≥ 0, Ḡ ≥ 0
  or the n < m clause of (ii), which hold trivially there (Ḡ = 1/5, T = 1). Changed since the
  reading at 7bff188a (then Remark D.2): the hypothesis c̄ ≥ 0 is gone, now that the passage no
  longer prints the signs of the backward and terminal mean contributions; (ii) gives the
  β̂ᵢ = min{βᵢ, λ_min} that the remark now prints. Verdict: faithful with representation choices
  (broader than the printed instance in its data).
  <!-- spec-review: APosteriori.PaperSpec.rem_direct_benchmark_mono ed839d34f480cba18bf8ddb1597235fa by=claude-auditor source=B:rem:direct-benchmark-mono@7c9c3c0b490da0f10d97891ed0afc875209fa9446ca82866d8d733ca52c464de -->

* `APosteriori.PaperSpec.rem_joint_admiss` (`B:conv:nodewise`, `B:ass:offdiag`,
  `B:rem:direct-benchmark-mono`, `B:subsec:benchmark-protocol`, `B:sec9:omega-zero`,
  `B:macros:apocert`). Reading at `0f005307`. The proposition: over every filtered probability
  space, every σ-finite ν on a countably generated E, all n, m ≥ 1, d and T > 0, every G of full
  rank, all real ā, c̄, Ḡ, β₁, β₂ and all σ₀, h₀, under β₁ > 0, β₂ ≥ 0, β₂ > 0 when n < m, Ḡ ≥ 0
  and ā²c_G/4 < (β₂ + c̄)β₁, with C = `benchCoeffs`, λ = λ_min(M) and
  L = max{β₁‖G‖, β₂‖G‖, |ā| + |c̄|‖G‖, ‖G‖ max{1, |Ḡ|}} (‖G‖ the Euclidean operator norm):
  λ > 0; Assumption 2.3 with L (L ≥ 0, the interior bound for a.e. t on 𝒟_t, the terminal bound);
  Assumption 2.5 with G, α = 1, min(β₁, λ), min(β₂, λ); for every N, Convention 3.1 on the
  uniform grid tᵢ = iT/N, i < N, with G, L, min(β₁, λ), min(β₂, λ); Assumption C.1 with L_μ = L
  (every t ∈ [0, T], θ, μ, ϱ, and the bound for g with the same constant); the time modulus of
  (5.3) on [0, T] is 0 at every τ. B:rem:direct-benchmark-mono (appendices.tex 1009-1053,
  Remark D.1): lines 1020-1035 give λ_min > 0 and Assumption 2.5 with α = 1 and the β̂ᵢ; lines
  1037-1042 say the mean map is 1-Lipschitz for W₂ and ‖G⁺G‖ ≤ 1, so Assumption 2.3 holds with
  the printed L; lines 1043-1045 say only b, f, g depend on the law, with constants |ā|, |c̄|‖G‖,
  |Ḡ|‖G‖, so Assumption C.1 holds with L_μ = L; line 1046 says time independence gives Convention
  3.1 at every node and ω ≡ 0. The proposition states each of these conclusions with exactly the
  printed constants, under the hypotheses of `rem_direct_benchmark_mono` (ii) and with its
  representation choices. The mean-map bound and the per-coefficient law constants are steps it
  does not state. B:subsec:benchmark-protocol (body.tex 945-955, §6.1.1 Admissibility): the jump
  term is dissipative, so the benchmark is in the β₁ > 0 branch of Assumption 2.5. The four groups
  of settings (base β = 1; β = 2 and 0.3; the three rank regimes; σ₀ = 0) each satisfy Assumption
  2.5 through Remark D.1's 2×2 condition at their own c_G, with the β̂ᵢ of that remark and α = 1.
  The Assumption 2.5 conjunct is this sentence for every setting that meets the determinant
  condition. σ₀ = 0 is covered by the quantifier over σ₀. That each reported setting meets the
  condition is shown by the claim's other clauses. The rank-case matrices are not printed. "β₁ > 0
  branch" follows from β̂₁ = min(β₁, λ) with β₁, λ > 0; it is not a separate conjunct. The other
  conjuncts go beyond this paragraph, which is harmless in a conjunction under the same hypotheses.
  B:conv:nodewise (body.tex 359-367, Convention 3.1): the discrete results use representatives
  that satisfy the inequalities of Assumptions 2.3 and 2.5 at every grid node, with grid-uniform
  constants, and for the benchmark coefficients the hypotheses hold for every t ∈ [0, T]. For the
  linear family the proposition gives the node conditions on every uniform grid with constants
  independent of N, with Assumptions 2.3 and 2.5 themselves. It does not by itself give the
  interior conditions at every t ∈ [0, T]: its nodes iT/N, i < N, form a countable subset of
  [0, T). That literal reading is the companion clause `rem_joint_admiss_every_t` of this claim,
  not read here. B:ass:offdiag (appendices.tex 790-800, Assumption C.1): the last sentence says
  every benchmark coefficient is globally Lipschitz in its measure argument and therefore
  satisfies the bound. The AssumptionC1 conjunct states this for the linear family with
  L_μ = L, but only in the admissible range (full rank, β₁ > 0, determinant condition,
  Ḡ ≥ 0, …), although the bound needs none of these. Every benchmark of the paper lies in that
  range, so no printed instance is lost. B:sec9:omega-zero (body.tex 1585 from column
  36 to 1586): "Here ω ≡ 0 because the coefficients are time independent", for the affine
  benchmark of Figure 2(a) (the linear benchmark, body.tex 1015-1019). The last conjunct gives
  ω(τ) = 0 at every τ for the linear family in its admissible range, which contains the base
  setting. "Because time independent" is `rem_omega_independent`. B:macros:apocert
  (results-macros.tex 3-8): line 5, apocert.G = 1, was the α column of Table 10 at 7bff188a and
  is printed nowhere at `0f005307`; the proposition's α = 1 is the literal α = 1 of body.tex 955
  and appendices.tex 1033. It states none of the other macro values. Representation choices:
  those of `rem_direct_benchmark_mono` (ii), Convention 3.1 as the reviewed definition (nodes
  i < N), and ω read as `timeModulus` on [0, T] for every real τ. The witness
  `rem_joint_admiss_hypotheses` states that G = 1 has full rank, β₁ = 1 > 0 and the determinant
  condition at ā = c̄ = 1/5, β₂ = 1 (the base setting). It does not state n, m, T > 0, β₂ ≥ 0,
  Ḡ ≥ 0 or the n < m clause, which are trivial there. Changed since the reading at 7bff188a: the
  conjunct Assumption 2.2 and the initial datum ξ₀ are gone, as Remark D.1 prints no Assumption
  2.2. The former passages B:rem:joint-admiss (Remark D.4) and B:tab:certcard are now Remark D.1
  and the prose of §6.1.1. Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_joint_admiss ed839d34f480cba15c4b620485a8780d by=claude-auditor source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:rem:direct-benchmark-mono@7c9c3c0b490da0f10d97891ed0afc875209fa9446ca82866d8d733ca52c464de source=B:subsec:benchmark-protocol@2ff6a824d93ef8e32798bcc86626d2de3c7f93c0f45a4b63455e41c7e9c9a167 source=B:sec9:omega-zero@32424df7145483d81377a67f7e295b2b6f0dfc4aaa0b294415e91ed3a65d46fd source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 -->

* `APosteriori.PaperSpec.rem_nodewise_choices_scheme` (`B:rem:nodewise`). Reading at `0f005307`.
  B:rem:nodewise (body.tex 369-396, Remark 3.2), lines 393-395: changing representatives on the
  exceptional set leaves the continuous model unchanged "but may change the Euler scheme, which
  uses the representatives fixed in Convention 3.1". Context: by Convention 3.1 (359-367) the
  scheme of body.tex 341-342 evaluates fixed pointwise Borel representatives of b, σ, h, f at the
  nodes tᵢ = iτ, and the discrete results use representatives that satisfy the inequalities there.
  The exceptional set is a null set of times outside which the dt-a.e. conditions hold (body.tex
  221-222); lines 375-387 redefine the coefficients there by linear maps. The sentence is a
  possibility claim, with the standing hypotheses in force. The proposition: over every filtered
  probability space (ℱ, P), every σ-finite ν on a countably generated E, every d and every T > 0,
  there are coefficient systems C, C' with n = m = 1, a measurable Lebesgue-null S, G, L, α, β₁,
  β₂ and N, i such that: C and C' agree at every time off S, at every (θ, μ), with the same g;
  both are jointly Borel, satisfy Assumption 2.2 for every F₀-measurable square-integrable ξ₀,
  Assumption 2.3 with L and Assumption 2.5 with G, α, β₁, β₂ (G of full rank), and satisfy
  Convention 3.1 on the grid with N steps with G, L, β₁, β₂; i < N; and at some
  (Θ, Law Θ) ∈ 𝒟_{tᵢ} the four evaluations of b, σ, h, f at tᵢ along Θ are not all P-a.s. equal
  for C and C'. Representation choices: "may" is one instance, in dimension one, on every basis
  (so on the standing enlarged basis too). The exceptional set is any measurable null S off
  which C and C' agree; since any null set of times can be added to an exceptional set, this
  restricts nothing. "Which uses the representatives fixed in Convention 3.1" is read as both
  choices satisfying Convention 3.1 on that grid with the same constants, so the change is
  between two admissible choices; this is the stronger and the meaningful reading. "Change the
  Euler scheme" is read as different node evaluations ψᵢ along an admissible input of 𝒟_{tᵢ},
  the data that the scheme evaluates. A reader could also take it to mean different exact discrete
  solutions, or a different Eπ, which the proposition does not state. "Leaves the continuous model
  unchanged" is `rem_nodewise_choices_model`, which applies because C and C' agree off a null set.
  The witness `conv_nodewise_not_implied_hypotheses` exhibits the paper's basis (a Lévy driver
  with d = 1 and ν = δ₀, and an independent 𝒢₀) and T = 1 > 0. These are the proposition's only
  hypotheses, at the manuscript's horizon and single-mark setting. Changed since the reading at
  7bff188a: both choices must now satisfy Convention 3.1 on the grid, to match the new clause
  "which uses the representatives fixed in Convention 3.1"; the old wording was "different discrete
  schemes". Verdict: faithful with representation choices.
  <!-- archived at 3abc637a (a passage read here is deleted or no longer uses the declaration): spec-review-record: APosteriori.PaperSpec.rem_nodewise_choices_scheme ed839d34f480cba12e603b7850241bad by=claude-auditor source=B:rem:nodewise@924684fcf015206a5f10278a6f5d624a09a25f39e34a53899aa1475d9568735c -->

* `APosteriori.PaperSpec.rem_nodewise_redefined_hypotheses` (`B:rem:nodewise`). Reading at
  `0f005307`. B:rem:nodewise (body.tex 369-396, Remark 3.2), lines 391-392: lines 375-387 redefine
  the coefficients on the exceptional time set by (−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx). These maps meet
  the interior inequality with equality and the Lipschitz bound with L̂ = max{L, β₁‖G‖, β₂‖G‖}
  (388-390). Then "the resulting nodewise bounds are uniform in the grid; all discrete constants
  and mesh restrictions then use L̂ in place of L". In force: Assumptions 2.2-2.5 on the
  enlarged Brownian-Poisson basis and the joint Borel measurability of §2.2, without Assumption
  5.4 ("without this regularity", line 375). The discrete results are Proposition 3.5 and
  Theorems 3.6 and 4.1, whose constants and mesh thresholds are functions of
  (L, T, ‖G‖, c_G, α, β₁, β₂). The proposition: on the enlarged basis (a Lévy driver D and an
  independent 𝒢₀), for n, m ≥ 1, T > 0, all L, α, β₁, β₂, G, C and ξ₀ with JointBorel, Assumption
  2.2 with ξ₀, Assumption 2.3 with L, G of full rank and Assumption 2.5 with G, α, β₁, β₂, and for
  every measurable Lebesgue-null S ⊆ [0, T]: the system `redefineOn C S G β₁ β₂` (the linear
  representatives at t ∈ S, C at t ∉ S, the same g) is jointly Borel and satisfies Assumption 2.2
  with ξ₀, Assumption 2.3 with L̂ and Assumption 2.5 with G, α, β₁, β₂. Representation choices:
  "use L̂ in place of L" is read as "the redefined coefficients satisfy the hypotheses of the
  discrete results with L̂ in place of L". The frozen Proposition 3.5 and Theorems 3.6 and 4.1
  (`prop_pert`, `thm_wp`, `thm_discrete`) take JointBorel, Assumptions 2.2 and 2.3 with L, the
  rank condition, Assumption 2.5 and Convention 3.1 with the same L. So with
  `rem_nodewise_redefine_exceptional` (Convention 3.1 with L̂ on every grid) they apply at L̂,
  and their τ₀ and constants are then evaluated at L̂. The printed sentence is that composition;
  it is not a conjunct of this proposition. On its own the proposition has little content specific
  to L̂. Since S is null and g is unchanged, Assumptions 2.2, 2.3 and 2.5 hold for the redefined
  system with the original L, and Assumption 2.3 with L̂ ≥ L is the weaker form. L̂ is forced only
  at nodes in S, which is the other clause. S is any measurable null subset of [0, T], not only an
  exceptional set; this is broader. Measurability is not printed; it keeps the representatives
  Borel, as Convention 3.1 asks, and a Lebesgue-null set lies in a Borel null set. The witness
  `rem_nodewise_redefined_hypotheses_hypotheses` uses the paper's basis (d = 1, ν = δ₀, T = 1,
  ξ₀ ~ N(0, 1)) with S = {1/2}. Its system is the base linear benchmark with y|y| added to the
  drift at t = 1/2; this system meets JointBorel and Assumptions 2.2-2.5 with some constants and
  fails both interior conditions at 1/2 for every constant. So it meets every hypothesis of the
  proposition at a system whose exceptional set is not empty, the case lines 375-392 address (the
  y|y| perturbation itself is not printed). New since the readings at 7bff188a; a first-round
  reader found no clause for lines 391-392. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_redefined_hypotheses ed839d34f480cba13b271198e039aa62 by=claude-auditor source=B:rem:nodewise@924684fcf015206a5f10278a6f5d624a09a25f39e34a53899aa1475d9568735c -->

## Readings at `3abc637a`

Each statement whose passage, clause or proposition changed at the re-pin to `3abc637a` is read by
`claude-auditor` beside every passage of that revision that names it, the statement first and an
earlier reading only afterwards; each entry says what changed since. Eleven independent readings
were made: nine in a first round, and two in a second, after the first round's findings had changed
seven statements and four definitions (`scope.md`, "Readings at `3abc637a`"). A statement read in
both rounds carries its second reading. The passages of `B:sec8:training-bound` and
`B:sec8:lsmc-identities` were trimmed by a column after their first-round readings, which read the
wider passage; the markers record the digest of the passage as pinned. Docstrings flagged by the
readings were corrected afterwards; the terms, and so the hashes, are unchanged.

* `APosteriori.PaperSpec.app_exact_eff_shifts` (`B:app:exact-eff-shifts`). Reading at `3abc637a`.
  B:app:exact-eff-shifts (appendices.tex 959–963, Appendix D.1, at the end of the computation for
  Remark 6.1): "In particular, a deterministic constant Brownian shift Vᵢ = εζ gives A = ε²ζ²T;
  for ν(E) < ∞, a constant-in-mark jump shift Hᵢ(e) = εζ gives A = ε²ζ²ν(E)T". In force (lines
  934–941): the scalar state-law affine benchmark (m = n = d = 1, G = 1, Remark 6.1), integrand
  perturbations Vᵢ = Ẑᵢ − Z^π_ᵢ, Hᵢ = Ûᵢ − U^π_ᵢ that are arbitrary square-integrable
  F_{tᵢ}-measurable integrands, and A := Σ_{i=0}^{N−1} τ E[|Vᵢ|² + ‖Hᵢ‖²_{L²(ν)}], τ = T/N, with
  ‖u‖²_{L²(ν)} = ∫_E |u(e)|² ν(de) (§2.2). The two assertions are values of A; "In particular"
  links them to Dπ = A, Eπ = (1 + β₁²)A of lines 954–957, which this sentence does not restate
  (that is rem_exact_effectivity, B:rem:exact-effectivity). A "Brownian shift" perturbs Z only
  (Hᵢ = 0) and a "jump shift" U only (Vᵢ = 0): the printed values hold only under that reading.
  ε and ζ are not defined in the passage; "deterministic constant" makes εζ a real number (ε is
  the protocol's magnitude of Table 1; ζ, elsewhere the terminal perturbation of §3.1, here can
  only be a real factor). The proposition states: for every probability space (Ω, P), every
  measurable space E with any measure ν, all T, ε, ζ ∈ ℝ and N > 0, (a) Σ_{i<N} (T/N) ∫ (|εζ|² +
  ∫ |0|² dν) dP = ε²ζ²T, and (b) if ν is finite, Σ_{i<N} (T/N) ∫ (|0|² + ∫ |εζ|² dν) dP =
  ε²ζ² ν(E) T, with ν(E) = (ν univ).toReal. Representation choices: A is written out with the
  shift substituted (the scalar Vᵢ, Hᵢ(e) are the constants, independent of i, ω and e), not as a
  functional of integrand processes; E is the Bochner integral over P; ‖Hᵢ‖²_{L²(ν)} is
  ∫ |Hᵢ(e)|² ν(de), whose Bochner integral is ν(E)(εζ)² exactly because ν is finite (for
  ν(E) = ∞ the constant is not integrable, matching the printed restriction); "for ν(E) < ∞" is
  `IsFiniteMeasure ν`; each shift perturbs one channel; T is any real (τ = T/N), N ≥ 1 is
  `0 < N`. Broader than printed only in context: the value of A for constant shifts depends on
  neither the benchmark nor the filtration, and the proposition holds over any probability space,
  any mark space and measure (finite for (b)) and any T, ε, ζ; the benchmark's case (T = 1, a
  single mark with ν(E) = 1, any probability space carrying W and Ñ) is an instance. Constants
  are F_{tᵢ}-measurable and square integrable, so the shifts are perturbations the computation
  allows; the proposition does not need to say so. Witness
  `APosteriori.Acceptance.app_exact_eff_shifts_hypotheses`: IsProbabilityMeasure δ₀ (on ℝ),
  0 < 1 and IsFiniteMeasure δ₀ — exactly the proposition's non-trivial hypotheses (P a
  probability, N > 0, ν finite for (b)). ν = δ₀ is a single mark with ν(E) = 1, as in Table 1;
  N = 1 is a grid, though not one of the protocol's (20, …, 320); P = δ₀ is a degenerate
  probability space that carries no Brownian motion, so it is not the benchmark's space, but the
  proposition requires of P only that it be a probability measure, which the benchmark's space
  also is. Docstrings: the declaration's quotation is verbatim and its description agrees with
  the Lean term; "Appendix D.1" and "Remark 6.1" are the numbers at `3abc637a`; the module
  docstring's A = Σ_{i<N} τ E[|Vᵢ|² + ‖Hᵢ‖²_{L²(ν)}] matches line 941. Since `0f005307`: the
  sentence is unchanged (then lines 957–961) and was inside the proof-step entry
  B:app:exact-eff-proof with no clause; it is now this formal entry; the definition of A now
  prints its range Σ_{i=0}^{N−1}, which the Lean sum over `Fin N` already had. No earlier reading
  of this declaration exists. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_exact_eff_shifts ed839d34f480cba127989adf45ac10a5 by=claude-auditor source=B:app:exact-eff-shifts@7bf3749c3730f20f8a8f298969aac7f21f2adaaf306d4ad7ea02ed3619e9ef49 -->

* `APosteriori.PaperSpec.app_inventory_admissible` (`B:app:inv-admiss`, `B:ass:offdiag`,
  `B:ssec:lqinv`). Reading at `3abc637a`. B:app:inv-admiss (appendices.tex 967–1006, Appendix D.2):
  the inventory benchmark satisfies Assumptions 2.2–2.5, so Theorem 4.1 applies (967–968); with G =
  1 (n = m = d = 1, c_G = 1) over law-consistent inputs, β₁ = 0, β₂ = min{Q, Q̄} > 0 and α =
  min(Q_T, Q̄_T) > 0 under cost positivity Q, Q̄, R, Q_T, Q̄_T > 0 alone (1000–1001), β₁ = 0 being
  admissible because n = m (997–999), with no restriction on κ, ā. B:ass:offdiag (appendices.tex
  792–801, Assumption C.1), last sentence (799–800): every benchmark coefficient is globally
  Lipschitz in its measure argument and so satisfies C.1. B:ssec:lqinv (body.tex 1384–1434), lines
  1418–1420: h₀ is independent of U, so the model lies in the β₁ = 0, G-injective branch of
  Assumption 2.5; the system is that of 1402–1408. The proposition: over every filtered probability
  space and σ-finite ν on a countably generated E, for n ≥ 1, any d, T > 0, κ, ā, σ₀, h₀ ∈ L²(ν;
  ℝⁿ), R, Q, Q̄, Q_T, Q̄_T > 0 and ξ₀ ∈ L²(Ω, ℱ₀), inventoryCoeffs (the printed system, the adjoint
  term −ā m_Y(μ) included) is jointly Borel and satisfies Assumption 2.2 (ξ₀), Assumption 2.3 with L
  = max(|κ| + |R|⁻¹ + |Q| + 2|ā| + |Q̄ − Q|, |Q_T| + |Q̄_T − Q_T|), Assumption 2.5 with G = I_n, α =
  min(Q_T, Q̄_T), β₁ = 0, β₂ = min(Q, Q̄) (admissible constants included), Convention31 for every N
  with I_n, L, 0, min(Q, Q̄), Assumption C.1 with L_μ = L, and Assumption 5.4. Each passage is a
  conjunct or block: D.2 the block of joint Borel measurability, Assumptions 2.2, 2.3, 2.5 and
  Convention 3.1 (the hypotheses of Theorem 4.1 besides the rank of G = 1); C.1 its conjunct; §6.2.4
  the β₁ = 0, G = I branch (that β₁ must be 0 is `app_inventory_beta1_forced`). Representation
  choices: the vector system with G = I_n, scalar parameters and n = m, the printed scalar case an
  instance; h₀ ∈ L²(ν) and σ-finite ν (the paper: a Poisson process of rate ν(E)); an explicit L
  where the paper prints none, reused as L_μ; diagonal inputs as the law-consistent inputs; the full
  rank of G = 1 (Assumption 2.4) is not a conjunct, being a fact about the identity. Stronger than
  D.2 prints: Convention 3.1, C.1 and Assumption 5.4, which come from Convention 3.1, Assumption C.1
  and body.tex 776–777. The docstring ("cost positivity alone supplies the inventory assumptions
  with the printed constants and with no restriction on the crowding parameters κ and ā") is
  accurate but lists none of the conjuncts and calls the constants printed, L being printed nowhere
  (see Findings). Change since the reading at 0f005307: B:conv:nodewise no longer names this
  declaration (its "every t" sentence is `app_inventory_admissible_every_t`); the other passages and
  the statement are unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba18109451ad06b2889 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 source=B:app:inv-admiss@22e64c1b2e8c88b4d040a9f7a72394e67e8689e4660678a7b7db3e78418d1b90 -->

* `APosteriori.PaperSpec.app_inventory_admissible_every_t` (`B:conv:nodewise`). Reading at
  `3abc637a`. B:conv:nodewise (body.tex 337–343), last sentence (341–342), here for the inventory
  model of §6.2.4 (body.tex 1394–1408: b = −κx − ā m − R⁻¹y, σ = σ₀, h = h₀, f = −κy − ā𝔼Y + Q(x −
  m) + Q̄m, g = Q_T(x − m_T) + Q̄_T m_T), whose constants Appendix D.2 prints (appendices.tex
  1000–1001: G = 1, β₁ = 0, β₂ = min{Q, Q̄}, α = min(Q_T, Q̄_T), under Q, Q̄, R, Q_T, Q̄_T > 0
  alone). The proposition: over every filtered probability space and σ-finite ν on a countably
  generated E, for n ≥ 1, any d, T > 0, any κ, ā, σ₀, h₀ ∈ L²(ν; ℝⁿ) and R, Q, Q̄, Q_T, Q̄_T > 0,
  inventoryCoeffs (the printed system with the adjoint term, the means m_X(μ), m_Y(μ) of the law
  argument and the terminal barycentre) satisfies Assumption 2.3 with L = max(|κ| + |R|⁻¹ + |Q| +
  2|ā| + |Q̄ − Q|, |Q_T| + |Q̄_T − Q_T|), Assumption 2.5 with G = I_n, α = min(Q_T, Q̄_T), β₁ = 0,
  β₂ = min(Q, Q̄), and LipInteriorAt with L and Mono27At with I_n, 0, min(Q, Q̄) at every t ∈ [0,
  T], T included. Representation choices: the vector system with G = I_n and scalar parameters, the
  printed scalar case (n = d = 1, a Poisson process of rate ν(E)) an instance; L is printed nowhere;
  ν, T, σ₀, h₀ general. The docstring matches the term. Change since the reading at 7bff188a: "the
  hypotheses" became "the conditions"; nothing else. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_admissible_every_t ed839d34f480cba17d02823f1a680140 by=claude-auditor source=B:conv:nodewise@fda60d1a384d76dde96ad173bc3450289970becac7d1073d4bc0762ea782897e -->

* `APosteriori.PaperSpec.app_wp_complete` (`B:app:wp`). Reading at `3abc637a`. B:app:wp
  (appendices.tex 522–525; the norm is lines 359–364, admissibility is Definition 3.3, body.tex
  374–388): the admissibility constraints on M are conditional mean zero and the two conditional
  orthogonalities, Eᵢ[ΔMᵢ ΔWᵢᵀ] = 0 and Eᵢ[ΔMᵢ (∫ a ΔÑᵢ)ᵀ] = 0 for every square-integrable
  ℱ_{tᵢ}-measurable a, and `M₀ = 0` is part of Definition 3.3. These constraints are kernels of
  continuous linear maps on the finite product of L² spaces, hence closed. So 𝒮_π is complete in
  its stability norm max E|Xᵢ|² + max E|Yᵢ|² + Σ τ E|Zᵢ|²_F + Σ τ E‖Uᵢ‖² + E|M_N|², and the Banach
  argument of the continuation step applies. The proposition states, for every probability space,
  every N, n, m and every grid drivers with a complete integrand space H, two things. (1) Let
  square-integrable M_j (j ∈ ℕ) each satisfy M₀ = 0 a.s., E[ΔMᵢ | ℱᵢ] = 0 and ⟪Iᵢ U, ΔMᵢ⟫ = 0 for
  every U ∈ L²(ℱᵢ; H), and let them converge in L² to a square-integrable M′ at every coordinate
  and node. Then M′ has the same three properties. (2) Every sequence of candidates in 𝒮_π that is
  Cauchy for Dπ converges in Dπ to a candidate. Here a candidate is an `HVecCand`: adapted
  square-integrable states, ℱᵢ-measurable integrands and an admissible M. Representation choices:
  - The drivers and H are general. The paper's basis is the Lévy instance H = ℝᵈ ⊕₂ L²(ν). There,
    unconditional orthogonality to every Iᵢ U is the printed pair of conditional orthogonalities,
    coordinate by coordinate, because U ranges over ℱᵢ-measurable integrands and so includes 1_A U.
  - "Closed" is read as sequential closedness under coordinatewise L² convergence.
  - Dπ is the squared 𝒮_π distance. Its M term is E|δM_N|², which equals max E|δMᵢ|² for
    admissible M (body.tex 410–413).
  - Limits are taken modulo a.s. equality.
  - The limit's adaptedness is in (2), not (1); (1) follows the passage's list of constraints.
  Changes since the earlier reading: line numbers (+2). Definition 3.3 no longer prints the
  increment identities, and `M₀ = 0` now appears only there, not again in 𝓜_π. Conjunct (1) still
  matches its list (`M₀ = 0`, mean zero, orthogonality). Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_complete ed839d34f480cba1d8fad6b019e51ced by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.app_wp_full_tuple_complete` (`B:app:wp`). Reading at `3abc637a`.
  B:app:wp (appendices.tex 522–525), as for `app_wp_complete`: 𝒮_π, martingale channel included,
  is complete in the stability norm of lines 359–364. The proposition is conjunct (2) of
  `app_wp_complete`. For every probability space and every grid drivers with a complete integrand
  space H, every sequence of candidates (`HVecCand`, admissible M included) that is Cauchy for Dπ
  converges in Dπ to a candidate of the same class. Representation choices: as for
  `app_wp_complete` (general drivers and H; Dπ as the squared distance, with E|δM_N|² standing
  for max E|δMᵢ|²; limits modulo a.s. equality). Changes since the earlier reading: line numbers
  only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_full_tuple_complete ed839d34f480cba1b6342a1646cc54e5 by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.app_wp_homotopy` (`B:app:wp`). Reading at `3abc637a`. B:app:wp, step (i)
  (appendices.tex 364–405).
  - E_λ, λ ∈ [0, 1], replaces (b, σ, h, f, g) by 𝒢^λ = (1 − λ)𝒢_lin + λ𝒢_sch, with
    𝒢_lin = (−β₁G*Y, −β₁G*Z, −β₁G*U, β₂GX, GX); E₁ is the scheme and E₀ is linear (364–368).
  - The Lipschitz and monotonicity hypotheses are affine in the generator, so the convex
    combination keeps common constants: |δ𝒢^λ| ≤ L′|·| with L′ = max{L, β₁‖G‖, β₂‖G‖, ‖G‖},
    valid at both endpoints (370–387).
  - The monotonicity functional is linear. Both endpoints obey the interior inequality with the
    same β₁, β₂, so their convex combination does too (388–397).
  - The terminal datum is coercive with (1 − λ) + λα ≥ α_* = min{1, α} (397–399).
  - Case B and Case A (399–401) are the rank closure.
  Lines 386–387 and 401–405 conclude that Proposition 3.5 holds for every E_λ uniformly in λ with
  (L′, α_*) and threshold τ*_stab, and that each E_λ has at most one solution. The scope note
  assigns these conclusions to `lem_contstep` and `app_wp_linear_base_stab`.
  The proposition assumes the hypotheses of Theorem 3.6: the enlarged basis, n, m ≥ 1, T > 0, the
  §2.2 joint Borel measurability, Assumptions 2.2–2.5 for C with L, α, β₁, β₂, and G of full
  rank. It also assumes Convention 3.1 for C with (L, β₁, β₂) on a grid of N ≥ 1 steps. It then
  states, for every λ ∈ [0, 1], that C_λ = (1 − λ)·linearGenerator(G, β₁, β₂) + λ·C (taken
  componentwise, terminal function included):
  - is jointly Borel;
  - satisfies Assumption 2.3 with L′;
  - satisfies Assumption 2.5 with (min{1, α}, β₁, β₂), admissible constants included;
  - satisfies Convention 3.1 on that grid with (L′, β₁, β₂).
  Representation choices:
  - "|δ𝒢^λ| ≤ L′|·|" and the monotonicity transfer are read as the printed assumption predicates
    for C_λ: interior a.e., terminal, and at the nodes.
  - Admissibility of (α_*, β₁, β₂) carries Case A/B.
  - Joint Borel measurability is an extra conclusion, and a true one.
  Not stated: Assumption 2.2 for C_λ, which "Proposition 3.5 applies uniformly in λ" (386–387)
  needs. It holds in one line: 𝒢_lin vanishes at the origin, so the origin values of C_λ are λ
  times those of C. Nor does it state the conclusions of 386–387 and 401–405 (see `lem_contstep`
  and Findings). Changes since the earlier reading: line numbers only. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_homotopy ed839d34f480cba1875ce71299ffc4e6 by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.app_wp_linear_base_stab` (`B:app:wp`). Reading at `3abc637a`. B:app:wp,
  step (ii) (appendices.tex 407–520), with step (i) (364–405) for its constants, under Theorem
  3.6's hypotheses.
  - E₀, the scheme of 𝒢_lin, is solved by the ansatz Yᵢ = PᵢXᵢ + pᵢ. This uses the Riccati
    recursion for Pᵢ, the offset recursion for pᵢ, and Kunita–Watanabe channel matching with
    Bᵢ = I + β₁P_{i+1}G*, ‖Bᵢ⁻¹‖ ≤ 1.
  - "Moreover E₀ is well-posed with an arbitrary square-integrable adapted source
    (χᵢ, γᵢ, ηᵢ, φᵢ, ζ)" (457–458). No mesh restriction is placed on this sentence.
  - For every such source, the resolvents give square-integrable adapted pᵢ, Zᵢ, Uᵢ and
    admissible Mᵢ, which complete a tuple Θ ∈ 𝒮_π (507–510).
  - For τ < τ*_stab, Proposition 3.5 applied to the zero solution and Θ, with the uniform
    constants of step (i), gives ‖Θ‖²_{𝒮_π} ≤ C(E|ξ₀|² + E|ζ|² + 𝒫), with C independent of τ and N
    (511–519).
  - The same estimate makes 𝓘₀ uniformly Lipschitz (519–520).
  The proposition is a conjunction of two parts.
  (1) Some pair (τ_stab, C_stab) of functions of (L, T, ‖G‖, c_G, α, β₁, β₂, rank case) satisfies
  `TwoSourceStability`, which is Proposition 3.5 for two tuples with sources.
  (2) Take any such pair and assume the hypotheses of Theorem 3.6 for C. Let L′ be as in step (i),
  τ*_stab = τ_stab(L′, T, ‖G‖, c_G, min{1, α}, β₁, β₂, rank), and K = C_stab at the same arguments.
  Then on every grid τ = T/N with N ≥ 1:
  - (a) `GridWP` holds for the linear generator, with no mesh condition: for every adapted L²
    source and every ℱ₀-measurable L² initial datum there is a solution with that initial value,
    unique up to Dπ = 0;
  - (b) if Convention 3.1 holds for C with (L, β₁, β₂) and T/N < τ*_stab, then every solution Θ
    with source s satisfies max_k E|X_k|² + max_k E|Y_k|² + Σᵢ τ(E|Zᵢ|²_F + E‖Uᵢ‖²) + E|M_N|²
    ≤ K(E|X₀|² + E|ζ|² + 𝒫(s)).
  Representation choices:
  - τ*_stab and C are read as any valid pair of Proposition 3.5 in two-source form, evaluated at
    (L′, α_*), quantified universally. Lemma A.1's proof uses that form with the same τ*_stab. The
    universal reading is stronger than fixing one pair, and (1) guards against vacuity. A pair
    valid only for the one-source form is not covered, consistent with the paper's single τ*_stab.
  - Sources are `HVecPert`: χ, φ, ζ, and an H-valued forward defect pairing a row of γ with a
    coordinate of η. So `s.pζ` = E|ζ|² and `s.normSq` = 𝒫.
  - Zᵢ is H-valued, pairing a row of Z with a coordinate of U.
  - E|X₀|², Θ's own datum, stands for E|ξ₀|².
  - Convention 3.1 is imposed on C, as Theorem 3.6 does.
  Broader than the passage's argument, though not than its text:
  - (a) quantifies every initial datum and asserts uniqueness on every grid. This is the literal
    reading of the unqualified "E₀ is well-posed" (457). The passage itself prints uniqueness only
    below τ*_stab (403–405). Uniqueness on every grid follows from applying the channel matching
    to an arbitrary solution.
  - (b) bounds every solution, not only the constructed one; by (a) these are the same.
  Not stated here:
  - The 𝓘₀ Lipschitz sentence (519–520), which follows from (b) by linearity.
  - Bᵢ and ‖Bᵢ⁻¹‖ ≤ 1 (490–505), a step of (a) from the P_{i+1}Gᵀ ⪰ 0 of
    `app_wp_matrix_riccati`.
  Changes since the earlier reading: line numbers only. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_linear_base_stab ed839d34f480cba180e42475fa25beea by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.app_wp_matrix_riccati` (`B:app:wp`). Reading at `3abc637a`. B:app:wp
  (appendices.tex 408–444).
  - The ansatz gives P_N = G and Pᵢ = (I + β₁τP_{i+1}G*)⁻¹(P_{i+1} + β₂τG) (408–412).
  - In the SVD G = VΣQᵀ, Pᵢ = VDᵢQᵀ, with one scalar recursion per singular value, valid in every
    rank case (413–427).
  - Since d ≥ 0, I + β₁τP_{i+1}G* = V(I + β₁τD_{i+1}Σᵀ)Vᵀ has eigenvalues
    1 + β₁τσ_k d_{i+1} ≥ 1, and "the inverted block exists unconditionally" (429–435).
  - Under τ‖G‖√(β₁β₂) ≤ 1, sup_{0≤i≤N} ‖Pᵢ‖ = sup_{i,k} dᵢ ≤ K_P, independent of τ and N
    (437–444). Here K_P = max{‖G‖, √(β₂/β₁)} for β₁ > 0 and (1 + β₂T)‖G‖ for β₁ = 0.
  The scope note sends lines 490–505 (Bᵢ = I + β₁P_{i+1}G*, ‖Bᵢ⁻¹‖ ≤ 1) to a step of
  `app_wp_linear_base_stab`.
  The proposition covers every n, m, every G ∈ ℝ^{m×n} (no rank condition), β₁, β₂ ≥ 0, T > 0 and
  N ≥ 1, with τ = T/N. It states that there are P₀, …, P_N with P_N = G satisfying the recursion
  (with Mathlib's total matrix inverse), such that:
  - at every step, P_{i+1}Gᵀ is positive semidefinite (hence symmetric);
  - at every step, I + β₁τP_{i+1}Gᵀ is positive definite with real spectrum in [1, ∞);
  - if τ‖G‖√(β₁β₂) ≤ 1, then ‖P_k‖ ≤ K_P for every k, with ‖·‖ the Euclidean operator norm and
    K_P as printed.
  Representation choices:
  - The SVD and Pᵢ = VDᵢQᵀ are proof steps and are not stated.
  - The eigenvalue statement is read as positive definiteness with spectrum in [1, ∞). That
    conjunct also makes the total inverse the genuine one.
  - The printed equality sup‖Pᵢ‖ = sup d is replaced by the bound it serves.
  - Every G is allowed, which is broader and matches "every rank case".
  Changes since the earlier reading: line numbers only. The Bᵢ lines are now read as a step of the
  base case, as the scope note assigns them: they follow in one line from P_{i+1}Gᵀ ⪰ 0. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_matrix_riccati ed839d34f480cba17253ff258baa4fe3 by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.app_wp_scalar_map` (`B:app:wp`, correction clause). Reading at
  `3abc637a`. B:app:wp (appendices.tex 444–449) is the sentence quoted in the entry for
  `app_wp_scalar_map_printed`. Its argument is that the map is monotone under β₁β₂τ²σ_k² ≤ 1 and
  "the map lying below the identity above its fixed point √(β₂/β₁) ≤ K_P".
  The proposition states, for all β₁, β₂, σ ≥ 0 and τ > 0:
  - the map is monotone on [0, ∞) ⇔ β₁β₂τ²σ² ≤ 1;
  - for every K ≥ 0 with β₁β₂τ²σ² ≤ 1 and β₂ ≤ β₁K², the map sends [0, K] into itself.
  Intent:
  - For β₁ > 0, β₂ ≤ β₁K² means K ≥ √(β₂/β₁), "above its fixed point". K_P = max{‖G‖, √(β₂/β₁)}
    is such a K, so the printed invariance of [0, K_P] is the instance K = K_P.
  - For β₁ = β₂ = 0 every K qualifies, since the map is the identity.
  - For β₁ = 0 < β₂ no K qualifies. The invariance conjunct is therefore vacuous exactly where the
    printed one is refuted. The β₁ = 0 branch of the bound is left to `app_wp_scalar_riccati`,
    which proves it by summation, an argument the manuscript does not print.
  Strength: for σ, τ > 0, f(K) ≤ K ⇔ β₂ ≤ β₁K². Together with monotonicity and f ≥ 0, this is
  exactly what the printed argument gives. The hypothesis is therefore the argument's own: it is
  sharp for σ > 0, and at σ = 0 the map is the identity, so the hypothesis is merely unneeded. The
  correction is no stronger than the passage argues.
  Representation choices:
  - τ is any positive real, σ any nonnegative real and K any admissible bound. The printed claim
    is the instance τ = T/N, σ = σ_k, K = K_P with β₁ > 0.
  - "Increasing" is read as monotone, as in the printed clause.
  - The printed mesh condition τ‖G‖√(β₁β₂) ≤ 1 is not needed, since it implies β₁β₂τ²σ_k² ≤ 1.
  Changes since the earlier reading: line numbers only. Verdict: faithful with representation
  choices. It is a correction true to the intent and no stronger than the printed argument.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_map ed839d34f480cba1a02f4417108ce698 by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.app_wp_scalar_map_printed` (`B:app:wp`, refuted clause). Reading at
  `3abc637a`. B:app:wp (appendices.tex 437–449). K_P is first defined with both branches under
  τ‖G‖√(β₁β₂) ≤ 1: max{‖G‖, √(β₂/β₁)} for β₁ > 0 and (1 + β₂T)‖G‖ for β₁ = 0. Then: "The scalar
  iteration x ↦ (x + β₂τσ_k)/(1 + β₁τσ_k x) is increasing on [0, ∞) precisely when β₁β₂τ²σ_k² ≤ 1.
  Under that condition it also leaves [0, K_P] invariant, the map lying below the identity above
  its fixed point √(β₂/β₁) ≤ K_P; backward induction from d_N = σ_k ≤ K_P gives the bound." In
  force: β₁, β₂ ≥ 0, β₁ + β₂ > 0 and α + β₁ > 0 (Assumption 2.5); σ_k is a singular value of G and
  τ = T/N.
  The proposition states, for all β₁, β₂ ≥ 0, 0 ≤ σ ≤ g (g standing for ‖G‖), T > 0, N ≥ 1 and
  τ = T/N:
  - the map is monotone on [0, ∞) ⇔ β₁β₂τ²σ² ≤ 1;
  - if τg√(β₁β₂) ≤ 1 and β₁β₂τ²σ² ≤ 1, the map sends [0, K_P] into [0, K_P], with K_P the printed
    two-branch formula in g.
  Representation choices:
  - "Increasing" is read as monotone (non-decreasing), which is the charitable reading. At
    β₁β₂τ²σ² = 1 with σ > 0 the map is the constant 1/(β₁τσ), so a strict reading would make
    "precisely when" false.
  - "Leaves invariant" is read as maps-into, its standard meaning.
  - The printed mesh condition is added as a hypothesis, which only weakens the claim.
  - g is any real ≥ σ. The refuting instance is g = σ = ‖G‖ for G = (1).
  Fairness:
  - The first conjunct is true.
  - The sentence carries no case restriction. K_P was defined just before with its β₁ = 0 branch,
    and the closing clause offers the invariance as the argument for "the bound" in both branches.
  - At β₁ = 0, the map is x ↦ x + β₂τσ. It sends K_P to K_P + β₂τσ > K_P whenever σ > 0, on every
    grid. Assumption 2.5 admits β₁ = 0 with β₂ > 0 and α > 0 (m ≥ n).
  - For β₁ > 0 the printed invariance holds.
  - So the proposition fails exactly where the printed justification presupposes β₁ > 0, by
    invoking the fixed point √(β₂/β₁). It is not a strawman.
  - Restricting the sentence to β₁ > 0 is an alternative reading. It is the correction
    `app_wp_scalar_map` at K = K_P.
  - Reading "invariant" as "the N backward iterates from σ_k stay in [0, K_P]" gives the bound
    itself, which is held by `app_wp_scalar_riccati`.
  Refutation: `not_app_wp_scalar_map_printed` takes β₁ = 0, β₂ = σ = g = T = 1 and N = 1, where
  x ↦ x + 1 sends K_P = 2 to 3. These are the data of n = m = 1, G = (1), α > 0. The failure does
  not depend on N. Changes since the earlier reading: line numbers only; the sentence is
  unchanged. Verdict: faithful with representation choices (a fair, charitable reading of the
  printed sentence).
  <!-- retired spec-review: APosteriori.PaperSpec.app_wp_scalar_map_printed ed839d34f480cba17448cd962e3d2a8d by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.app_wp_scalar_riccati` (`B:app:wp`). Reading at `3abc637a`. B:app:wp
  (appendices.tex 421–444).
  - There is one decoupled scalar recursion per singular value σ_k ≥ 0:
    dᵢ = (d_{i+1} + β₂τσ_k)/(1 + β₁τσ_k d_{i+1}), d_N = σ_k (421–425).
  - Along σ_k = 0 the recursion reads dᵢ = d_{i+1} from 0, so d ≡ 0 (426–427).
  - Backward induction keeps dᵢ ≥ 0, with denominator ≥ 1 (429–430).
  - Under τ‖G‖√(β₁β₂) ≤ 1, sup_{i,k} dᵢ ≤ K_P in both branches, independent of τ and N (437–444).
  The claim also relies on it for the β₁ = 0 branch once the printed invariance is refuted.
  The proposition covers β₁, β₂, σ ≥ 0, T > 0, N ≥ 1 and τ = T/N. For every r : {0, …, N} → ℝ with
  r_N = σ that satisfies the recursion, it states:
  - r_k ≥ 0 for all k;
  - 1 ≤ 1 + β₁τσr_{i+1} for all i < N;
  - σ = 0 → r ≡ 0;
  - if τσ√(β₁β₂) ≤ 1, then r_k ≤ max{σ, √(β₂/β₁)} when β₁ > 0 and r_k ≤ (1 + β₂T)σ when β₁ = 0.
  Representation choices:
  - σ is a free nonnegative scalar standing for σ_k.
  - The mesh condition and the bound are per direction, with σ in place of ‖G‖. Since
    σ_k ≤ ‖G‖, the printed mesh condition implies the per-direction one and the per-direction
    bound is at most K_P. The printed bound therefore follows, and the proposition is stronger.
  - "Independent of τ and N" is read as a bound free of N.
  Changes since the earlier reading: line numbers only. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_riccati ed839d34f480cba10a4f4896ece68b28 by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.app_wp_tau_wp` (`B:app:wp`, `B:app:wp-steps`). Reading at `3abc637a`.
  B:app:wp: step (i) names τ*_stab, the threshold of Proposition 3.5 with L′ and α_* = min{1, α}
  (appendices.tex 401–405). Lines 527–532: "For the continuation argument, take
  τ < τ_wp := min{τ*_stab, 1/(‖G‖√(β₁β₂)), 1}, the middle entry read as +∞ when β₁β₂ = 0".
  B:app:wp-steps (618–620): iterating Lemma A.1 from E₀ in steps of c⋆ reaches E₁, "proving
  existence in Theorem 3.6 with τ₀ = τ_wp". That is, under Assumptions 2.2–2.5 and Convention 3.1,
  for every τ < τ_wp the scheme (3.1)–(3.2) has a solution in 𝒮_π (body.tex 489–494).
  The proposition states two things.
  (1) Some pair (τ_stab, C_stab) satisfies `TwoSourceStability`.
  (2) Take any such pair and assume the hypotheses of Theorem 3.6. Let
  τ*_stab = τ_stab(L′, T, ‖G‖, c_G, min{1, α}, β₁, β₂, rank), and let τ_wp = min{τ*_stab, 1} if
  β₁β₂ = 0 and min{τ*_stab, 1/(‖G‖√(β₁β₂)), 1} otherwise. Then τ_wp > 0. Moreover, on every grid
  N ≥ 1 with T/N < τ_wp at which Convention 3.1 holds (with L, β₁, β₂), there is an exact discrete
  solution Θπ ∈ 𝒮_π (`IsScheme`, `Follows C T`) with X₀ = ξ₀ a.s.
  Representation choices:
  - τ*_stab is the threshold of the two-source form of Proposition 3.5, the form in which Lemma
    A.1's proof applies it. It ranges over every valid threshold function, which is stronger than
    one fixed choice, and (1) guards against vacuity.
  - "+∞" is read as dropping the entry; ‖G‖ > 0 by full rank.
  - Convention 3.1 is imposed per grid with the assumptions' constants.
  - The scheme and 𝒮_π are as in `prop_wp_exist`.
  The step count of B:app:wp-steps belongs to `app_wp_finite_continuation`, which is not in this
  group. Uniqueness is not part of "existence". Changes since the earlier reading: line numbers
  only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_tau_wp ed839d34f480cba1db6d7b731621c219 by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 source=B:app:wp-steps@9ffc210403bdedadb00526b38c9ce4fdb2aaf7d675e0a61e5d13cedbbb755d91 -->

* `APosteriori.PaperSpec.conv_nodewise_not_implied` (`B:conv:nodewise`). Reading at `3abc637a`.
  B:conv:nodewise (body.tex 337–343, Convention 3.1): the scheme (313–335) uses fixed pointwise
  Borel representatives of b, σ, h, f at the nodes tᵢ, "chosen so that the Lipschitz and
  monotonicity inequalities hold at every grid node with grid-independent constants" (338–340);
  "This is needed because the corresponding assumptions hold only dt-a.e." (340–341), Assumptions
  2.3 and 2.5 holding off one null set of times (215–216), which may contain the nodes; "For the
  benchmark coefficients in this paper, the conditions hold for every t ∈ [0, T]" (341–342). This
  clause reads the second sentence. The proposition: over every filtered probability space
  (Ω, ℱ, P), every σ-finite ν on a countably generated E, every d and every T > 0, there are C with
  n = m = 1, G ∈ ℝ^{1×1}, L, α, β₁, β₂ and N such that C is jointly Borel (§2.2), satisfies
  Assumption 2.2 for every ℱ₀-measurable square-integrable ξ₀, Assumption 2.3 with L, rank G = 1
  and Assumption 2.5 with G, α, β₁, β₂ (admissible constants included), and for every
  G′ ∈ ℝ^{1×1} and all L′, β₁′, β₂′, Convention31 ℱ P T N G′ L′ β₁′ β₂′ C fails (at some node iT/N,
  i < N, the interior bound with L′ or the interior inequality with G′, β₁′, β₂′ fails). So the
  dt-a.e. assumptions do not give the node inequalities with any constants, grid-independent or
  not: Convention 3.1 is not implied by the joint Borel measurability, Assumptions 2.2–2.5 and the
  rank condition, and has to be imposed. Representation choices: the non-implication as one
  instance, in dimension n = m = 1 (any d), over every basis (the enlarged basis of §2.1 among
  them); the nodes those of Convention31 (i < N), where the scheme evaluates the coefficients, so
  the convention also fails in the literal reading t₀, …, t_N; failure on one grid. A trivial
  witness is excluded: time-independent coefficients meet the conditions at every t, so the
  witness needs a time dependence on a null set (the acceptance proof perturbs the linear benchmark
  by y|y| at T/2, which the manuscript does not print). Finding that prompted the change (g3a: the
  proposition failed Convention31 only with the assumptions' own G, L, β₁, β₂, whereas the
  convention asks for "grid-independent constants", which need not be those, and calls the choice
  "needed"): resolved; the last conjunct is now ∀ G′ L′ β₁′ β₂′, ¬ Convention31 …, the stronger
  reading that reading proposed. A further strengthening is within reach though not required by
  the sentence: the proposition fails the convention on some grid, possibly coarse (the proof takes
  N = 2), while the implementation (`APosteriori.Spec.benchYAbsY_fails_convention31`) fails it on
  every grid with an even number of steps, hence on arbitrarily fine grids, the regime τ < τ₀ in
  which Theorems 3.6 and 4.1 use the convention (Findings, observation). The docstring matches the
  term (it leaves out that E is countably generated, a standing type-class assumption) and quotes
  the current sentence. Since `0f005307` the convention changed from "the dt-a.e. conditions … do
  not by themselves imply the corresponding conditions at those nodes" to "This is needed because
  the corresponding assumptions hold only dt-a.e.". Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.conv_nodewise_not_implied ed839d34f480cba14f44dc21dac3bbe6 by=claude-auditor source=B:conv:nodewise@fda60d1a384d76dde96ad173bc3450289970becac7d1073d4bc0762ea782897e -->

* `APosteriori.PaperSpec.def_reg_projection` (`B:def:Reg`). Reading at `3abc637a`. B:def:Reg
  (body.tex 731–750): the continuous solution is sampled at the nodes, X̌_i = X_{t_i},
  Y̌_i = Y_{t_i}, and its integrands are replaced by Ž_i = τ⁻¹E_i[∫_{t_i}^{t_{i+1}} Z_s ds] and Ǔ_i
  likewise; "the latter two are the L²-optimal F_{t_i}-measurable approximations of Z and U on
  [t_i, t_{i+1}]" (741–742) is the asserted part, Reg (5.2) and the averages being definitions. The
  proposition: for every probability space, filtration ℱ, real Hilbert space H and jointly
  strongly measurable V : Ω × ℝ → H with E∫_a^b ‖V_t‖² dt < ∞ on a cell a < b, the cell average
  V̌ = (b − a)⁻¹E[∫_a^b V_s ds | ℱ_a] is strongly ℱ_a-measurable and square integrable, and for
  every square-integrable A a.e.-strongly ℱ_a-measurable,
  E∫_a^b ‖A − V_t‖² dt = (b − a)E‖A − V̌‖² + E∫_a^b ‖V̌ − V_t‖² dt, V̌'s cell error is at most A's,
  and the two are equal iff A = V̌ a.s. Representation choices: "L²-optimal approximation" as the
  unique a.s. minimiser of E∫_{t_i}^{t_{i+1}} ‖A − V_t‖² dt over square-integrable
  F_{t_i}-measurable A (a non-square-integrable A has infinite error, so nothing is lost); a
  general Hilbert space, filtration and cell, of which Z (H = ℝ^{m×d}) and U (H = L²(ν; ℝᵐ)) on
  [t_i, t_{i+1}] with the enlarged filtration are instances (their predictable representatives
  are jointly measurable with finite energy); errors in [0, ∞]; the Pythagoras identity is an
  addition that carries both optimality and uniqueness. Broader than printed in generality only.
  Changed since the earlier reading: renumbering and the index range of (5.2); the asserted
  sentence is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.def_reg_projection ed839d34f480cba1fae8d08c569680b5 by=claude-auditor source=B:def:Reg@edda7ac1554599d7b8eccf1cc4c0ff6d8a1f4a4205eae702c4249c703c01231e -->

* `APosteriori.PaperSpec.eq_training_backward_bound` (`B:eq:training-backward-bound`,
  `B:sec8:training-bound`). Reading at `3abc637a`. B:eq:training-backward-bound (body.tex
  1309–1318): with Eπ^train as above, ρⱼ the per-step backward defects summed by 𝓛 and
  Cʸᵢ = Σ_{j≤i} ρⱼ, Cauchy–Schwarz gives (6.1), E|Cʸᵢ|² ≤ N Σⱼ E|ρⱼ|² = T Σⱼ τ⁻¹ E|ρⱼ|²
  uniformly in i, Σⱼ running over all steps j < N. B:sec8:training-bound (body.tex 1297–1324)
  supplies the loss, the same-batch laws and the scoring with M̂ = 0, and names (6.1) as one of
  its two clauses. The proposition: for every batch 𝔅 (as in `sec8_training_bound`), coefficients
  C, measure μ and T, with a.e. measurable defects, for every i < N:
  (1/B)Σ_b Σ_c E|Cʸ_{c,i}|² ≤ N · (1/B)Σ_b Σ_{j<N} Σ_c E|ρ_{c,j}|², where Cʸ is the residual path
  of Definition 3.7 with M = 0 and f read at μ̂ⱼ, and, for T > 0, N · S = T · (τ⁻¹ S) for that
  same sum S, τ = T/N. Representation choices: as for `sec8_training_bound` (particle-averaged
  [0, ∞]-valued expectations against an arbitrary μ, arbitrary increment map and coefficients,
  measurable defects); E|·|² of an ℝᵐ vector is the sum over c; τ⁻¹ is pulled out of the sum, τ
  being constant; the equality is asserted for T > 0, the standing horizon. No forward simulation
  is assumed, as (6.1) needs none. Broader only in the data. Changed since the earlier reading:
  (6.1) and its lead-in are unchanged (moved from 1339–1348); the enclosing passage prints the
  loss's sum range. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.eq_training_backward_bound ed839d34f480cba1b20021521749ecf8 by=claude-auditor source=B:sec8:training-bound@448f4f8e08ee1339e79e34ece44a9ee286eac9f976b1b5a970c5791fe38e063c source=B:eq:training-backward-bound@a7f8143c7ef3c4f3053f74e4f25a2bec9244c856b240eaf08f57e9f73762c4b3 -->

* `APosteriori.PaperSpec.lem_contstep` (`B:lem:contstep`, `B:app:wp`). Reading at `3abc637a`.
  The same reader first read an earlier form, whose estimate assumed equal initial values and
  whose module docstring described only `GridWP`; that reading:
    B:lem:contstep (appendices.tex 566–574) sits in Appendix A.3 under the hypotheses of Theorem
    3.6 with Convention 3.1, after "For the continuation argument, take τ < τ_wp" (527–532). It
    says: if E_{λ₀} is well-posed in 𝒮_π for every square-integrable adapted source, then so is
    E_{λ₀+c}, again for every such source, for every c ∈ (0, min(c⋆, 1 − λ₀)]. Here
    c⋆ = ½(K⋆_stab L_hom)⁻¹ > 0 is independent of λ₀, and K⋆_stab is "the source-to-𝒮_π norm
    Lipschitz constant from Proposition 3.5 (the square root of its uniform squared-estimate
    constant)". Well-posed means existence and uniqueness: 𝓘_{λ₀} "returns the unique tuple"
    (576–577), and Banach gives "a unique fixed point" (612). The proof (575–617) applies
    Proposition 3.5 "to the solutions driven by s¹ and s²" with data s¹ − s² and "with step (i)",
    hence at L′ and α_* below τ*_stab. B:app:wp (356–565) supplies the objects. E_λ is the scheme
    with generator (1 − λ)𝒢_lin + λ𝒢_sch, where 𝒢_lin = (−β₁G*y, −β₁G*z, −β₁G*u, β₂Gx, Gx)
    (364–368), and L′ = max{L, β₁‖G‖, β₂‖G‖, ‖G‖} (384). Lines 386–387 and 401–405 say that
    Proposition 3.5 applies to every E_λ uniformly in λ, with L′ and α_* = min{1, α} and threshold
    τ*_stab, so each E_λ has at most one solution in 𝒮_π. Lines 519–520 say that 𝓘₀ is uniformly
    Lipschitz. Lines 534–545 give ‖s‖_src, L_lin = ‖G‖max{1, β₁, β₂} and
    L_hom = (L + L_lin)√(10 max{1, T} + 4).
    The proposition has two parts.
    - Conjunct (0): there are functions τ_stab, C_stab of (L, T, ‖G‖, c_G, α, β₁, β₂, rank case)
      satisfying `TwoSourceStability`. That is Proposition 3.5 for two tuples Θ₁, Θ₂ ∈ 𝒮_π
      solving the perturbed scheme with data pert₁, pert₂, Θ₁ starting at an Assumption-2.2
      datum: Dπ(Θ₁, Θ₂) ≤ C_stab(E|δX₀|² + E|ζ₂ − ζ₁|² + 𝒫(pert₂ − pert₁)) for
      0 < τ = T/N < τ_stab, under Convention 3.1.
    - The main part holds for every such pair. On the enlarged basis, for n, m ≥ 1 and T > 0,
      assume joint Borel measurability, Assumptions 2.2–2.5 with L, α, β₁, β₂ and
      rank G = min(m, n). Set τ*_stab = τ_stab(L′, T, ‖G‖, c_G, min(1, α), β₁, β₂, rank) and
      K = √C_stab at the same arguments, with L_lin and L_hom as printed. Then:
      - (a) τ*_stab > 0 and L_hom > 0;
      - on every grid N ≥ 1 with Convention 3.1 (for C, with L, β₁, β₂) and T/N < τ*_stab, with
        C_λ = (1 − λ)·lin + λ·C:
        - (b) for every λ ∈ [0, 1], any Θ, Θ′ ∈ 𝒮_π that solve E_λ with sources s, s′ and have
          a.s. equal initial values satisfy Dπ(Θ, Θ′) ≤ K²(E|ζ′ − ζ|² + 𝒫(s′ − s));
        - (c) for every λ ∈ [0, 1], every c with 0 < c ≤ 1 − λ and 2K L_hom c ≤ 1, and every
          square-integrable ℱ₀-measurable datum ξ, `GridWPAt` of E_λ at ξ implies `GridWPAt` of
          E_{λ+c} at ξ.
    Representation choices:
    - K⋆_stab is read as √C_stab for every pair with which Proposition 3.5 holds in the two-source
      form in which the proof applies it (578–580). A pair valid only in the one-exact-solution
      form of Proposition 3.5 as displayed (472–485) is not covered. The proof's own sentence
      licenses this.
    - The lemma names no threshold, and τ*_stab of step (i) is read as its threshold.
    - c ≤ c⋆ is encoded as 2K L_hom c ≤ 1, with c⋆ = ∞ when K = 0. "c⋆ > 0" is L_hom > 0 with K
      finite, and c⋆ is independent of λ because K and L_hom are.
    - "Well-posed" is `GridWPAt`, read in its own entry: per datum, uniqueness up to Dπ = 0.
    - The Lipschitz bound is used in squared form (Dπ = ‖Θ − Θ′‖²_{𝒮_π} at admissible M), with
      ‖s‖²_src = 𝒫 + E|ζ|². The jump defect η sits inside the H-valued defect γ.
    - Convention 3.1 is imposed for C with L. That it carries over to C_λ with L′ is
      `app_wp_homotopy`.
    - The Assumption-2.2 datum ξ₀ enters only the hypotheses.
    
    Broader than printed, each with the printed claim as an instance:
    - The threshold is τ*_stab, not τ_wp: τ < τ_wp ≤ τ*_stab.
    - The datum is every ξ, not the model's: take ξ = ξ₀.
    - The statement holds for every valid pair, so the pair the proof uses is an instance.
    - (b) allows two arbitrary sources.
    
    Coverage of B:app:wp:
    - (b) at λ = 0 is 519–520.
    - (b) for all λ is "Proposition 3.5 applies/holds uniformly in λ with L′ in place of L and α_*",
      as a source-Lipschitz bound below τ*_stab with C_stab(L′, α_*) (386–387, 401–404).
    - (b) with s = s′ gives "at most one solution" among solutions with the same initial value
      (404–405).
    - Not in (b): the initial-value term E|δX₀|² of Proposition 3.5 for E_λ, since (b) assumes
      X₀ = X′₀ a.s. That term follows from `TwoSourceStability` applied to C_λ with
      `app_wp_homotopy`, but this uses Assumption 2.2 for C_λ, which no clause states (Findings 2).
    
    Verdict: faithful with representation choices.
    
    The earlier reading (`readings/g4_out.md`, Findings 1–2) raised two points, both now resolved:
    - The existential τ₀ and K are now universal over valid pairs, at L′ and α_*. The threshold
      is τ*_stab itself and the radius is 1/(2√C_stab L_hom).
    - All-data `GridWP` is now per-datum `GridWPAt`.
    Its Finding 2 (the uniform bound and uniqueness for every E_λ below τ*_stab with
    C_stab(L′, α_*)) is resolved except for the initial-value term above. The passage has not
    changed since `0f005307` apart from the index ranges written out in A.3. The docstring matches
    the term and cites correct numbers (Lemma A.1, Proposition 3.5, Theorem 3.6, Convention 3.1).
    It calls the quantified datum ξ₀, the name of the Assumption-2.2 datum in its hypotheses;
    these are distinct variables (ξ and ξ₀) in the term.

  The second reading, of the form recorded here:
  The passages are as in the earlier reading below the entry's first line.
  - B:lem:contstep (appendices.tex 566–574): if E_{λ₀} is well-posed in 𝒮_π for every
    square-integrable adapted source, then so is E_{λ₀+c}, for every
    c ∈ (0, min(c⋆, 1 − λ₀)]. Here c⋆ = ½(K⋆_stab L_hom)⁻¹ > 0 is independent of λ₀, and
    K⋆_stab is the square root of Proposition 3.5's uniform squared-estimate constant. The proof
    (575–617) applies Proposition 3.5 to two solutions driven by s¹, s² "with step (i)".
  - B:app:wp:
    - E_λ and 𝒢_lin (364–368) and L′ (384);
    - 386–387 and 401–405: Proposition 3.5 applies to and holds for every E_λ uniformly in λ,
      with L′, α_* and threshold τ*_stab, and each E_λ has at most one solution in 𝒮_π;
    - 519–520: 𝓘₀ is uniformly Lipschitz;
    - 534–545: the source norm, L_lin and L_hom.
  Proposition 3.5 (body.tex 472–485) bounds Dπ by C_stab(E|δX₀|² + E|ζ|² + 𝒫).

  The proposition has two parts.
  - Conjunct (0): there are functions τ_stab, C_stab with `TwoSourceStability`.
  - The main part holds for every such pair. On the enlarged basis, for n, m ≥ 1 and T > 0,
    under joint Borel measurability, Assumptions 2.2–2.5 and rank G = min(m, n), set
    τ*_stab = τ_stab(L′, T, ‖G‖, c_G, min(1, α), β₁, β₂, rank) and K = √C_stab at the same
    arguments, with L_lin and L_hom as printed. Then:
    - (a) τ*_stab > 0 and L_hom > 0;
    - on every grid N ≥ 1 with Convention 3.1 (for C, with L) and T/N < τ*_stab, with
      C_λ = (1 − λ)·lin + λ·C:
      - (b) for every λ ∈ [0, 1], any Θ, Θ′ ∈ 𝒮_π solving E_λ with sources s, s′ satisfy
        Dπ(Θ, Θ′) ≤ K²(∑ₐ E|X_{a,0} − X′_{a,0}|² + E|ζ′ − ζ|² + 𝒫(s′ − s)). There is no
        equal-initial-value hypothesis.
      - (c) for every λ ∈ [0, 1], every c with 0 < c ≤ 1 − λ and 2K L_hom c ≤ 1, and every
        square-integrable ℱ₀-measurable ξ, `GridWPAt` of E_λ at ξ implies `GridWPAt` of
        E_{λ+c} at ξ.

  Representation choices are as in the earlier reading below the entry's first line:
  - K⋆_stab is √C_stab for every pair valid in the two-source form the proof applies.
  - The threshold is τ*_stab of step (i).
  - c ≤ c⋆ is encoded as 2K L_hom c ≤ 1, with c⋆ = ∞ at K = 0, and "c⋆ > 0" is L_hom > 0.
  - Well-posed is the per-datum `GridWPAt`, with uniqueness up to Dπ = 0.
  - The Lipschitz bound is used in squared form, with ‖s‖²_src = 𝒫 + E|ζ|² and η inside γ.
  - Convention 3.1 is imposed for C with L.

  Broader than printed, each with the printed claim as an instance:
  - The threshold is τ*_stab, not τ_wp.
  - The datum is every ξ.
  - The statement holds for every valid pair.
  - (b) applies to two arbitrary sources and two arbitrary initial values.

  Coverage:
  - (b) with s = 0 for an exact solution Θ of E_λ is Proposition 3.5 for E_λ, with its
    initial-value term, at L′ and α_* below τ*_stab and uniformly in λ (386–387, 401–404).
  - (b) with s = s′ and X₀ = X′₀ a.s. gives at most one solution of E_λ for a given datum and
    source (404–405).
  - (b) with X₀ = X′₀ a.s. is the source-Lipschitz bound of 𝓘_λ with constant K⋆_stab that
    Lemma A.1 uses (580–582), and at λ = 0 it is 519–520.
  - (c) is Lemma A.1.
  Lines 386–387, 401–405, 519–520 and 566–574 are now covered in full.

  Docstrings:
  - The declaration's docstring matches the term: "the estimate of Proposition 3.5 with
    K⋆_stab², Dπ ≤ K⋆_stab²(E|X₀ − X₀′|² + E|ζ′ − ζ|² + 𝒫(s′ − s)) for any two of its
    solutions", and "every square-integrable ℱ₀-measurable datum ξ". The quantified datum is now
    ξ, distinct from the Assumption-2.2 datum ξ₀ of the hypotheses.
  - The module docstring of `AppA.lean` now defines well-posedness at an initial datum and
    distinguishes `GridWP` (every datum) from `GridWPAt` (one datum).
  - All numbers cited (Lemma A.1, Proposition 3.5, Theorem 3.6, Convention 3.1) are those of
    `3abc637a`.

  Verdict: faithful with representation choices.

  What changed since the earlier reading below the entry's first line:
  - Conjunct (b) dropped the hypothesis X₀ = X′₀ a.s. and gained the term
    K²·∑ₐ E|X_{a,0} − X′_{a,0}|².
  - The docstring names the quantified datum ξ.
  - The module docstring describes `GridWPAt`.
  My earlier Finding 2 is resolved: the initial-value term of Proposition 3.5 for E_λ was
  missing, and Assumption 2.2 for C_λ is no longer needed for the coverage. My earlier Finding
  4, on the lemma's datum name and the module docstring, is resolved. The scope note of
  B:lem:contstep still describes the old conjunct (Findings 2).
  <!-- spec-review: APosteriori.PaperSpec.lem_contstep ed839d34f480cba195e574da27d59958 by=claude-auditor source=B:lem:contstep@1290e246296bc15e6dc81410c411e634afe3645ae58a40e4b8b0015a3d8bd047 source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.lem_freezing_error` (`B:lem:freezing-error`). Reading at `3abc637a`.
  B:lem:freezing-error (appendices.tex 721–736): under Assumptions 2.2–2.3, for a solution
  Θ ∈ 𝒮 of (1.1) and ω(τ) < ∞, with the freezing defects δ_iψ(s) = ψ(s, Θ_s, μ_s) −
  ψ(t_i, Θ̌_i, μ̌_i) for ψ ∈ {b, σ, f} and δ_ih(s, e) = h(s, Θ_s⁻, e, μ_s⁻) − h(t_i, Θ̌_i, e, μ̌_i)
  for s ∈ [t_i, t_{i+1}): (B.2) Σ_i ∫_{t_i}^{t_{i+1}} E[|δ_ib|² + |δ_iσ|²_F + |δ_if|² + ‖δ_ih‖²] ds
  ≤ C(ω(τ)² + Reg(τ)); and (B.3) the auxiliary tuple Θ̄ of (5.4) satisfies
  max_{0≤i≤N} E|X̌_i − X̄_i|² + max_{0≤i≤N} E|Y̌_i − Ȳ_i|² ≤ C(ω(τ)² + Reg(τ)); Θ̌ is the sampled
  tuple of Definition 5.2 and Θ̄ is defined in the proof of Proposition 5.5 (body.tex 792–810).
  The proposition: K of (L, T, freezeMoment), fixed first; on the enlarged basis, n, m ≥ 1, T > 0,
  under joint Borel measurability and Assumptions 2.2–2.3, for every solution in 𝒮 (with a
  representative γ of the jump coefficient): K < ∞, and for every N ≥ 1 with ω(T/N) < ∞,
  freezeSum ≤ K(ω(T/N)² + Reg(T/N)), the coefficients along the sampled tuple are square
  integrable (EvalMemLp, which makes Θ̄ a candidate), and Dπ(Θ̌, Θ̄) ≤ K(ω(T/N)² + Reg(T/N)); Θ̄
  shares Θ̌'s integrands (Ž, Ǔ) and zero martingale, so this Dπ is the left side of (B.3).
  Representation choices: C as a function of L, T and the solution's moments, uniform in N; the
  freezing integral over closed cells (a null difference); ω and Reg in [0, ∞]; the square
  integrability of the sampled coefficients asserted (the passage presupposes it in speaking of
  Θ̄); n, m ≥ 1, T > 0 and joint Borel measurability standing. Changed since the earlier reading:
  only the index ranges of the maxima in (B.3). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_freezing_error ed839d34f480cba19f4664fd371e48fc by=claude-auditor source=B:lem:freezing-error@5177b8b4029ef990f88387c2be766258115e6ab27784d06f5d787be78d42c418 -->

* `APosteriori.PaperSpec.lem_kw` (`B:lem:kw`). Reading at `3abc637a`. B:lem:kw (body.tex
  415–435, Lemma 3.4; line 436 points to Appendix A.2): on the standing basis of §2.1 (125–135:
  usual augmentation of the filtration of W, N and an independent ℱ₀; ν σ-finite on a countably
  generated E) and the uniform grid tᵢ = iτ (313–316), every R ∈ L²(Ω, ℱ_{t_{i+1}}; ℝᵐ) with
  Eᵢ[R] = 0 decomposes uniquely as R = Z ΔWᵢ + ∫_E U(e) ΔÑᵢ(de) + ΔM with
  Z ∈ L²(Ω, ℱ_{tᵢ}; ℝ^{m×d}), U ∈ L²(Ω, ℱ_{tᵢ}; L²(ν; ℝᵐ)) and ΔM ∈ L²(Ω, ℱ_{t_{i+1}}; ℝᵐ)
  admissible (the three conditional identities of Definition 3.3 at step i); moreover
  Z = τ⁻¹Eᵢ[R ΔWᵢᵀ] and Eᵢ[⟨R, ∫a ΔÑᵢ⟩] = τ∫⟨U(e), a(e)⟩ν(de) for every square-integrable
  ℱ_{tᵢ}-measurable test integrand a. The proposition: for every probability space carrying a Lévy
  driver D = (W, N) and every 𝒢₀ independent of the driver's filtration, with Eᵢ given
  enlJoint 𝒢₀ D at iτ (the usual augmentation of the right-continuous version of t ↦ ℱᴰ_t ∨ 𝒢₀),
  every τ > 0, N, i < N and R = (R_c)_{c<m} with each R_c square integrable, strongly measurable at
  (i+1)τ and Eᵢ[R_c] = 0 a.s., there are rows Z_c : Ω → ℝᵈ, U_c : Ω → L²(ν) and ΔM_c : Ω → ℝ with
  (1) for each c, IsKWDecomp: Z_c, U_c square integrable and strongly measurable at iτ, ΔM_c square
  integrable, measurable at (i+1)τ and IsAdmissibleIncr at step i, and
  R_c = Σ_j Z_{c,j} ΔWᵢʲ + ∫U_c ΔÑᵢ + ΔM_c a.s.; (2) every other family (Z′, U′, ΔM′) with
  IsKWDecomp in each coordinate agrees with it a.s., coordinatewise; (3) Z_{c,j} = τ⁻¹Eᵢ[R_c ΔWᵢʲ]
  a.s.; (4) Eᵢ[R_c ∫a ΔÑᵢ] = τ∫U_c a dν a.s. for every c and every a : Ω → L²(ν; ℝ) square
  integrable and strongly measurable at iτ. These are exactly the lemma's assertions: existence,
  uniqueness, the formula for Z and the weak identity for U. Representation choices: coordinatewise
  encoding (Z as m rows in ℝᵈ, U as m scalar profiles in L²(ν)); admissibility and the weak
  identity with scalar test integrands, equivalent to the printed matrix and inner-product forms
  (apply the vector identity at a = a_c e_c; conversely sum the coordinate identities over c);
  ∫a ΔÑᵢ for a random a as the L²-extended cell increment (gridJump); τ and N free (T = Nτ), no
  horizon; uniqueness and the identities a.s.; "ΔM ∈ L²(Ω, ℱ_{t_{i+1}}; ℝᵐ) is admissible" as
  IsAdmissibleIncr, which now itself carries square integrability and ℱ_{t_{i+1}}-measurability
  (the memLp_ΔM and measurable_ΔM fields of IsKWDecomp repeat them). Finding that prompted the
  change (g3b: a fifth conjunct, that the weak identity determines U, printed at `0f005307` as "U
  characterised weakly" and not at `3abc637a`): resolved; the conjunct is gone and the proposition
  says what Lemma 3.4 says, no more. The docstring ("existence, uniqueness, the Brownian formula
  and the weak jump formula") matches the term, and the module docstring of `Sec3Projection.lean`
  no longer presents the determination of U as part of the lemma; the module docstring of the
  implementation file `APosteriori/Lemma34.lean` still does (Findings). Since `0f005307` the lemma
  is reflowed, "Here Z is explicit and U characterised weakly" became "Moreover", and "in the sense
  of Definition 3.3" is dropped (Definition 3.3 is still the only admissibility in force). Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_kw ed839d34f480cba14fd41885317f83a1 by=claude-auditor source=B:lem:kw@9dec910e6f1aeeb94c8ac44f9df2a54d22f30dc00abed76e7540ee8f1efca8c6 -->

* `APosteriori.PaperSpec.lem_law` (`B:lem:law`). Reading at `3abc637a`. B:lem:law (body.tex
  297–303, Lemma 2.6): for (Θ, μ), (Θ′, μ′) ∈ 𝒟_t, that is Θ, Θ′ ∈ L²(Ω, ℱ_t; ℋ) with μ = Law Θ,
  μ′ = Law Θ′ (Definition 2.1, 199–209), W₂(μ, μ′)² ≤ E[|δX|² + |δY|² + |δZ|²_F + ‖δU‖²_{L²(ν)}];
  and for X_T, X′_T ∈ L²(Ω, ℱ_T; ℝⁿ) (the difference notation, 227–231)
  W₂(Law X_T, Law X′_T)² ≤ E|δX_T|². The proposition is eq_coupling ∧ eq_couplingT of the
  well-posedness package: on every probability space, for every σ-finite ν on a countably
  generated E and all n, m, d, any two square-integrable Θ, Θ′ : Ω → ℋ satisfy
  W₂(lawP2 Θ, lawP2 Θ′)² ≤ ∫ (‖δX‖² + ‖δY‖² + ‖δZ‖² + ‖δU‖²) dP, the norms Euclidean, Frobenius
  (EuclideanSpace on Fin m × Fin d) and L²(ν; ℝᵐ); and any two square-integrable X, X′ : Ω → ℝⁿ
  satisfy W₂(lawP2 X, lawP2 X′)² ≤ ∫ ‖X − X′‖² dP. Representation choices: W₂ on P₂(ℋ) is that of
  the Hilbert norm (|x|² + |y|² + |z|²_F + ‖u‖²)^{1/2} (w2H: the infimum of the quadratic transport
  cost over couplings of the toL2 images), the norm whose square the printed right-hand side sums;
  W₂ on P₂(ℝⁿ) is the Euclidean one; lawP2 is the image law for square-integrable arguments.
  Broader only in hypotheses: no ℱ_t- or ℱ_T-measurability is required, so the printed lemma is
  the instance at pairs of 𝒟_t and at ℱ_T-measurable terminal states; the conclusions are the
  printed ones. Since `0f005307`: the terminal bound is now written at Law(X_T), Law(X′_T) instead
  of "W₂(ρ, ρ′)² ≤ E|δX_T|² for the induced terminal laws", and Definition 2.1 is shortened; the
  content is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_law ed839d34f480cba11d88c2de591e1934 by=claude-auditor source=B:lem:law@1abb623689df7584f955dd9b42aee4e7b17ab94585fcecb9e6317324f5f6cc52 -->

* `APosteriori.PaperSpec.prop_discerr` (`B:prop:discerr`). Reading at `3abc637a`.
  B:prop:discerr (body.tex 779–790): under Assumptions 2.2–2.5 and 5.4 on the standing basis, with
  Θ the unique continuous solution and Θπ the exact discrete Euler solution, for all sufficiently
  small τ, max_{0≤i≤N}(E|X_{t_i} − X^π_i|² + E|Y_{t_i} − Y^π_i|²) + Σ_{i<N} τ(E|Ž_i − Z^π_i|²_F +
  E‖Ǔ_i − U^π_i‖²) + E|M^π_N|² ≤ C(ω(τ)² + Reg(τ)). The proposition: τ₀ of (L, T, ‖G‖, c_G, α,
  β₁, β₂, compare m n) and K of these and of freezeMoment, fixed first; on the enlarged basis,
  n, m ≥ 1, T > 0, under joint Borel measurability, Assumptions 2.2–2.5 and CoeffTimeRegular, for
  every solution in 𝒮: τ₀ > 0, K < ∞, and for every N ≥ 1 with T/N < τ₀ and every exact discrete
  solution Θπ with X₀ = ξ₀ a.s., ofReal(discErr) ≤ K(ω(T/N)² + Reg(T/N)), discErr being the
  printed left side (one maximum over k ≤ N of the X and Y terms together, the cell averages of
  Definition 5.2 against the integrand state of Θπ, and Σ_c E|M^π_{c,N}|²). Representation
  choices: "sufficiently small τ" as T/N < τ₀ with τ₀ depending only on the structural data; C as
  K of the structural data and the moment, uniform in N and in Θπ (stronger than the unspecified
  printed C, as the proof through Theorem 4.1(ii) and Lemma B.1 gives); every solution in 𝒮 and
  every exact discrete solution for "the"; no Convention 3.1 hypothesis, as printed (Remark 3.2
  under Assumption 5.4); the right side in [0, ∞]. Changed since the earlier reading: only the
  index ranges of the maximum and the sum. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_discerr ed839d34f480cba132a5e7c9e3893f92 by=claude-auditor source=B:prop:discerr@a08336bf5a7df90fb34b8fe94cc9102a2cc5dfd61b0d911e2d19b7a263e4bc1b -->

* `APosteriori.PaperSpec.prop_pert` (`B:intro:contributions`, `B:prop:pert`). Reading at
  `3abc637a`. B:prop:pert (body.tex 472–485, with its data at 446–470): under Assumptions
  2.2–2.5, with Θπ the exact discrete solution and Θ' ∈ 𝒮_π a perturbed discrete solution of
  (3.3)–(3.4) (coefficients at the nodes along Θ' at its own law μ'_i = Law(X'_i, Y'_i, Z'_i,
  U'_i); square-integrable F_{t_i}-measurable χ_i ∈ ℝⁿ, γ_i ∈ ℝ^{n×d}, η_i ∈ L²(ν; ℝⁿ), φ_i ∈ ℝᵐ;
  ζ ∈ L²(Ω, F_T; ℝᵐ)), there are τ_stab > 0 and C_stab < ∞, depending only on L, T, ‖G‖, c_G, α,
  β₁, β₂ and the rank case, such that for all τ < τ_stab the left side of (3.5),
  max_{0≤i≤N} E|δX_i|² + max_{0≤i≤N} E|δY_i|² + Σ_{i<N} τ(E|δZ_i|²_F + E‖δU_i‖²) + E|δM_N|²
  with δ = Θπ − Θ', is at most C_stab(E|δX₀|² + E|ζ|² + 𝒫),
  𝒫 = Σ_{i<N} τE[|χ_i|² + |γ_i|²_F + ‖η_i‖² + |φ_i|²]. B:intro:contributions (110–111): "We also
  establish discrete perturbation stability" names this proposition. The proposition: τ_stab and
  C_stab are functions of (L, T, ‖G‖, s_min(G)⁻², α, β₁, β₂, compare m n), fixed before the model;
  on the enlarged basis, n, m ≥ 1, T > 0, under the joint Borel measurability of §2.2 and
  Assumptions 2.2, 2.3, 2.4 (rank G = min(m, n)) and 2.5: τ_stab > 0 at these data, and for every
  N ≥ 1 with Convention31 at N (same L, G, β₁, β₂) and T/N < τ_stab, every exact solution Θπ
  (IsScheme, Follows, X₀ = ξ₀ a.s.), all HVecPert data and every Θ' ∈ 𝒮_π with IsPerturbedScheme
  and Follows: Dπ(Θπ, Θ') ≤ C_stab(Σ_a E|δX_{a,0}|² + Σ_c E|ζ_c|² + Σ_i τ(Σ_a E|χ_{a,i}|² +
  Σ_a E‖(γ, η)_{a,i}‖² + Σ_c E|φ_{c,i}|²)), which is (3.5) since ‖(γ_{a·}, η_a)‖² =
  |γ_{a·}|² + ‖η_a‖²_{L²(ν)}. Representation choices: constants as functions quantified first;
  the rank case as compare m n; "the exact discrete solution" as every exact solution (uniqueness
  is Theorem 3.6); the coefficients of Θ' through Follows; Convention 3.1 as a per-grid hypothesis
  with the constants of the assumptions. The proposition assumes Convention 3.1, which
  Proposition 3.5 does not cite: the convention is standing for the discrete scheme ("The
  discrete scheme uses fixed pointwise Borel representatives …", 338–340), and without it the
  node inequalities are unavailable (Assumptions 2.3 and 2.5 hold only dt-a.e.); identifying its
  grid-independent constants with L, β₁, β₂ is Remark 3.2's construction (L enlarged to L̂ if
  needed) and is what lets the constants depend on the printed list. The contributions sentence
  asks nothing more. Changed since the earlier reading: the perturbed scheme is restated as a
  "perturbed discrete solution" with its evaluation written out (same content); Convention 3.1 no
  longer says that "the discrete stability, well-posedness and a posteriori results" use the
  representatives, only that "the discrete scheme uses" them, so the link to Proposition 3.5 is
  now implicit (Findings 4). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba14c3c357584d16cb7 by=claude-auditor source=B:prop:pert@d0f6ae4d269470477b5874062245e988d3ed808b0cfde269ef26f5dc4b0e0a2b source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce -->

* `APosteriori.PaperSpec.prop_wp_exist` (`B:app:wp`). Reading at `3abc637a`. B:app:wp
  (appendices.tex 356–358, 368): "We prove the existence assertion of Theorem 3.6 by the standard
  continuation method", and "Three facts give well-posedness of E₁ in 𝒮_π". Theorem 3.6 (body.tex
  489–494): under Assumptions 2.2–2.5 and Convention 3.1 there is τ₀ > 0 such that for every
  τ < τ₀ the Euler scheme (3.1)–(3.2) admits a unique solution in 𝒮_π. This clause is its
  existence half; the uniqueness half, by Proposition 3.5 with zero data, is `thm_wp`'s.
  The proposition assumes the enlarged basis (𝒢₀ independent of the driver's filtration),
  n, m ≥ 1, T > 0, jointly Borel C (§2.2), Assumptions 2.2–2.5 with L, α, β₁, β₂, and G of full
  rank. It states that there is τ₀ > 0 with the following property. For every N ≥ 1 with
  T/N < τ₀ at which Convention 3.1 holds (with L, β₁, β₂), there is Θπ ∈ 𝒮_π with X₀ = ξ₀ a.s.
  Θπ is adapted and square integrable with admissible M, and it solves the scheme with the
  coefficients evaluated at the nodes along its node states and their laws (`IsScheme` ∧
  `Follows C T`).
  Representation choices:
  - τ₀ is chosen after the model, which is the reading of "there is".
  - τ is T/N.
  - Convention 3.1 is imposed per grid with the assumptions' constants.
  - 𝒮_π is read as coordinatewise tuples with integrands in ℝᵈ ⊕₂ L²(ν). The Kunita–Watanabe
    decomposition is carried by the admissibility of M.
  Changes since the earlier reading: line numbers. Theorem 3.6's proof no longer prints "Reducing
  τ₀ if necessary gives both conclusions under a common grid restriction", which does not bear on
  the existence half. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_wp_exist ed839d34f480cba10cb10b350d73fffe by=claude-auditor source=B:app:wp@67773b0f8a1c441f92bb3376e0f3c6aecdcce10c733746eb57fb0b65a8c4b288 -->

* `APosteriori.PaperSpec.rem_cont_rate` (`B:abstract`, `B:intro:contributions`,
  `B:sec5:rate-condition`, `B:thm:cont`). Reading at `3abc637a`. B:thm:cont (body.tex 833–851):
  (5.5) as for thm_cont and, if in addition ω(τ) = O(τ^{1/2}) and Reg(τ) = O(τ) as τ ↓ 0, then for a
  possibly smaller τ₀ and a possibly larger C depending also on these regularity bounds,
  (c Eπ − Cτ)₊ ≤ Dc ≤ C(Eπ + τ) (5.6), with the c of (5.5). B:abstract (aposteriori_master.tex
  30–31): the remainder "is O(τ) when the coefficient time modulus is O(τ^{1/2}) and the solution
  has first-order path regularity". B:intro:contributions (113–115): "The remainder is O(τ)
  provided that both the coefficient time modulus is O(τ^{1/2}) and the path-regularity modulus is
  O(τ)". B:sec5:rate-condition (887–892): "The condition Reg(τ) = O(τ) in (5.6) is imposed
  separately", a hypothesis of the rate assertion; 888–891 discuss cited work (not formal);
  891–892 is prop_benchreg_moduli. The proposition: τ₀ of (L, T, ‖G‖, c_G, α, β₁, β₂,
  compare m n), c and K of these and of freezeMoment, and K_rate of these and of (K_ω, K_R), fixed
  first; for every model as in thm_cont and every solution in 𝒮: (a) τ₀ > 0, 0 < c ≤ K < ∞ and
  (5.5) for every N with T/N < τ₀ and every candidate; (b) for all K_ω, K_R ≥ 0, if eventually in
  N both ω(T/N) ≤ K_ω(T/N)^{1/2} and Reg(T/N) ≤ K_R·T/N, then c ≤ K_rate < ∞ and, eventually in N,
  every candidate Θ ∈ 𝒮_π has c Eπ − K_rate·T/N ≤ Dc ≤ K_rate(Eπ + T/N), with the same c.
  Representation choices: O(·) as an explicit constant, K_rate a function of it (the "possibly
  larger C"); both rate hypotheses along τ = T/N eventually in N (weaker than over real τ); "a
  possibly smaller τ₀" as an existential N₀ that may depend on all the data, which the theorem
  permits ("depending also on these regularity bounds"); (·)₊ as truncated subtraction; (a)
  restates (5.5) to fix the c that (b) reuses. "First-order path regularity" (abstract) is the
  hypothesis Reg(τ) = O(τ) itself (887–888). All four passages agree with (b); against B:abstract
  the candidate class is narrower, as for thm_cont (Findings 1). Changed since the earlier
  reading: the contributions sentence is split ("The remainder is O(τ) provided that both …") and
  the abstract says "is O(τ)" for "becomes O(τ)"; same content. Verdict: faithful with
  representation choices; NARROWER than B:abstract in the candidate class only (the printed prose
  overclaims).
  <!-- spec-review: APosteriori.PaperSpec.rem_cont_rate ed839d34f480cba187fef5dea0650d02 by=claude-auditor source=B:thm:cont@9967c19295e94fb2b87ed7c60296b15cf870c48282f70785dad1a75c207764ab source=B:abstract@b33298a864226e96d8c0e5b8e1c74deb868953df499d528a4dfd9266a0a079bd source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce source=B:sec5:rate-condition@20534db9a0426d2660bfd92fb2afabbd2e528f15cba74f8a740767b2bbe592a3 -->

* `APosteriori.PaperSpec.rem_exact_effectivity` (`B:rem:exact-effectivity`). Reading at
  `3abc637a`. B:rem:exact-effectivity (body.tex 953–968, Remark 6.1): on the scalar state-law
  affine benchmark of §6.1.1 (m = n = d = 1, G = 1: b = ā E X − β₁ Y, σ = σ₀ − β₁ Z,
  h(e) = h₀ − β₁ U(e), f = β₂ X + c̄ E X, g = X + Ḡ E X), a candidate that perturbs only Z and U by
  arbitrary square-integrable F_{t_i}-measurable integrands, with X, Y, M those of the exact
  discrete solution, has, with A = Σ_{i=0}^{N−1} τ E[|Ẑᵢ − Zᵢ^π|² + ‖Ûᵢ − Uᵢ^π‖²_{L²(ν)}],
  Dπ = A and Eπ = (1 + β₁²)A; the identity also holds with a deterministic mark-dependent jump
  profile h₀(e). (The ratio, base value and covariance-completed sentences are the sibling
  clauses; "The computation is in Appendix D.1" is a pointer.) The proposition: for every
  enlarged Lévy basis (𝒢₀ independent of the driver's filtration) with d = 1 and σ-finite ν on a
  countably generated E, every T and N ≥ 1 with T/N > 0, all real ā, c̄, Ḡ, β₁, β₂, σ₀ ∈ ℝ^{1×1},
  h₀ ∈ L²(ν) and ξ₀, every vector tuple Θπ over `levyL2GridDriversEnl` with `IsScheme`,
  `Follows (benchCoeffs ν 1 ā c̄ Ḡ β₁ β₂ σ₀ h₀) T` and X₀ = ξ₀ a.s., and every candidate Θ ∈ 𝒮_π
  (`HVecCand`: square-integrable adapted states, F_{t_i}-measurable square-integrable integrands
  in ℝ ⊕₂ L²(ν), admissible M) whose X, Y, M agree a.s. with those of Θπ at every node:
  `Dpi Θ Θπ = A` and `Epi = (1 + β₁²) A`, A = Σ_{i<N} (T/N) Σ_c E‖Ẑ_{c,i} − Z^π_{c,i}‖², the
  pair norm being |δZ|² + ‖δU‖²_{L²(ν)}. `benchCoeffs` at G = 1 is the printed coefficient list
  (G⁺G = 1, the law entering through the X-mean of the node-state law), and `Epi` reads b, σ, h, f
  along the candidate at its own node law, as Definition 3.7 does. Representation choices: the
  exact solution is a hypothesis, not constructed; "unchanged" is a.s. equality at every node;
  the mark-dependent profile is h₀ ∈ L²(ν) with ν arbitrary σ-finite (the single mark of Table 1
  is ν = ν(E)δ, h₀ constant). Broader than printed only in the data (horizon, ν, h₀, ā, c̄, Ḡ,
  β₁, β₂, σ₀ free, no admissibility hypothesis); the printed remark is an instance. Changed since
  the earlier reading: the sum in A now prints its range i = 0, …, N−1, which the Lean sum over
  `Fin N` already had; the passage is otherwise unchanged (it moved from 983–998). Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity ed839d34f480cba1d08f37c2799d963e by=claude-auditor source=B:rem:exact-effectivity@d02b39a21543af716db8f934daece687a9cc5951e4add9ff310afce2884b77da -->

* `APosteriori.PaperSpec.rem_exact_effectivity_base` (`B:rem:exact-effectivity`). Reading at
  `3abc637a`. B:rem:exact-effectivity (body.tex 962–963, in the remark of 953–968): at the base
  coefficients β₁ = 1 (Table 1, β₁ = β₂ = 1) the effectivity Dπ/Eπ of an integrand-only
  perturbation of the scalar state-law benchmark is 1/2, read under the preceding "whenever
  A > 0". The proposition takes the hypotheses of `rem_exact_effectivity` with β₁ = 1 (an exact
  discrete solution of `benchCoeffs ν 1 ā c̄ Ḡ 1 β₂ σ₀ h₀` with X₀ = ξ₀ a.s., a candidate with its
  X, Y, M a.s.) and A > 0, and concludes `Dpi / Epi = 1 / 2`; with Eπ = 2A > 0 the quotient is a
  genuine one, and A > 0 is needed since Lean's x/0 = 0. Representation choices: as for
  `rem_exact_effectivity`; "base coefficients" fixes only β₁ = 1, β₂ and the mean-field
  coefficients stay free, and "nonzero perturbation" is A > 0. Broader only in the data. Changed
  since the earlier reading: only the range of the sum in A is now printed. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_base ed839d34f480cba13326b23903dc49f9 by=claude-auditor source=B:rem:exact-effectivity@d02b39a21543af716db8f934daece687a9cc5951e4add9ff310afce2884b77da -->

* `APosteriori.PaperSpec.rem_exact_effectivity_driver` (`B:rem:exact-effectivity`). Reading at
  `3abc637a`. B:rem:exact-effectivity (body.tex 965–966): for covariance-completed increments the
  identity Dπ = A, Eπ = (1 + β₁²)A applies within the feature span on which the increment
  isometries hold. In context (§6.1.5, body.tex 1132–1158): the completed increments are
  conditionally centred, orthogonal to ΔWᵢ and satisfy the compensated-Poisson isometry for the
  full Lévy measure only for integrands in V_J = span{q₀, …, q_{J−1}}, and every jump coefficient,
  candidate U-field and scored integrand lies in V_J. The proposition: for every probability space,
  σ-finite ν on a countably generated E, filtration ℱ, T and N ≥ 1, and every `HGridDrivers`
  family D on ℝ ⊕₂ L²(ν) (monotone node σ-algebras, at each node a continuous linear increment
  map on the square-integrable F_i-measurable integrands with ‖Iᵢ U‖² = τ‖U‖², values
  F_{i+1}-measurable and orthogonal to F_i-measurable L² variables; τ > 0 is part of the
  structure) with D.τ = T/N, T ≥ 0 and node σ-algebras inside ℱ at the nodes: for an exact
  discrete solution of the scalar benchmark (any ā, c̄, Ḡ, β₁, β₂, σ₀, h₀ ∈ L²(ν)) with X₀ = ξ₀
  a.s. and a candidate with its X, Y, M a.s., `Dpi = A` and `Epi = (1 + β₁²) A`. Representation
  choices: "isometries hold within the feature span" is read as an increment family whose
  integrand space is a whole L²(ν); the covariance-completed case is an instance only through an
  isometric identification of V_J (Gram ΛI) with L²(ν') for a J-atom mark measure ν', carrying
  h₀χ_∞ and the candidate's U-fields with it, and that identification is not formalised; the
  hypotheses T ≥ 0 and `LeFiltration ℱ T` restrict nothing (τ > 0 forces T > 0, and ℱ ≡ the
  ambient σ-algebra satisfies the second; the conclusion does not mention ℱ). Broader: any such
  drivers, the Lévy grid drivers among them. Changed since the earlier reading: only the range of
  the sum in A is now printed. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_driver ed839d34f480cba1eb5bbcae4a8e7f03 by=claude-auditor source=B:rem:exact-effectivity@d02b39a21543af716db8f934daece687a9cc5951e4add9ff310afce2884b77da -->

* `APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr` (`B:fig:matched`,
  `B:rem:exact-effectivity`). Reading at `3abc637a`. B:rem:exact-effectivity (body.tex 961–962):
  for the integrand-only perturbation of the scalar state-law benchmark, Dπ/Eπ = (1 + β₁²)⁻¹
  whenever A > 0. B:fig:matched (body.tex 1677–1680, Figure 3 caption): the plotted integrand
  effectivity at matched measured error d = 10⁻³ and N = 160 is compared with the population
  prediction (1 + β₁²)⁻¹, and the three integrand markers (Z, U_∥, U_⊥) overlap near their common
  predicted values; the setting (§7.1.7, body.tex 1636–1657) is the continuous-mark benchmark
  (E = [0, 1], ν = Λ de, h(e) = h₀χ(e) − β₁U(e)) with β₂ = 1 and β₁ ∈ {0.3, 1, 2}; seeds, bars
  and the matched calibration describe the plot. The proposition: under the hypotheses of
  `rem_exact_effectivity` (any T, N, σ-finite ν, h₀ ∈ L²(ν), real parameters; Θπ an exact
  discrete solution with X₀ = ξ₀ a.s.; Θ with Θπ's X, Y, M a.s.) and A > 0, Eπ > 0 and
  Dπ/Eπ = 1/(1 + β₁²). Representation choices: as for `rem_exact_effectivity`; the continuous-mark
  benchmark of Figure 3 is the instance ν = Λ de, h₀χ ∈ L²(Λ de); "population prediction" is the
  population Dπ, Eπ of the statement, the Monte Carlo estimates being figure content; the identity
  holds on every grid, so at N = 160, for each plotted β₁ and for each integrand direction, which
  is the "common predicted value". Broader only in the data. Changed since the earlier reading:
  the remark's A now prints its sum range; the caption is unchanged (moved from 1707–1710).
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr ed839d34f480cba18513cc687a8742c2 by=claude-auditor source=B:rem:exact-effectivity@d02b39a21543af716db8f934daece687a9cc5951e4add9ff310afce2884b77da source=B:fig:matched@2b6868ddca81fb515980a4771026581d502e0f860070d00a630a391e08fb4ec9 -->

* `APosteriori.PaperSpec.rem_joint_admiss` (`B:ass:offdiag`, `B:macros:apocert`,
  `B:rem:direct-benchmark-mono`, `B:sec9:omega-zero`, `B:subsec:benchmark-protocol`). Reading at
  `3abc637a`. The proposition: over every filtered probability space and σ-finite ν on a countably
  generated E, for n, m ≥ 1, any d, T > 0, G of full rank, any ā, c̄, σ₀, h₀, β₁ > 0, β₂ ≥ 0 (β₂ > 0
  when n < m), Ḡ ≥ 0 and ā²c_G/4 < (β₂ + c̄)β₁ (c_G = s_min(G)⁻²), with C = benchCoeffs, λ the
  smallest eigenvalue of [[β₂ + c̄, −ā√c_G/2], [−ā√c_G/2, β₁]] and L = max{β₁‖G‖, β₂‖G‖, |ā| +
  |c̄|‖G‖, ‖G‖max{1, |Ḡ|}}: λ > 0; Assumption 2.3 with L; Assumption 2.5 with G, α = 1, min(β₁, λ),
  min(β₂, λ); Convention31 for every N with G, L, min(β₁, λ), min(β₂, λ); Assumption C.1 with L_μ =
  L; and timeModulus T C τ = 0 for every τ. B:rem:direct-benchmark-mono (appendices.tex 1011–1055,
  Remark D.1): λ_min > 0 under the determinant condition (1020–1022), Assumption 2.5 with β̂ᵢ =
  min{βᵢ, λ_min}, α = 1 (1031–1037), Assumption 2.3 with the printed L (1039–1044), C.1 with L_μ = L
  (1045–1047), "Time independence gives Convention 3.1 at every node and ω ≡ 0" (1048); the
  proposition states each with exactly the printed constants. It adds β₂ ≥ 0 (β₂ > 0 if n < m) and Ḡ
  ≥ 0, which the remark does not print but without which β̂₂ is not admissible or the terminal
  pairing E|GδX_T|² + Ḡ|G𝔼δX_T|² does not give α = 1; every reported setting meets them.
  B:subsec:benchmark-protocol (body.tex 915–925): the benchmark lies in the β₁ > 0 branch; the four
  groups of settings (β = 1; β = 2 and 0.3; the three rank regimes; σ₀ = 0) each satisfy Assumption
  2.5 through Remark D.1's 2×2 condition at their own c_G, with the β̂ᵢ and α = 1 (923–925). The
  Assumption 2.5 conjunct is this for every setting meeting the determinant condition; β̂₁ = min(β₁,
  λ) > 0 is the β₁ > 0 branch; σ₀ = 0 is covered by the quantifier over σ₀; that each setting meets
  the condition is `tab_certcard_scalar` and `tab_certcard_rank_geometry`. B:ass:offdiag
  (appendices.tex 792–801): the AssumptionC1 conjunct is the last sentence for the linear family
  (and, through h₀ ∈ L²(ν), for §§6.1.4–6.1.6), stated only in the admissible range although the
  bound needs none of it; no printed instance is lost. B:sec9:omega-zero (body.tex 1556 from column
  36 to 1557): "Here ω ≡ 0 because the coefficients are time independent", for the linear benchmark
  of Figure 2(a); the last conjunct gives ω ≡ 0 on the admissible range, which contains the base
  setting ("because" is `rem_omega_independent`). B:macros:apocert (results-macros.tex 3–8): line 5,
  apocert.G = 1, the α column of the former Table 10, is printed nowhere at 3abc637a; the
  proposition's α = 1 is the literal α = 1 of body.tex 925 and appendices.tex 1035; the coupling 0.2
  and β ∈ {1, 2, 0.3} of lines 3 and 6–8 are values of its quantified parameters. Representation
  choices: general n, m, d, ν, T, σ₀, h₀ ∈ L²(ν), the reported settings instances; Convention 3.1 as
  Convention31 (nodes i < N), its "every node" at full strength (t_N = T included) being
  `rem_joint_admiss_every_t`; ω as timeModulus on [0, T] for every real τ; the remark's intermediate
  bounds are proof steps. The docstring matches the term and quotes the current sentences. Change
  since the reading at 0f005307: B:conv:nodewise no longer names this declaration; every other
  passage (same digests) and the statement are unchanged. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_joint_admiss ed839d34f480cba15c4b620485a8780d by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:rem:direct-benchmark-mono@7c9c3c0b490da0f10d97891ed0afc875209fa9446ca82866d8d733ca52c464de source=B:subsec:benchmark-protocol@2ff6a824d93ef8e32798bcc86626d2de3c7f93c0f45a4b63455e41c7e9c9a167 source=B:sec9:omega-zero@32424df7145483d81377a67f7e295b2b6f0dfc4aaa0b294415e91ed3a65d46fd source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 -->

* `APosteriori.PaperSpec.rem_joint_admiss_every_t` (`B:conv:nodewise`). Reading at `3abc637a`.
  B:conv:nodewise (body.tex 337–343), last sentence (341–342): "For the benchmark coefficients in
  this paper, the conditions hold for every t ∈ [0, T]", the conditions being the Lipschitz and
  monotonicity inequalities of the first sentence (the interior bounds of Assumptions 2.3 and 2.5)
  with grid-independent constants. This clause reads it for the linear benchmark of §6.1.1
  (body.tex 899–913: b = āG⁺G E X − β₁G*Y, σ = σ₀ − β₁G*Z, h = h₀ − β₁G*U, f = β₂GX + c̄G E X,
  g = GX + ḠG E X; reported settings ā = c̄ = Ḡ = 0.2 with β₁ = β₂ ∈ {1, 2, 0.3}, ā = c̄ = Ḡ = 0.15
  with β₁ = β₂ = 1 in the three rank regimes, and σ₀ = 0), with Remark D.1 (appendices.tex
  1011–1055): M = [[β₂ + c̄, −ā√c_G/2], [−ā√c_G/2, β₁]], "with positive diagonal entries, … positive
  definite precisely when (β₂ + c̄)β₁ > ā²c_G/4", Assumption 2.5 with β̂ᵢ = min(βᵢ, λ_min) and
  α = 1, Assumption 2.3 with L = max{β₁‖G‖, β₂‖G‖, |ā| + |c̄|‖G‖, ‖G‖max{1, |Ḡ|}}, and "Time
  independence gives Convention 3.1 at every node" (1048). The proposition: over every filtered
  probability space and σ-finite ν on a countably generated E, for n, m ≥ 1, any d, T > 0, G of
  full rank, β₁ > 0, β₂ ≥ 0 (β₂ > 0 when n < m), Ḡ ≥ 0, any ā, c̄, σ₀ ∈ ℝ^{n×d} and h₀ ∈ L²(ν; ℝⁿ)
  with ā²c_G/4 < (β₂ + c̄)β₁ (c_G = s_min(G)⁻²), benchCoeffs satisfies Assumption 2.3 with Remark
  D.1's L, Assumption 2.5 with G, α = 1, min(β₁, λ_min), min(β₂, λ_min) (λ_min the least
  eigenvalue of M), and LipInteriorAt with L and Mono27At with G and those β̂ᵢ at every
  t ∈ [0, T], T included. Representation choices: "the conditions" as the interior inequalities
  with one set of constants (Remark D.1's), hence grid-independent, the terminal halves coming with
  Assumptions 2.3 and 2.5; "the benchmark coefficients" as the family under parameter conditions
  that every reported setting meets (the rank-case matrices are not printed; the continuous-mark,
  infinite-activity and NIG benchmarks enter through h₀ and ν); E X as the state mean of the law
  argument and the terminal barycentre; ν, T, n, m, d, σ₀, h₀ general. The parameter hypotheses
  left are those Remark D.1's conclusion needs: β₁ > 0 with the determinant condition gives the
  positive diagonal (β₂ + c̄ > 0) and λ_min > 0; β₂ ≥ 0, and β₂ > 0 when m > n, are the sign
  conditions of Assumption 2.5 on β̂₂; Ḡ ≥ 0 is needed for α = 1 (the terminal pairing is
  E|GδX_T|² + Ḡ|G EδX_T|²). None excludes a reported setting. Finding that prompted the change
  (g3a: c̄ ≥ 0, printed nowhere and unused by Remark D.1): resolved; the hypothesis is gone, and
  c̄ < 0 is covered whenever the determinant condition holds, as the remark reads. The docstring
  matches the term ("β₂, Ḡ ≥ 0 (β₂ > 0 when n < m)", the determinant condition, "the constants L,
  λ_min of Remark D.1"); its numbers (§6.1.1, Remark D.1, Assumptions 2.3 and 2.5) are those of
  `3abc637a`. Since `0f005307` the sentence says "the conditions" where it said "the hypotheses".
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_joint_admiss_every_t ed839d34f480cba189f2b9369017bdfd by=claude-auditor source=B:conv:nodewise@fda60d1a384d76dde96ad173bc3450289970becac7d1073d4bc0762ea782897e -->

* `APosteriori.PaperSpec.rem_nodewise_choices_model` (`B:rem:nodewise`). Reading at `3abc637a`.
  B:rem:nodewise, lines 369–371: "This modification leaves the continuous model unchanged but fixes
  the pointwise coefficients used by the Euler scheme"; the modification is the redefinition by the
  linear maps on the exceptional null set (351–363), the coefficients unchanged off it and g, which
  has no time argument, untouched. The proposition: on the enlarged basis, for T > 0, every L, C, C′
  and S with volume S = 0 and AgreeOff S C C′ (b, σ, h, f equal at every t ∉ S, θ, μ; the same g), C
  and C′ jointly Borel, C with the origin values of Assumption 2.2 and Assumption 2.3 (L): for every
  ξ₀ and every (X, Y, Z, U), ContinuousSolution for C iff for C′ (a solution of (1.1) in 𝒮).
  Representation choices: "the continuous model" is the solution set in 𝒮 from every initial datum;
  the proposition is about any jointly Borel C′ agreeing with C off any null S, so broader than the
  printed modification, which is an instance through agreeOff_redefineOn and the joint Borel
  measurability given by `rem_nodewise_redefined_hypotheses` (S measurable); only part of the
  standing assumptions is required of C. "But fixes the pointwise coefficients used by the Euler
  scheme" has no clause: it says the scheme evaluates the redefined representatives at the nodes,
  which is how the discrete statements read them (Follows and Convention31 at redefineOn), and if
  "fixes" is read as "repairs", its content is `rem_nodewise_redefine_exceptional`. The docstring
  matches the term. Change since the reading at 0f005307: "Changing representatives on the
  exceptional set leaves the continuous model unchanged but may change the Euler scheme" became the
  sentence above; the old general wording (any change of representatives) is now one modification,
  still an instance; the "may change" half (formerly `rem_nodewise_choices_scheme`) is not printed.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_choices_model ed839d34f480cba1f6681d54d7726364 by=claude-auditor source=B:rem:nodewise@a615a58d81adc6dd51d0b866c77c20db72ede82ba82b5f8d8ce559a4a8e2e2fd -->

* `APosteriori.PaperSpec.rem_nodewise_linear_Lhat` (`B:rem:nodewise`). Reading at `3abc637a`.
  B:rem:nodewise, lines 351–368: the maps (b, σ, h, f) = (−β₁Gᵀy, −β₁Gᵀz, −β₁Gᵀu, β₂Gx) at θ = (x,
  y, z, u) ∈ ℋ "satisfy the interior monotonicity inequality with equality and the Lipschitz bound
  with L̂ := max{L, β₁‖G‖, β₂‖G‖}" (364–368), β₁, β₂ ≥ 0 being Assumption 2.5's constants and ‖G‖
  the operator norm of Assumption 2.4. The proposition: for every mark space and measure ν, all n,
  m, d, G, L, t, β₁, β₂ ≥ 0, θ, θ′ ∈ ℋ and laws μ, μ′, with C = linearGenerator G β₁ β₂ (Gᵀ the
  adjoint of G on each channel; time and law ignored): |δb| + |δσ|_F + ‖δh‖_{L²(ν)} + |δf| ≤
  L̂(|δx| + |δy| + |δz|_F + ‖δu‖_{L²(ν)}), and pairing27 (the integrand of the left side of (2.7),
  its jump term ∫⟨δh(e), Gᵀδu(e)⟩ν(de)) equals −β₁(|Gᵀδy|² + |Gᵀδz|²_F + ‖Gᵀδu‖²) − β₂|Gδx|².
  Representation choices: both hold pointwise at every time, point and pair of laws (the identity
  of the integrand gives the equality of the expectations for square-integrable inputs); the W₂
  term of Assumption 2.3 is dropped, which strengthens the bound, the maps ignoring the law. The
  docstring matches the term. Change since the reading at 0f005307: "These linear, law-independent
  maps" became "These maps"; linearity and law independence were never conjuncts (linearGenerator
  carries them). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_linear_Lhat ed839d34f480cba198691262a157ba77 by=claude-auditor source=B:rem:nodewise@a615a58d81adc6dd51d0b866c77c20db72ede82ba82b5f8d8ce559a4a8e2e2fd -->

* `APosteriori.PaperSpec.rem_nodewise_redefine_exceptional` (`B:rem:nodewise`). Reading at
  `3abc637a`. B:rem:nodewise (body.tex 345–372), second paragraph (351–371): without Assumption 5.4,
  define the coefficients on the exceptional time set (the null set of §2.3, lines 215–216, off
  which the a.e. interior conditions hold for every pair of 𝒟_t) by (b, σ, h, f) := (−β₁Gᵀy, −β₁Gᵀz,
  −β₁Gᵀu, β₂Gx); these maps meet the interior monotonicity inequality with equality and the
  Lipschitz bound with L̂ = max{L, β₁‖G‖, β₂‖G‖} (364–368); "The discrete constants and mesh
  restrictions then use L̂ in place of L" (369). Read with Convention 3.1, the redefined
  representatives satisfy the node inequalities with L̂ on every grid. The proposition: on the
  enlarged basis, for n, m ≥ 1 and T > 0, under joint Borel measurability and Assumptions 2.2, 2.3
  (L), the rank condition and 2.5 (G, α, β₁, β₂): (a) some measurable Lebesgue-null S ⊆ [0, T] has
  LipInteriorAt (L) and Mono27At (G, β₁, β₂) at every t ∈ [0, T] off S; (b) for every such S and
  every N, redefineOn C S G β₁ β₂ (the linear maps of linearGenerator at t ∈ S, C at t ∉ S, the same
  g) satisfies Convention31 with L̂ = max(L, β₁‖G‖, β₂‖G‖) (‖G‖ the operator norm) and G, β₁, β₂.
  Representation choices: "the exceptional time set" is any measurable null S ⊆ [0, T] off which the
  conditions hold, not a minimal one (measurability is not printed; it keeps the representatives
  Borel, as Convention 3.1 asks, a null set lying in a Borel null set); one L̂ for every N is the
  convention's "grid-independent constants"; the standing assumptions are in force. The sentence of
  line 369 is this clause together with `rem_nodewise_redefined_hypotheses`. The docstring matches
  the term. Change since the reading at 0f005307: "The resulting nodewise bounds are uniform in the
  grid" is no longer printed (the convention carries "grid-independent constants") and "all discrete
  constants" became "The discrete constants"; the sentence that reading found uncovered is now
  `rem_nodewise_redefined_hypotheses`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_redefine_exceptional ed839d34f480cba157a4c59d05392164 by=claude-auditor source=B:rem:nodewise@a615a58d81adc6dd51d0b866c77c20db72ede82ba82b5f8d8ce559a4a8e2e2fd -->

* `APosteriori.PaperSpec.rem_nodewise_redefined_hypotheses` (`B:rem:nodewise`). Reading at
  `3abc637a`. B:rem:nodewise, line 369: "The discrete constants and mesh restrictions then use L̂ in
  place of L", after the redefinition on the exceptional set (351–368): the discrete results
  (Proposition 3.5 and Theorems 3.6 and 4.1, whose constants and mesh thresholds are functions of L,
  T, ‖G‖, c_G, α, β₁, β₂) apply to the redefined coefficients with L̂. The proposition: on the
  enlarged basis, for n, m ≥ 1 and T > 0, under joint Borel measurability, Assumption 2.2 (ξ₀), 2.3
  (L), the rank condition and 2.5 (G, α, β₁, β₂), for every measurable Lebesgue-null S ⊆ [0, T],
  redefineOn C S G β₁ β₂ is jointly Borel and satisfies Assumption 2.2 with ξ₀, Assumption 2.3 with
  L̂ and Assumption 2.5 with G, α, β₁, β₂. Representation choices: "use L̂ in place of L" is read as
  "the redefined system meets the hypotheses of the discrete results with L̂"; the frozen prop_pert,
  thm_wp, thm_eff and thm_rel take joint Borel measurability, Assumptions 2.2 and 2.3 (L), the rank
  condition, Assumption 2.5 and Convention31 with the same L, so with
  `rem_nodewise_redefine_exceptional` they apply at L̂, the application being a composition, not a
  conjunct; S is any measurable null subset of [0, T] (broader); Assumption 2.3 with L̂ is the
  weaker form (it holds with L as well, S being null), L̂ being forced only at the nodes in S. The
  docstring matches the term and names the right results. Change since the reading at 0f005307: "all
  discrete constants" became "The discrete constants" and the preceding "The resulting nodewise
  bounds are uniform in the grid" is gone; nothing in this clause depends on them. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_redefined_hypotheses ed839d34f480cba13b271198e039aa62 by=claude-auditor source=B:rem:nodewise@a615a58d81adc6dd51d0b866c77c20db72ede82ba82b5f8d8ce559a4a8e2e2fd -->

* `APosteriori.PaperSpec.rem_nodewise_regular` (`B:rem:nodewise`). Reading at `3abc637a`.
  B:rem:nodewise (body.tex 345–372, Remark 3.2), first paragraph (346–349): under Assumption 5.4
  (ω(τ) → 0, ω the growth-weighted time modulus (5.3), lines 762–771), continuity in that norm
  extends the structural inequalities (the interior Lipschitz bound of Assumption 2.3 and the
  interior inequality of Assumption 2.5, which hold off the exceptional null set of §2.3) to every t
  < T; "take s ↓ t outside the exceptional null set, using ℱ_t ⊆ ℱ_s" is a proof step; so Convention
  3.1 holds at every coefficient evaluation time tᵢ < T. The standing Assumptions 2.2–2.5, imposed
  on the enlarged basis (line 135), are in force. The proposition: on the enlarged basis (a Lévy
  driver with an independent 𝒢₀), for n, m ≥ 1, T > 0 and all L, α, β₁, β₂, G, C, ξ₀ with joint
  Borel measurability, Assumption 2.2, Assumption 2.3 (L), rank G = min(m, n), Assumption 2.5 (G, α,
  β₁, β₂) and CoeffTimeRegular T C (Assumption 5.4 with s, t ∈ [0, T]): LipInteriorAt (L) and
  Mono27At (G, β₁, β₂) at every t ∈ [0, T), and Convention31 with the same G, L, β₁, β₂ for every N.
  Representation choices: the standing assumptions are hypotheses (Assumption 2.2, the rank
  condition and the terminal halves are not used by the argument); the node constants are the
  assumptions' own, one set for every grid, which is the "grid-independent constants" Convention 3.1
  now asks for; "every coefficient evaluation time tᵢ < T" is the nodes i < N. The docstring
  describes the first conjunct only; the second (Convention31 on every grid) is the paragraph's last
  sentence. Change since the reading at 0f005307: the paragraph is unchanged; Convention 3.1, which
  it invokes, was reworded ("chosen so that the Lipschitz and monotonicity inequalities hold at
  every grid node with grid-independent constants", formerly representatives "satisfying the
  relevant inequalities at every grid node, with constants uniform in the grid"), with the same
  content for this clause. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_regular ed839d34f480cba13dc0dec0db78cbd8 by=claude-auditor source=B:rem:nodewise@a615a58d81adc6dd51d0b866c77c20db72ede82ba82b5f8d8ce559a4a8e2e2fd -->

* `APosteriori.PaperSpec.sec2_predictable_jump` (`B:sec2:progressive`). Reading at `3abc637a`.
  B:sec2:progressive (body.tex 181 to 182, column 9): the end of the §2.2 sentence that writes the
  L²(ν; ℝⁿ)-valued jump coefficient through h(t, θ, μ)(e) = h(t, θ, e, μ) (175–180): "evaluation
  along (Θ⁻_s, μ⁻_s) yields a predictable L²(ν; ℝⁿ)-valued process". In force: h deterministic
  and jointly Borel on [0, T] × ℋ × P₂(ℋ) (174–175); Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s) and
  μ⁻_s = Law(Θ⁻_s) (142–144); X, Y càdlàg adapted and Z, U the fixed predictable representatives
  (146–147, 185–196); the law flows Borel, identities read dt-a.e. (147–150). The proposition has
  two conjuncts. (a) For every filtration ℱ on Ω, every T, every C with JointBorel (Borel on
  [0, T] × ℋ × P₂(ℋ), P₂(ℋ) with the W₂ topology of the Hilbert norm of ℋ), every predictable
  Θ : Ω → ℝ → ℋ (strongly measurable for the σ-algebra on ℝ × Ω generated by (r, ∞) × A,
  A ∈ ℱ_r, and (−∞, 0] × A, A ∈ ℱ₀) and every Borel ρ : ℝ → P₂(ℋ), the L²(ν; ℝⁿ)-valued process
  (ω, s) ↦ 1_{[0,T]}(s) h(s, Θ_s(ω), ρ_s) is predictable. (b) For every measure P, every T and
  every (X, Y, Z, U) in CadlagPredTuple (X, Y adapted with every path right-continuous with left
  limits, Z coordinatewise predictable, U marked-predictable, each of finite energy E∫₀ᵀ|·|²dt),
  the ℋ-valued process (ω, s) ↦ (X_{s−}, Y_{s−}, Z_s, U_s(ω, ·)) (U through its L²(ν) class) is
  predictable. The printed assertion is (a) at Θ := Θ⁻, predictable by (b), and
  ρ := s ↦ lawP2 P (Θ⁻_s), whose Borel measurability in exactly this type is the second conjunct
  of sec2_reps_flows (B:sec2:reps) and which is Law(Θ⁻_s) = μ⁻_s for a.e. s (its third conjunct);
  the composition is immediate and no premise is left unstated. Representation choices: processes
  indexed by ℝ, the horizon cut by an indicator (JointBorel speaks of [0, T] only); any filtration
  and, in (b), any measure; h as an L²(ν)-valued map (the pointwise representative plays no role);
  a general predictable tuple and Borel flow in (a); "càdlàg" for every path; the class of (b) asks
  E∫₀ᵀ|X_t|²dt < ∞ for X, Y, weaker than the sup_t E|X_t|² < ∞ of 𝒮 (187–196), so it contains
  every element of 𝒮 (the scope note calls these "the energy conditions of the class 𝒮"; they are
  implied by them, which only widens (b)). Broader than printed in its hypotheses only. Finding
  that prompted the change (g1b: the predictability of Θ⁻, printed at `0f005307` as "the
  predictable tuple Θ⁻", was stated by no clause): resolved by conjunct (b), the statement that
  reading proposed. The docstring and the module docstring describe the term (no longer "the
  predictable tuple" as a premise) and cite §2.2, its number at `3abc637a`. Since `0f005307` the
  sentence moved from §2.3 to the end of the §2.2 sentence on h and now names the law flow μ⁻;
  the sentence on the progressive measurability of b, σ, f along an admissible tuple is deleted.
  Verdict: faithful with representation choices (broader only in hypotheses).
  <!-- spec-review: APosteriori.PaperSpec.sec2_predictable_jump ed839d34f480cba1b795e450aeb9e4f1 by=claude-auditor source=B:sec2:progressive@731644f3dfefdebe533d054e815b934839cd4cadb621ba7849a82f282b41dff4 -->

* `APosteriori.PaperSpec.sec2_prp_enlargement` (`B:sec2:prp-enlargement`). Reading at
  `3abc637a`. B:sec2:prp-enlargement (body.tex 128–134): the intensity dt ν(de) is over a
  σ-finite, countably generated mark space, "so that L²(ν; ℝᵐ) is separable" (128–129); the
  filtration is the usual augmentation of that generated by W, N and an independent initial
  σ-algebra ℱ₀ (131–133), and "the resulting filtration retains the Brownian–Poisson predictable
  representation property" (133–134, citing Applebaum §5.3 and He–Wang–Yan Theorem 13.49). The
  proposition is sec2_separable ∧ sec2_prp of the well-posedness package: (i) for every σ-finite ν
  on a countably generated E and every j ≥ 1, L²(ν; ℝʲ) is a separable space; (ii) for every Lévy
  driver D (a d-dimensional Brownian motion and a Poisson random measure of intensity
  Lebesgue ⊗ ν, generating independent σ-algebras), every 𝒢₀ ≤ ℱ independent of the driver's
  natural filtration, d > 0 and T > 0, every real martingale M of enlJoint (the right-continuous
  version of t ↦ ℱ^{W,N}_t ∨ 𝒢₀, frozen before 0 and augmented by the P-null sets) with M_t ∈ L²
  for all t has a representing pair (Z, U) — Z predictable, U marked-predictable, both of finite
  energy and vanishing off [0, T] — with M_t = M_0 + ∫_0^t Z dW + ∫_0^t∫_E U dÑ a.s. for every
  t ∈ [0, T], and any two representing pairs differ by zero energy. The enlarged property is a
  conclusion, not a hypothesis. Representation choices: scalar martingales (an ℝᵐ martingale
  coordinatewise); martingales and filtration indexed by ℝ, the filtration frozen before 0;
  uniqueness of the integrands read as part of the property; integrands normalised to vanish off
  [0, T]; d ≥ 1, T > 0, and j ≥ 1 (j = 0 is the trivial space). Since `0f005307`: the passage now
  says the enlarged filtration "retains" the property and attaches the two citations to that
  sentence, where it cited them for the W, N filtration and added that independence of ℱ₀
  preserves the property; the mathematical content is unchanged (the clause proves the enlarged
  property itself). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_prp_enlargement ed839d34f480cba187f2154fa59d4c48 by=claude-auditor source=B:sec2:prp-enlargement@8d82c2178a06c558f8458567885e4f592e14bdf329d3aeca1b65171c5135c0c4 -->

* `APosteriori.PaperSpec.sec2_reps_flows` (`B:sec2:reps`). Reading at `3abc637a`. B:sec2:reps
  (body.tex 146–150): predictable representatives of Z and U are fixed in their L²(dt ⊗ dP) and
  L²(dt ⊗ dP ⊗ ν) classes; coefficient identities involving Z, U and the flows s ↦ μ_s = Law Θ_s
  and s ↦ μ⁻_s = Law Θ⁻_s (Θ⁻_s = (X_{s−}, Y_{s−}, Z_s, U_s), 142–143) are understood dt-a.e.;
  "those flows are Borel and the identities are independent of the chosen representatives"
  (citing Lemma A.1 of the well-posedness paper). The tuple is one of the class 𝒮 (185–197: X, Y
  càdlàg adapted with sup_t E|·|² < ∞, Z, U predictable of finite energy). This clause carries
  "those flows are Borel". The proposition: on every filtered probability space, for every
  (X, Y, Z, U) with CadlagPredTuple (X, Y adapted with every path càdlàg, Z predictable, U
  marked-predictable, every coordinate of finite E∫_0^T energy), s ↦ lawP2(Θ_s) and
  s ↦ lawP2(Θ⁻_s) (left limits by leftLimProc) are measurable from ℝ into P₂(ℋ) with the Borel
  σ-algebra of the Hilbert-norm W₂; for a.e. s ∈ [0, T] both are the image laws of Θ_s and Θ⁻_s;
  and μ_s = μ⁻_s for a.e. s ∈ [0, T]. Representation choices: the canonical flow lawP2 (the image
  law when the tuple is square integrable, δ₀ otherwise; the a.e. conjunct confines the default to
  a null set of times); every path càdlàg; finite dt ⊗ dP energy in place of the sup bound of 𝒮,
  a larger class; U marked-predictable by real coordinates for the L²(ν)-valued predictable U of
  H²_N; flows on all of ℝ. The a.e. agreement μ = μ⁻ is an extra conclusion the passage does not
  print (true for càdlàg tuples). Unchanged since `0f005307` (the passage text is identical).
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_reps_flows ed839d34f480cba11a2b3651abedff76 by=claude-auditor source=B:sec2:reps@5cc29a5881ba6f38411f092b216a560622064b5d09c8a2a4b49457b9778f8cd5 -->

* `APosteriori.PaperSpec.sec2_reps_invariant` (`B:sec2:reps`). Reading at `3abc637a`. B:sec2:reps
  (body.tex 146–150), as above; this clause carries "the identities are independent of the chosen
  representatives". The proposition: on every probability space, for every σ-finite ν on a
  countably generated E, all n, m, d, T, any X, Y, any Z, Z′ equal coordinatewise dP ⊗ dt-a.e. on
  Ω × [0, T], any U, U′ equal dP ⊗ dt ⊗ ν-a.e., any flows ρ, ρ′ : ℝ → P₂(ℋ) with
  ρ_s = Law(X_s, Y_s, Z_s, U_s) and ρ′_s = Law(X_s, Y_s, Z′_s, U′_s) for a.e. s ∈ [0, T], and any
  map ψ(s, θ, μ) into any type: ρ = ρ′ for a.e. s ∈ [0, T], and
  ψ(s, Θ_s(ω), ρ_s) = ψ(s, Θ′_s(ω), ρ′_s) for dP ⊗ dt-a.e. (ω, s) on Ω × [0, T]. Representation
  choices: broader than printed in its hypotheses (no predictability, càdlàg property, square
  integrability or Borel measurability of ρ; ψ arbitrary, so b, σ, h, f and every identity built
  from finitely many evaluations); the evaluations along Θ⁻, μ⁻ are the instance X := X₋, Y := Y₋,
  as the docstring says; "the chosen representatives" cover the version of the law flow as well as
  Z and U. Unchanged since `0f005307`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_reps_invariant ed839d34f480cba1abc25862f5a8ac4f by=claude-auditor source=B:sec2:reps@5cc29a5881ba6f38411f092b216a560622064b5d09c8a2a4b49457b9778f8cd5 -->

* `APosteriori.PaperSpec.sec2_state_law_eval` (`B:subsec:fulllaw`). Reading at `3abc637a`.
  B:subsec:fulllaw (body.tex 182 from column 10 to 183): "State-law dependence is recovered by
  restricting the interior law argument to Law(X_s), with the corresponding Wasserstein terms
  taken on P₂(ℝⁿ)"; in force are the coefficient maps of §2.2 (164–173): b, σ, h, f on
  [0, T] × ℋ × P₂(ℋ), g on ℝⁿ × P₂(ℝⁿ). Read: a state-law system has b̃, σ̃, h̃, f̃ on
  [0, T] × ℋ × P₂(ℝⁿ) and the same g, and is the full-tuple system ψ(t, θ, μ) = ψ̃(t, θ, μ^X), μ^X
  the X-marginal. This clause carries the restriction itself. The proposition: on every
  probability space, for every σ-finite ν on a countably generated E, all n, m, d, all state-law
  maps b̃, σ̃, h̃, f̃, g, every square-integrable Θ : Ω → ℋ, every t and every point θ ∈ ℋ:
  ψ(t, θ, Law Θ) = ψ̃(t, θ, Law X) for ψ ∈ {b, σ, h, f} of ofStateLaw, X the first component of Θ,
  and the lifted terminal function is g. Representation choices: the state-law system is the
  lifted record ofStateLaw (the state-law maps take the full point θ ∈ ℋ and a law on ℝⁿ); the law
  argument is read at the law of a square-integrable tuple, the case of every evaluation along a
  solution, a scheme or a candidate (off L² the default of lawP2 would break the identity); along
  Θ⁻ the restricted argument is Law(X_{s−}), equal to Law(X_s) for a.e. s. The clause name adds
  that the equations, schemes and residuals are those of the state-law system; that consequence
  is not a conjunct, it follows by rewriting each evaluation with this identity. Since
  `0f005307`: "every result below then holds with the Wasserstein terms defined on P₂(ℝⁿ)" is no
  longer printed; the restriction is unchanged, so this clause is still what the passage asks.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_eval ed839d34f480cba1b2c7d11aad21179a by=claude-auditor source=B:subsec:fulllaw@954a51cf2acb4862e83f5c5794e841471e40c76e32f81515db1602c5706f109e -->

* `APosteriori.PaperSpec.sec2_state_law_marginal` (`B:sec8:linear-benchmark`,
  `B:subsec:fulllaw`). Reading at `3abc637a`. Two passages. B:subsec:fulllaw (body.tex 182–183, as
  above). B:sec8:linear-benchmark (body.tex 899–913, §6.1.1): the benchmark coefficients over
  T = 1 with a single mark (899–906), G⁺G the orthogonal projector onto (ker G)^⊥ and every
  mean-field coupling through G (908–909), the reported settings (909–912), and "The mean field
  enters only through EX ∈ ℝⁿ, giving the state-law specialisation of §2.2" (912–913). The
  proposition: on every probability space, for every σ-finite ν on a countably generated E and all
  n, m, d: (1) W₂(μ^X, μ′^X) ≤ W₂(μ, μ′) for all μ, μ′ ∈ P₂(ℋ), the Euclidean W₂ on P₂(ℝⁿ) on the
  left and the Hilbert-norm W₂ on P₂(ℋ) on the right; (2) (Law Θ)^X = Law X for every
  square-integrable Θ; (3) δ₀^X = δ₀. Representation choices: the restriction to Law(X_s) is
  realised by the X-marginal margX, the image under θ = (x, y, z, u) ↦ x. It is a supporting fact
  for both passages: (2) is "restricting the interior law argument to Law(X_s)", (1) is what lets
  the Wasserstein terms be taken on P₂(ℝⁿ) with the same constants, (3) carries the origin of
  Assumption 2.2. The assertions themselves are carried by the sibling clauses
  (sec2_state_law_eval, _transfer and _mono for B:subsec:fulllaw; sec8_benchmark_state_law for the
  benchmark sentence, in which EX is the barycentre of μ^X). Neither passage asks of the marginal
  anything this proposition lacks or contradicts. Since `0f005307`: B:subsec:fulllaw no longer
  prints "every result below then holds"; the benchmark passage is unchanged (it moved from lines
  929–943). Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_marginal ed839d34f480cba1eb72b3b4ba22df78 by=claude-auditor source=B:subsec:fulllaw@954a51cf2acb4862e83f5c5794e841471e40c76e32f81515db1602c5706f109e source=B:sec8:linear-benchmark@23d2bcf301640e41ecc3ba4e893ca884a1a0cca0eece8756d8951217cbf9e214 -->

* `APosteriori.PaperSpec.sec2_state_law_mono` (`B:subsec:fulllaw`). Reading at `3abc637a`.
  B:subsec:fulllaw (body.tex 182–183, as above). For the monotonicity hypotheses, recovering the
  state-law case asks that their state-law forms (coefficients read at (Θ, Law X); the interior
  inequality of Assumption 2.5 has no Wasserstein term, so nothing else changes) give Assumption
  2.5 (276–295: E⟨δg_T, GδX_T⟩ ≥ α E|GδX_T|²; the interior inequality for dt-a.e. t and all pairs
  of 𝒟_t; the constant pattern) and the node conditions of Convention 3.1 (337–343: the Lipschitz
  and monotonicity inequalities at every grid node with grid-independent constants) for the lift,
  with the same constants. The proposition: on every filtered probability space, for every
  σ-finite ν on a countably generated E, all n, m, d, T, N, L, α, β₁, β₂, G and state-law maps
  b̃, σ̃, h̃, f̃, g: (1) for every t, Mono27At of ofStateLaw (the interior inequality of Assumption
  2.5 at t over 𝒟_t, with its expectation existing) iff StateLawMono27At (the same pairing at
  (Θ, Law X), (Θ′, Law X′)), with the same G, β₁, β₂; (2) Assumption 2.5 of the lift iff its
  state-law form, with the same G, α, β₁, β₂; (3) if L ≥ 0 and at every node t_i = iT/N, i < N,
  the state-law Lipschitz bound (W₂(Law X, Law X′) on P₂(ℝⁿ)) and StateLawMono27At hold, then
  Convention31 holds for the lift with the same L, G, β₁, β₂. Representation choices: Convention
  3.1 read at the nodes i < N, as Convention31 defines it (with (1) and the fixed-time Lipschitz
  conjunct of sec2_state_law_transfer, any set of nodes is covered); equivalences where only the
  direction state-law ⇒ lift is needed. The clause name in claims.json cites "(2.7)", which is not
  a number of paper B at `3abc637a` (Findings); the docstring says "the interior inequality of
  Assumption 2.5", correctly. Since `0f005307`: "every result below then holds" is no longer
  printed; the restriction is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_mono ed839d34f480cba1032fa5cd7d64e50e by=claude-auditor source=B:subsec:fulllaw@954a51cf2acb4862e83f5c5794e841471e40c76e32f81515db1602c5706f109e -->

* `APosteriori.PaperSpec.sec2_state_law_transfer` (`B:subsec:fulllaw`). Reading at `3abc637a`.
  B:subsec:fulllaw (body.tex 182–183, as above). For the hypotheses other than monotonicity,
  recovering the state-law case "with the corresponding Wasserstein terms taken on P₂(ℝⁿ)" asks
  that the state-law forms give the full-tuple hypotheses of the lift with the same constants. The
  proposition: on every filtered probability space, for every σ-finite ν on a countably generated
  E, all n, m, d, T, L, Lμ and state-law maps b̃, σ̃, h̃, f̃, g, if 0 ≤ L and 0 ≤ Lμ then: (1) the
  origin values of Assumption 2.2 for the lift (ψ(·, 0, δ₀) ∈ L²(0, T)) iff those of ψ̃ at 0 and
  δ₀ ∈ P₂(ℝⁿ); (2) Borel measurability of b̃, σ̃, h̃, f̃ on [0, T] × ℋ × P₂(ℝⁿ) and of g gives
  JointBorel for the lift; (3) the state-law interior Lipschitz bound (for a.e. t ∈ [0, T], one
  null set, and all pairs of 𝒟_t, a.s., with W₂(Law X, Law X′) on P₂(ℝⁿ)) and the terminal bound
  of g give Assumption 2.3 for the lift with the same L; (4) the state-law bound at a fixed t
  gives LipInteriorAt at t, hence the Lipschitz half of Convention 3.1 at any node; (5) the
  state-law form of Assumption C.1 (‖ψ̃(t, θ, ρ) − ψ̃(t, θ, ρ′)‖ ≤ Lμ W₂(ρ, ρ′) for t ∈ [0, T],
  θ ∈ ℋ, ρ, ρ′ ∈ P₂(ℝⁿ)) and the bound for g give Assumption C.1 for the lift with the same Lμ;
  (6) the state-law time modulus (the sup of (5.3) over ρ ∈ P₂(ℝⁿ), growth weight
  1 + |θ|_ℋ + W₂(ρ, δ₀)) vanishing as τ → 0⁺ gives Assumption 5.4 for the lift. Representation
  choices: the state-law forms are Assumptions 2.2, 2.3, C.1 and 5.4 with each W₂ term, and the
  growth weight of (5.3), taken on P₂(ℝⁿ) at the laws of the X components; one direction
  (state-law ⇒ lift) for (2)–(6), which is what recovering asks; L, Lμ ≥ 0 as premises of the
  whole conjunction; Assumption 2.4 and the initial datum of Assumption 2.2 do not involve the
  coefficients. Monotonicity is sec2_state_law_mono; the docstring's second sentence nevertheless
  speaks of monotonicity, which this term does not contain (Findings). Since `0f005307`: "every
  result below then holds" is no longer printed; the restriction and "the corresponding
  Wasserstein terms taken on P₂(ℝⁿ)" are as before. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec2_state_law_transfer ed839d34f480cba1f1787ba0726ba73d by=claude-auditor source=B:subsec:fulllaw@954a51cf2acb4862e83f5c5794e841471e40c76e32f81515db1602c5706f109e -->

* `APosteriori.PaperSpec.sec3_martingale_energy` (`B:sec3:M-energy`). Reading at `3abc637a`.
  B:sec3:M-energy (body.tex 410–413, the last sentence of the paragraph "Discrete solution space"
  of §3, before Lemma 3.4): for every M ∈ M²(π; ℝᵐ), max_{0≤i≤N} E|Mᵢ|² = E|M_N|². In force: the
  basis of §2.1 (a d-dimensional Brownian motion W and an independent Poisson random measure of
  intensity dt ν(de) on a σ-finite, countably generated mark space; the filtration the usual
  augmentation of that generated by W, N and an independent initial σ-algebra F₀); the uniform
  grid tᵢ = iτ, τ = T/N (N ≥ 1 implicit in the grid); M²(π; ℝᵐ) = {M ∈ S²(π; ℝᵐ) : M admissible}
  (line 397), admissible being Definition 3.3 (lines 374–388): M adapted, square integrable,
  M₀ = 0, and at each step Eᵢ[ΔMᵢ] = 0, Eᵢ[ΔMᵢ ΔWᵢᵀ] = 0, Eᵢ[ΔMᵢ (∫ a ΔÑᵢ)ᵀ] = 0 for every
  square-integrable F_{tᵢ}-measurable L²(ν)-integrand a; |·| the Euclidean norm (§2.2). The
  sentence is what lets the 𝒮_π norm (maxᵢ E|Mᵢ|², line 408) agree with the terminal term
  E|δM_N|² of (1.2) (used at line 531, B:sec3:Dpi-norm). The proposition states: for every Ω, every
  initial σ-algebra 𝒢₀ below the ambient one, every mark space E with countably generated
  σ-algebra and σ-finite ν, all n, m, d, every probability P, every Lévy driver D = (W, N)
  (d-dimensional Brownian motion and Poisson random measure of intensity ν, independent) with 𝒢₀
  independent of the whole joint filtration of D, every T ∈ ℝ and N ≥ 1 with T/N > 0, and every
  candidate Θ ∈ HVecCand over `levyL2GridDriversEnl` (node σ-algebras the enlarged filtration
  `enlJoint 𝒢₀ D` at iτ, τ = T/N; step increments the cell maps (z, u) ↦ z·ΔWᵢ + ∫ u ΔÑᵢ):
  the maximum over k ∈ {0, …, N} (`Finset.sup'` over `Fin (N+1)`) of Σ_{c<m} ∫ M_{c,k}² dP equals
  Σ_{c<m} ∫ M_{c,N}² dP. Representation choices: M is the martingale channel of a candidate of
  𝒮_π; every Lean-admissible M is the channel of the candidate (0, 0, 0, M) and the channel of every
  candidate is admissible, so the quantifier over candidates is a quantifier over M²(π; ℝᵐ); an
  ℝᵐ-valued M is m real coordinate processes and E|Mₖ|² = Σ_c E M_{c,k}² (Euclidean norm), the
  Bochner integrals being genuine second moments since `memLp_M` puts each M_{c,k} in L²;
  admissibility is per coordinate: M₀ = 0 a.e., strong measurability for the node σ-algebra,
  E[ΔM_{c,i} | Fᵢ] = 0 a.e., and E[⟨Iᵢ U, ΔM_{c,i}⟩] = 0 for every U ∈ L²(F_{tᵢ}; ℝᵈ × L²(ν)) —
  equivalent to the printed conditional matrix identities (take U = 1_B (e_j, 0) and
  U = (0, 1_B a_k), B ∈ F_{tᵢ}; conversely split U into its Brownian and jump parts and pull the
  F_{tᵢ}-measurable factor out of the conditional expectation, the products being integrable);
  hτ : 0 < T/N with N ≠ 0 encodes the grid and forces T > 0; the marks' σ-finiteness and
  countable generation, the independent initial σ-algebra and the augmentation are §2.1's own
  hypotheses, not additions. Broader than printed only in generality: every basis, every n, m, d
  and every N ≥ 1, the printed sentence being the instance at the paper's basis and backward
  dimension m; not narrower, since the class of M is Definition 3.3's. Witness
  `APosteriori.Acceptance.def_Dpi_norm_hypotheses` (written for B:sec3:Dpi-norm, reused here):
  its binders contain every hypothesis of this proposition (Ω : Type, 𝒢₀ ≤ the ambient
  σ-algebra, a probability P, a Lévy driver with d = 1 and ν = δ₀ on E = ℝ, σ-finite and
  countably generated by instance, 𝒢₀ independent of the driver, N ≥ 1, τ = 1/N, so T = 1, and a
  candidate Θ with n = m = 1, universes 0). The instance is the base scalar benchmark of §6.1.1 and
  Table 1 (G = 1, ā = c̄ = Ḡ = 0.2, β₁ = β₂ = 1, σ₀ = h₀ = 0.5, a single mark with ν(E) = 1,
  T = 1), and Θ is the exact discrete solution's candidate with the martingale
  Σ_{j<k} ((ΔW_j)² − τ) added, which is the manuscript's own nonzero admissible increment
  (lines 438–443) and its M-mode (line 950). The last conjunct, 0 < Σ_c E|Θ.M_{c,N} − M^π_{c,N}|²,
  implies that one of the two candidates Θ, Θπ.cand has a nonzero terminal martingale, so the
  identity is exercised on a nonzero M at the instance; it does not state this of a single
  candidate (a witness tailored to this claim would state 0 < Σ_c E|Θ.M_{c,N}|²). Docstring:
  agrees with the Lean term; "§3" is right at `3abc637a` (the paragraph precedes §3.1); its
  quotation writes ℳ_π where the manuscript prints M²(π; ℝᵐ), a cosmetic difference. Since
  `0f005307`: the sentence was "For M ∈ M²(π; ℝᵐ), martingality gives maxᵢ E|Mᵢ|² = E|M_N|²"
  (line 444), inside the definition entry B:sec3:Spi with no clause of its own; it is now this
  formal entry, without "martingality gives" and with the range 0 ≤ i ≤ N printed, and M₀ = 0
  moved from the definition of M²(π; ℝᵐ) into Definition 3.3 (which no longer prints the increment
  identities); the asserted content is unchanged. No earlier reading of this declaration exists.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec3_martingale_energy ed839d34f480cba1ea2dbf6efb16eaab by=claude-auditor source=B:sec3:M-energy@067bdd82f66519b7e6a40012dbe89cbf41e2c00ea69b815a0cc965f8a3fbb515 -->

* `APosteriori.PaperSpec.sec3_orthogonal_witness` (`B:sec:scheme`). Reading at `3abc637a`.
  B:sec:scheme (body.tex 438–443, the paragraph after Lemma 3.4 and its pointer to Appendix A.2,
  on the standing basis of §2.1): "The discrete orthogonal component need not vanish. For d ≥ 1,
  ΔMᵢ = ((ΔWᵢ^(1))² − τ)e₁ is a nonzero admissible increment", admissible in the sense of Definition
  3.3 as Lemma 3.4 uses it for ΔM. The proposition: on every enlarged basis of a Lévy driver (as
  for lem_kw), for every τ > 0, N, i < N and j < d, the scalar (ΔWᵢʲ)² − τ satisfies
  IsAdmissibleIncr at step i (square integrable, ℱ_{t_{i+1}}-measurable, Eᵢ-centred, Eᵢ-orthogonal
  to each ΔWᵢᵏ and to ∫a ΔÑᵢ for every square-integrable a measurable at iτ), has
  E[((ΔWᵢʲ)² − τ)²] = 2τ², and is not a.e. zero. Representation choices: the witness as its one
  nonzero coordinate (the other coordinates of ΔMᵢ ∈ ℝᵐ are 0, admissible trivially, and
  admissibility in ℝᵐ is coordinatewise); every Brownian coordinate j, not only the first; d ≥ 1 as
  the nonemptiness of Fin d; "nonzero" as not a.s. zero, which is stronger than not identically
  zero; "need not vanish" carried by the witness: by Lemma 3.4's uniqueness, R := ΔMᵢ (square
  integrable, ℱ_{t_{i+1}}-measurable, Eᵢ-centred) has orthogonal component ΔMᵢ itself, with Z = 0
  and U = 0 (the sentence asserts no more, nothing about the M^π of a particular model). The energy
  conjunct 2τ² is not printed in this passage; it is true and only strengthens the proposition (it
  is the normalisation behind the M-mode increments ε(2τ)^{−1/2}((ΔWᵢ^(1))² − τ)e₁ of §6.1.1,
  body.tex 950–951) (Findings, observation). Changed with the predicate in round 2:
  IsAdmissibleIncr now carries square integrability and ℱ_{t_{i+1}}-measurability, so the witness
  is asserted to lie in L²(Ω, ℱ_{t_{i+1}}), which the first readings (g3b, g2) noted was not
  stated; that gap is closed. The docstring ("an admissible increment of energy
  E[((ΔWᵢʲ)² − τ)²] = 2τ², and it is not almost surely zero", "§3") matches the term. Since
  `0f005307` the passage drops "on the standing Brownian–Poisson basis", "is centred and orthogonal
  to both ΔWᵢ and the compensated-Poisson increments, hence" and "in the sense of Definition 3.3";
  the assertion is unchanged. Verdict: faithful with representation choices (stronger than printed
  by the energy conjunct only).
  <!-- spec-review: APosteriori.PaperSpec.sec3_orthogonal_witness ed839d34f480cba1538089318be31573 by=claude-auditor source=B:sec:scheme@1bac2e4341a57032a1c6e89a5166e5ed47a232a6669273292aa5df03e0af781f -->

* `APosteriori.PaperSpec.sec8_fulllaw_admiss` (`B:ass:offdiag`). Reading at `3abc637a`.
  B:ass:offdiag (appendices.tex 792–801), last sentence (799–800): every benchmark coefficient is
  globally Lipschitz in its measure argument and so satisfies Assumption C.1; here the
  full-tuple-law variant of §6.1.2 (body.tex 1011–1040), whose drift depends on the law through 𝔪 =
  λ_X𝔼X + λ_Y𝔼Y + λ_Z𝔼Z + λ_U𝔼∫U dν. The proposition: over every filtered probability space and
  finite ν on a countably generated E with ν(E) > 0, for T > 0, β₁, β₂ > 0, any λ, σ₀, h₀ with the
  4×4 matrix of Remark D.2 positive definite at c_G = 1, and ξ₀ ∈ L²(Ω, ℱ₀),
  correctedFullTupleCoeffs is jointly Borel and satisfies Assumption 2.2 (ξ₀), Assumption 2.3 with L
  = max(β₁ + β₂ + |λ_X| + |λ_Y| + |λ_Z| + |λ_U|ν(E)^{1/2}, 1), for some β̂₁, β̂₂ > 0 Assumption 2.5
  (G = 1, α = 1) and Convention31 for every N with 1, L, β̂₁, β̂₂, Assumption C.1 with L_μ = L, and
  ω ≡ 0. The C.1 conjunct is the passage's assertion for this benchmark (the statistic is (|λ_X| +
  |λ_Y| + |λ_Z| + |λ_U|ν(E)^{1/2})-Lipschitz for W₂, at most L); it is stated only in the parameter
  range of the other conjuncts, which the printed parameters meet (Remark D.2 prints the spectrum
  there), so no printed instance is lost. Representation choices: L_μ = L, an explicit constant the
  paper does not print; parameters general, the printed ones an instance; the other conjuncts go
  beyond this passage (they are Convention 3.1's and §6.1.2's assertions), harmless in a
  conjunction. The docstring matches the term. Change since the reading at 0f005307: B:conv:nodewise
  no longer names this declaration (its "every t" sentence is `sec8_fulllaw_admiss_every_t`);
  B:ass:offdiag and the statement are unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_fulllaw_admiss ed839d34f480cba143aa72516e5341f5 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf -->

* `APosteriori.PaperSpec.sec8_fulllaw_admiss_every_t` (`B:conv:nodewise`). Reading at `3abc637a`.
  B:conv:nodewise (body.tex 341–342), here for the full-tuple-law variant of §6.1.2 (body.tex
  1011–1040: n = m = d = 1, G = 1, b = 𝔪_t − β₁Y with 𝔪 = λ_X𝔼X + λ_Y𝔼Y + λ_Z𝔼Z + λ_U𝔼∫U dν, σ = σ₀
  − β₁Z, h = h₀ − β₁U, f = β₂X, g = x, at β₁ = β₂ = 1, σ₀ = h₀ = 0.5, ν(E) = 1, T = 1 and λ = (0.15,
  0.10, 0.08, 0.06)); lines 1038–1040 say Assumption 2.5 holds through the 4×4 matrix of Remark D.2
  and print no β̂ᵢ. The proposition: over every filtered probability space and finite ν on a
  countably generated E with ν(E) > 0, for T > 0, β₁, β₂ > 0, any λ, σ₀, h₀ with that matrix
  positive definite at c_G = 1, correctedFullTupleCoeffs (exactly the printed coefficients)
  satisfies Assumption 2.3 with L = max(β₁ + β₂ + |λ_X| + |λ_Y| + |λ_Z| + |λ_U|ν(E)^{1/2}, 1), and,
  for some β̂₁, β̂₂ > 0 chosen before t, Assumption 2.5 with G = 1, α = 1, β̂₁, β̂₂, with
  LipInteriorAt (L) and Mono27At (1, β̂₁, β̂₂) at every t ∈ [0, T], T included. Representation
  choices: L, α = 1 and the β̂ᵢ are not printed (the β̂ᵢ existential, as §6.1.2 prints none); the
  printed parameters are an instance (Remark D.2 prints the spectrum there); finite ν, T, σ₀, h₀, λ
  general. The docstring matches the term. Change since the reading at 7bff188a: "the hypotheses"
  became "the conditions"; nothing else. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_fulllaw_admiss_every_t ed839d34f480cba18530e0e77c9d8429 by=claude-auditor source=B:conv:nodewise@fda60d1a384d76dde96ad173bc3450289970becac7d1073d4bc0762ea782897e -->

* `APosteriori.PaperSpec.sec8_infmark_completion` (`B:sec9:second-moments`, `B:ssec:infmark`).
  Reading at `3abc637a`. B:ssec:infmark (body.tex 1148–1160): each cell carries the small-jump
  contribution through a Gaussian increment of covariance τΣ(η), these increments being independent
  across cells and of ΔW (1149–1151); for integrands in V_J the completed increments are
  conditionally centred, orthogonal to ΔW_i and satisfy the compensated-Poisson isometry with
  respect to the full Lévy measure, for every η (1151–1154); the completion matches the covariance
  on V_J, and every jump-coefficient field, candidate U-field and scored jump integrand lies in V_J,
  so the direct jump contributions to the estimator keep their second moments (1156–1159); higher
  moments may change (1159–1160, a caveat). B:sec9:second-moments (body.tex 1613–1615): the
  covariance-completed cutoff increments have the second moments required by the compensated-Poisson
  L²(ν) isometry over the feature span. The proposition states: on a probability space, for τ > 0, Λ
  > 0 and 0 < η < 1, let L : Fin 4 → Ω → ℝ be measurable and square integrable, W measurable and
  square integrable, G : Ω → ℝ⁴ measurable with law N(0, τΣ(η)), Σ(η) = markGram (nuInf Λ) (0, η] 4,
  and m a sub-σ-algebra with E[L_j | m] = 0, E[L_jL_k | m] = τΓ(η)_jk (Γ(η) the Gram on (η, ∞)),
  E[WL_j | m] = 0, and G independent of m ∨ σ(L) ∨ σ(W); then for all m-measurable a, b : Fin 4 → Ω
  → ℝ with E∫(∑_j a_jq_j)² dν < ∞ and E∫(∑_k b_kq_k)² dν < ∞, writing S_j = L_j + G_j: E[∑_j a_jS_j
  | m] = 0, E[W∑_j a_jS_j | m] = 0 and E[(∑_j a_jS_j)(∑_k b_kS_k) | m] = τ∫(∑_j a_jq_j)(∑_k b_kq_k)
  dν a.s., for the full ν. The three conclusions are exactly the three printed properties, the third
  being the B:sec9:second-moments clause. Representation choices: one cell with node σ-algebra m,
  independence across cells encoded as G independent of m; integrands in V₄ through their feature
  coordinates, the completed increment of ∑_j a_jq_j being ∑_j a_j(L_j + G_j); the explicitly
  simulated large-jump increments enter only through the conditional moments that the compensated
  Poisson integrals over (η, 1] have, taken as hypotheses rather than derived from a Poisson random
  measure, so L is more general than printed; W is any square-integrable variable with E[WL_j | m] =
  0 (the docstring's "Brownian increment" is not required to be Gaussian), and the Brownian
  identities E_i ΔW_i = 0, E_i ΔW_iΔW_iᵀ = τI, untouched by the completion, are not restated; scalar
  W and scalar integrands, the vector identities following coordinatewise; "for every η" as every η
  ∈ (0, 1); square integrability of an integrand as E‖∑_j a_jq_j‖²_{L²(ν)} < ∞. Hypothesis read
  beyond the literal text: G is assumed independent of the same cell's large-jump increments L and
  of all of m, while the passage says only "independent across cells and of ΔW"; the covariance
  identity needs E[L_jG_k | m] = 0, so this is the construction's implicit independence (the
  replaced small-jump increments are independent of the large ones), not printed (see Findings).
  Sentence 1157–1159 is this proposition applied to fields in V_J: the exact integrand lies in V_J
  by sec8_infmark_integrand, the candidate and scored fields by construction. Compared with
  `0f005307`: 1152–1154 replaced "satisfy the identities of Definition 3.3 with respect to the full
  Lévy measure" by the three named properties, because Definition 3.3 no longer prints the increment
  identities; the three named properties are the jump identities that reading took from Definition
  3.3, so the proposition reads the same; B:sec9:second-moments now names "the compensated-Poisson
  L²(ν) isometry" in place of "the L²(ν) isometry of Definition 3.3". Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completion ed839d34f480cba143e3bfa58cbda809 by=claude-auditor source=B:ssec:infmark@0f0bc66f805f20ca68c48c08ccade02c6a33a4dd094d47e08c7c566935b63445 source=B:sec9:second-moments@11e8bf5a8cb94bb2fa68d4aa678235eaf33ca3d0ecf91277ea4fce7d62113c7e -->

* `APosteriori.PaperSpec.sec8_infmark_cov` (`B:ssec:infmark`). Reading at `3abc637a`. B:ssec:infmark
  (body.tex 1148–1149): the small-jump channel (0, η] contributes the closed-form covariance Σ(η) =
  O(η) on V_J; the next sentence makes τΣ(η) the cell covariance, so Σ(η) is the per-unit-time
  covariance of the small-jump feature increments, the Gram (∫_{(0,η]} q_jq_k dν)_{j,k}. The
  proposition states: for every Λ > 0, every η ∈ [0, 1] and all j, k ∈ ℕ, |∫_{(0,η]} q_jq_k d(nuInf
  Λ)| ≤ 2Λη. Representation choices: Σ(η) as that Gram (markGram on (0, η]); its identification with
  the covariance of the small-jump channel is the compensated-Poisson isometry on (0, η], not
  restated; O(η) as an explicit bound with constant 2Λ, uniform in j, k and valid on all of [0, 1],
  stronger than the asymptotic statement on V₄; "closed-form" is a description and is not
  formalised. The integrand is ν-integrable on (0, η] (|q_jq_k| ≤ 2e² against density Λe⁻²), so the
  bound is not on a default value. Compared with `0f005307`: lines 1148–1149 unchanged in text
  (renumbered). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_cov ed839d34f480cba1ac0dfbf04182a931 by=claude-auditor source=B:ssec:infmark@0f0bc66f805f20ca68c48c08ccade02c6a33a4dd094d47e08c7c566935b63445 -->

* `APosteriori.PaperSpec.sec8_infmark_gram` (`B:sec9:offprofile`, `B:ssec:infmark`). Reading at
  `3abc637a`. B:ssec:infmark (body.tex 1124–1130): with φ_j the cosine basis of §6.1.4 (named at
  1100 as the orthonormal cosine basis of L²([0, 1], de); φ₂(e) = √2 cos(2πe) is printed at 1639),
  the weighted features q_j(e) := eφ_j(e) have Gram (⟨q_j, q_k⟩_{L²(ν)})_{j,k} = ΛI, so the
  continuous-mark feature calculations apply to the weighted basis (an informal consequence).
  B:sec9:offprofile (body.tex 1603): every case except the single-mark benchmark admits an
  off-profile mark-shape perturbation; for the cutoff infinite-activity case this declaration
  supplies that q₂ and q₃ are nonzero (‖q_j‖² = Λ > 0) and orthogonal to q₀ and q₁, hence to the
  exact jump integrand, which lies along q₀ + ½q₁ (sec8_infmark_integrand). The proposition states:
  for every Λ > 0 and all j, k ∈ ℕ, q_j ∈ L²(nuInf Λ) and ∫ q_jq_k d(nuInf Λ) = Λ if j = k and 0
  otherwise, where φ₀ = 1 and φ_j(e) = √2 cos(jπe) for j ≥ 1. Representation choices: the cosine
  basis by its standard formula (§6.1.4 names it without one; consistent with 1639); all indices j,
  k ∈ ℕ, the printed J = 4 an instance; general Λ > 0; ν on ℝ carried by (0, 1]; "basis" used only
  as an orthonormal system, completeness of the cosine system being neither stated nor needed by any
  computation in these passages. Compared with `0f005307`: both passages unchanged in text
  (renumbered). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_gram ed839d34f480cba1d2c252fa3d006ef8 by=claude-auditor source=B:ssec:infmark@0f0bc66f805f20ca68c48c08ccade02c6a33a4dd094d47e08c7c566935b63445 source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 -->

* `APosteriori.PaperSpec.sec8_infmark_integrand` (`B:sec9:offprofile`, `B:ssec:infmark`). Reading at
  `3abc637a`. B:ssec:infmark (body.tex 1132–1139): for the driving profile χ_∞(e) := eχ(e), χ(e) = 1
  + (√2/2)cos(πe) the profile of §6.1.4 (so the jump coefficient is h(e) = h₀χ_∞(e) − β₁U(e), by the
  pattern of 1088), the affine decoupling Y_i = A_iX_i + p_i keeps the form of §6.1.1 (the scalar
  Riccati recursion at G = 1, body.tex 931: A_N = 1, A_i = (A_{i+1} + β₂τ)/(1 + β₁τA_{i+1})), the
  Kunita–Watanabe identification being pointwise in e and independent of ν(E); the exact jump
  integrand is U_i(e) = A_{i+1}h₀χ_∞(e)/(1 + β₁A_{i+1}), an element of V_J := span{q₀, …, q_{J−1}},
  J = 4. B:sec9:offprofile (body.tex 1603): this declaration supplies that the exact integrand lies
  along q₀ + ½q₁, so that q₂, q₃ ∈ V₄ are off-profile (with sec8_infmark_gram). The proposition
  states: for Λ > 0, a probability space carrying a Lévy driver of Brownian dimension d with Lévy
  measure nuInf Λ, an initial σ-algebra 𝒢₀ independent of the driver's filtration, a grid with τ =
  T/N > 0 and the grid drivers it induces on the enlarged filtration, the linear benchmark
  coefficients of §6.1.1 at n = m = 1, G = 1 with any ā, c̄, Ḡ, σ₀ ∈ ℝ^{1×d}, β₁, β₂ ≥ 0 and a jump
  floor h₀ ∈ L²(ν) equal ν-a.e. to h·χ_∞, and A with A_N = 1 and the recursion above: every tuple Θ
  that satisfies the scheme and follows these coefficients has, at every node k, Y_k = A_kX_k + p_k
  a.s. for some constant p_k ∈ ℝ, and, at every step i, almost surely, for ν-a.e. e, U_i(e) =
  κ_ihχ_∞(e) = κ_ih q₀(e) + ½κ_ih q₁(e) with κ_i = A_{i+1}/(1 + β₁A_{i+1}). Representation choices:
  the Lean scalar h is the printed h₀ and the Lean h₀ is the field h₀χ_∞; the exact discrete
  solution is over the full infinite-activity driver, as printed (the cutoff enters only for
  sampling, 1141); membership in V₄ is the explicit expansion in span{q₀, q₁} ⊆ V₄; general Λ, d,
  mean-field parameters and mesh, and β₁, β₂ ≥ 0 where the experiment uses β₁ = β₂ > 0 (Table 1);
  the sentence on the pointwise Kunita–Watanabe identification is explanation, not a separate
  assertion. Compared with `0f005307`: lines 1132–1139 unchanged in text (renumbered). Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_integrand ed839d34f480cba19c3fef537c158028 by=claude-auditor source=B:ssec:infmark@0f0bc66f805f20ca68c48c08ccade02c6a33a4dd094d47e08c7c566935b63445 source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 -->

* `APosteriori.PaperSpec.sec8_infmark_measure` (`B:ssec:infmark`). Reading at `3abc637a`.
  B:ssec:infmark (body.tex 1113–1124; the passage runs 1113–1170): to test infinite activity take E
  = (0, 1] and ν(de) = Λe⁻² de, Λ printed as 1 through the generated macro at 1115, so that ν(E) =
  ∞, ∫_E e ν(de) = ∞ and ∫_E e² ν(de) = Λ; multiplication by ρ(e) = e is an isometry L²(ρ²ν) → L²(ν)
  since ρ²ν = Λ de. The proposition states, for every Λ > 0, with nuInf Λ the measure Λe⁻² de on (0,
  1] taken as a measure on ℝ: nuInf Λ(ℝ) = ∞; ∫⁻ e dν = ∞ (as the lower integral of ofReal e); ∫⁻ e²
  dν = Λ; the measure with density e² with respect to ν equals Λ times Lebesgue measure on (0, 1];
  and ∫⁻ ‖e f(e)‖² dν = ∫⁻ ‖f(e)‖² d(ρ²ν) for every measurable f : ℝ → ℝ. Representation choices: E
  as ℝ with ν carried by (0, 1], so ν(ℝ) = ν(E) and ofReal e = e ν-a.e.; the moments as lower
  Lebesgue integrals in [0, ∞]; the isometry as the squared-norm identity in [0, ∞] for every
  measurable real f, which also says ρf ∈ L²(ν) exactly when f ∈ L²(ρ²ν) and gives the isometry on
  L² classes; general Λ > 0, the printed Λ = 1 an instance (that value is pinned by
  sec8_infmark_rate). Neither broader nor narrower than printed beyond these choices. Compared with
  `0f005307`: lines 1113–1124 are unchanged in text, only renumbered (the subsection moved up 30
  lines). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_measure ed839d34f480cba115afe80e79db79c7 by=claude-auditor source=B:ssec:infmark@0f0bc66f805f20ca68c48c08ccade02c6a33a4dd094d47e08c7c566935b63445 -->

* `APosteriori.PaperSpec.sec8_infmark_offprofile` (`B:ssec:infmark`). Reading at `3abc637a`.
  B:ssec:infmark (body.tex 1162–1168): discarding the sub-η marks instead of completing them would
  mis-score mark-shape errors, charging them at the truncated Gram ΛI − Σ(η) only, so that scoring
  the full-measure Dπ against the truncated drive's Eπ inflates the off-profile ratio over matched
  scoring by exactly Λ/(Λ − Σ(η)₂₂) = 1 + O(η), q₂ (0-based in V₄ = span{q₀, …, q₃}) being the
  off-profile direction. The proposition states: for any measure space (Ω, P), Λ > 0, 0 ≤ η < 1, any
  j, N ∈ ℕ, τ ∈ ℝ and a_i : Ω → ℝ, with σ_jj = ∫_{(0,η]} q_j² dν, S = ∑_i τ∫a_i² dP, Dfull = ∑_i
  τ∫∫(a_iq_j)² dν dP and Dtrunc the same with ν restricted to (η, ∞): Dfull = ΛS, Dtrunc = (Λ −
  σ_jj)S, Λ − σ_jj > 0, Dfull/E = Λ/(Λ − σ_jj)·(Dtrunc/E) for every real E, 1 ≤ Λ/(Λ − σ_jj), and
  Λ/(Λ − σ_jj) ≤ 1 + 4η when η ≤ 1/4. This carries the energy part of the passage, the charge
  ∑_iτE‖δU_i‖² of δU_i = a_iq_j at the full diagonal Gram entry Λ and at the truncated entry Λ −
  Σ(η)_jj, and the size 1 + O(η) of the factor. Representation choices: Σ(η)₂₂ generalised to every
  index j (j = 2 the printed one); "1 + O(η)" as the explicit two-sided bound 1 ≤ Λ/(Λ − Σ(η)_jj) ≤
  1 + 4η on [0, 1/4]; the energies as Bochner integrals with no measurability or integrability
  hypothesis on a_i and P any measure (for a non-square-integrable a_i every side takes the default
  value 0, consistently). Framing: the conjunct "Dfull/E = Λ/(Λ − σ_jj)·(Dtrunc/E) for every E"
  divides the two charges by a common number, whereas the printed ratio has the common numerator Dπ
  over two estimators; the factor is the same because for an integrand-only perturbation each Eπ is
  (1 + β₁²) times its charge (Remark 6.1), and the printed ratio with the estimators themselves is
  stated by sec8_infmark_truncated_scoring; the conjunct is Dfull = Λ/(Λ − σ_jj)·Dtrunc rescaled
  (see Findings). The docstring matches the Lean term and names Dfull, Dtrunc as the charges of
  matched and truncation-only scoring. Compared with `0f005307`: lines 1162–1168 unchanged in text
  (renumbered). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_offprofile ed839d34f480cba18149ce8ff25ae911 by=claude-auditor source=B:ssec:infmark@0f0bc66f805f20ca68c48c08ccade02c6a33a4dd094d47e08c7c566935b63445 -->

* `APosteriori.PaperSpec.sec8_infmark_rate` (`B:macros:infmark`, `B:ssec:infmark`). Reading at
  `3abc637a`. B:ssec:infmark (body.tex 1141–1146, with Λ at 1115): for sampling a cutoff η, distinct
  from the perturbation amplitudes, is fixed and the marks e > η are simulated explicitly; at η =
  10⁻³ their number per unit time per path has mean ∫_η^1 Λe⁻² de = Λ(η⁻¹ − 1) = 999, with Λ = 1.
  B:macros:infmark (figs/aposteriori_infmark.tex 9–11): the generated macros for Λ, η and the rate
  are defined as 1, 10⁻³ and 999, and print at body.tex 1115, 1143 and 1145. The proposition states:
  for all Λ > 0 and 0 < η ≤ 1, the interval integral ∫_η^1 Λ/e² de = Λ(η⁻¹ − 1), the mass nuInf
  Λ((η, ∞)) = Λ(η⁻¹ − 1), and every Poisson random measure N on any probability space with intensity
  (Lebesgue on [0, ∞)) ⊗ nuInf Λ has E N((s, t] × (η, ∞)) = (t − s)Λ(η⁻¹ − 1) for 0 ≤ s ≤ t; and at
  Λ = 1, η = 1/1000 the integral, the expression 1·((1/1000)⁻¹ − 1) and the mass nuInf 1((1/1000,
  ∞)) all equal 999. Representation choices: the marks e > η as the set (η, ∞) of the mark space ℝ,
  ν being carried by (0, 1]; "number per unit time per path has mean" as the expected count of the
  Poisson random measure over a time interval (s, t], which is (t − s) times the rate; η = 10⁻³ as
  the real 1/1000; general Λ and η beside the pinned instance, whose values are the macro values.
  Compared with `0f005307`: text and macro file unchanged (renumbered). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_rate ed839d34f480cba1c0f641df8a27a628 by=claude-auditor source=B:ssec:infmark@0f0bc66f805f20ca68c48c08ccade02c6a33a4dd094d47e08c7c566935b63445 source=B:macros:infmark@853a2760c854ca31f3c8580525e4032ee095f201e16ffe0b23f0a965fb147f89 -->

* `APosteriori.PaperSpec.sec8_infmark_truncated_scoring` (`B:ssec:infmark`). Reading at `3abc637a`.
  B:ssec:infmark (body.tex 1162–1168): with the sub-η marks discarded the estimator charges a
  mark-shape error at the truncated Gram ΛI − Σ(η), so the full-measure Dπ scored against that Eπ
  has an off-profile ratio Λ/(Λ − Σ(η)₂₂) times its ratio under matched scoring (§7.1.6, 1606–1608:
  matched means a covariance-completed drive scored with the full measure). The proposition states:
  for Λ > 0, 0 ≤ η < 1, T ≥ 0 and N ≥ 1, on a probability space with a filtration ℱ, take grid
  drivers D with integrands in ℝ ⊕₂ L²(ν) and D_η with integrands in ℝ ⊕₂ L²(ν_η), ν_η = ν
  restricted to (η, ∞), both of step T/N with node σ-algebras inside ℱ (each step a τ-isometry on
  all square-integrable node-measurable integrands with increments orthogonal to the past); exact
  discrete solutions Θπ over D and Θπ_η over D_η of the scalar linear benchmark (n = m = d = 1, G =
  1) for ν and for ν_η, with the same ā, c̄, Ḡ, β₁, β₂, σ₀ and initial datum ξ₀ and jump floors h₀ ∈
  L²(ν), h₀η ∈ L²(ν_η); and candidates Θ, Θ_η with the states X, Y and martingales M of Θπ, Θπ_η and
  integrands (Z_i, U_i + a_iv), v = ∑_k w_kq_k ∈ V₄ as an element of L²(ν), resp. L²(ν_η). Then,
  with S = ∑_i τEa_i²: Dπ(Θ, Θπ) = Λ|w|²S; Eπ of Θ for the full benchmark (Definition 3.7) is (1 +
  β₁²)Λ|w|²S; Eπ of Θ_η for the truncated benchmark is (1 + β₁²)wᵀ(ΛI − Σ(η))wS; and for w = e_j, j
  ∈ Fin 4, Dπ/Eπ_trunc = Λ/(Λ − Σ(η)_jj)·Dπ/Eπ_matched. Representation choices: matched scoring as
  drivers isometric on all of ℝ ⊕₂ L²(ν), an exact full-measure drive, whereas the
  covariance-completed drive of the experiment has the full-measure isometry on the feature span
  only (sec8_infmark_completion), which suffices because every field involved lies in V₄ (the last
  sentence of Remark 6.1 says the same); truncation-only scoring as a second, truncated world
  (drivers isometric for L²(ν_η), the benchmark over ν_η with its own exact solution and its own
  jump floor h₀η, not tied to h₀, immaterial for an integrand-only perturbation) carrying the same
  mark-shape error a_iv, while "the full-measure Dπ" is taken in the full world against Θπ, so one
  printed candidate scored two ways is two candidates with the same perturbation; the truncated-Gram
  charge for every mark shape w ∈ ℝ⁴ and the inflation for every index j (j = 2 the printed q₂; for
  j = 0, 1 the identity holds but the direction is not off-profile); the estimator values (1 +
  β₁²)·charge are not printed in §6.1.5 and are those of Remark 6.1, extra conjuncts consistent with
  it; Eπ is Definition 3.7 and Dπ is (1.2) at `3abc637a`, as the module docstring says. Compared
  with `0f005307`: lines 1162–1168 unchanged in text (renumbered). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_truncated_scoring ed839d34f480cba19b9cdb485bc867a0 by=claude-auditor source=B:ssec:infmark@0f0bc66f805f20ca68c48c08ccade02c6a33a4dd094d47e08c7c566935b63445 -->

* `APosteriori.PaperSpec.sec8_lsmc_identities` (`B:sec8:lsmc-identities`). Reading at
  `3abc637a`. B:sec8:lsmc-identities (body.tex 1365–1375, §6.2.3): least squares fits
  (Ŷᵢ, Ẑᵢ, Ûᵢ) using the conditional centring and isometries of the driving increments, the
  orthogonality of ΔMᵢ to them (Definition 3.3) and the discrete backward equation, i.e. the
  identities Yᵢ = Eᵢ[Yᵢ₊₁] + fᵢτ, Zᵢ = τ⁻¹Eᵢ[Yᵢ₊₁ΔWᵢ], Uᵢ = (τν(E))⁻¹Eᵢ[Yᵢ₊₁ΔÑᵢ], the last by
  the Riesz representation of Lemma 3.4 in the scalar single-mark benchmark (sibling clause).
  The unhatted Y, Z, U, fᵢ are those of the discrete backward equation (3.2), fᵢ being f at
  (tᵢ, Θᵢ^π, μᵢ^π) (§3). The proposition: for every enlarged Lévy basis with any d, σ-finite ν,
  T and N with T/N > 0, any n, m and any coefficients C, every vector tuple Θπ over
  `levyL2GridDriversEnl` with `IsScheme` and `Follows C T`, at every interior node i and backward
  coordinate c, a.s.: Yᵢ = Eᵢ[Yᵢ₊₁] + (T/N) f(tᵢ, Θᵢ, Law Θᵢ)_c; for every Brownian coordinate j,
  Z_{c,i,j} = (T/N)⁻¹ Eᵢ[Yᵢ₊₁ ΔWᵢʲ]; and Eᵢ[Yᵢ₊₁ ∫ a dΔÑᵢ] = (T/N) ∫ Uᵢ a dν for every
  square-integrable F_{t_i}-measurable random profile a : Ω → L²(ν), with Eᵢ the conditional
  expectation on the enlarged filtration at tᵢ. Representation choices: the identities are read
  on an exact discrete solution — the forward relation, the terminal condition and the following
  of C are assumed though only the backward relation and the admissibility of M (carried by the
  tuple) are used, so a tuple solving the backward relation with other driver values (say a
  Picard iterate's) is not covered, which is consistent with fᵢ denoting the scheme's driver; the
  Z identity is stated per Brownian coordinate of the row c; the third conjunct, the weak form of
  Lemma 3.4's U identity for every mark space, is not printed in this passage and only adds
  content. Broader than printed in the data (any coefficients, dimensions and ν). Changed since
  the earlier reading: "the conditional-expectation identities obtained from Definition 3.3" now
  reads "the conditional centring and isometries of the driving increments, the orthogonality of
  ΔMᵢ to them (Definition 3.3)", since Definition 3.3 no longer prints the increment identities;
  the Lean hypotheses already separate the two (the driver's centring and isometry, the tuple's
  admissible M). The identities are unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_lsmc_identities ed839d34f480cba1b2b7783763c4e62e by=claude-auditor source=B:sec8:lsmc-identities@0e60a956478d058739877882f46a4b3290f3ec8f00e5d808bd7ad595a1aec701 -->

* `APosteriori.PaperSpec.sec8_lsmc_single_mark` (`B:sec8:lsmc-identities`). Reading at
  `3abc637a`. B:sec8:lsmc-identities (body.tex 1372, 1374–1375): in the scalar single-mark
  benchmark, Uᵢ = (τν(E))⁻¹ Eᵢ[Yᵢ₊₁ ΔÑᵢ], by the Riesz representation of Lemma 3.4 (body.tex
  415–435: the jump part U of the one-step decomposition is characterised by
  Eᵢ[⟨R, ∫a dΔÑᵢ⟩] = τ∫⟨U, a⟩dν). The proposition: for every enlarged Lévy basis whose Lévy
  measure is a single atom, ν = λδ_{e₀} with λ > 0 (E any measurable space), any d, T and N with
  T/N > 0, any n, m, and every vector tuple Θπ over `levyL2GridDriversEnl` solving the Euler
  scheme, at every interior node i and backward coordinate c, a.s. and for ν-a.e. e,
  U_{c,i}(e) = ((T/N) ν(E))⁻¹ Eᵢ[Y_{c,i+1} (N((tᵢ, tᵢ₊₁] × E) − (T/N) ν(E))], the bracket being
  the compensated count ΔÑᵢ of the cell. Representation choices: ν-a.e. on one atom means at e₀;
  ΔÑᵢ is written through the Poisson random measure's count; the coefficient values of Θπ are
  unconstrained (no `Follows`), so the printed benchmark is an instance; Eᵢ is on the enlarged
  filtration. Broader only in the data. Changed since the earlier reading: the lead-in sentence
  (see `sec8_lsmc_identities`); the U formula and its justification are unchanged. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_lsmc_single_mark ed839d34f480cba1f69f8fb6cab73258 by=claude-auditor source=B:sec8:lsmc-identities@0e60a956478d058739877882f46a4b3290f3ec8f00e5d808bd7ad595a1aec701 -->

* `APosteriori.PaperSpec.sec8_nonlinmean_admiss` (`B:ass:offdiag`, `B:ssec:nonlinear-mean`). Reading
  at `3abc637a`. B:ssec:nonlinear-mean (body.tex 1328–1352): the scalar benchmark with T = 1, X₀ ~
  N(0.75, 1), m = 𝔼X and unit-rate Poisson noise, b = 0.2m − y, σ = 0.5 − z, h = 0.5 − u, f = x +
  0.2m + λ tanh(m/0.5), g = x + 0.2m, λ ∈ {0, 1}; the added law term is globally Lipschitz and adds
  −λ(m₁ − m₂)[tanh(m₁/0.5) − tanh(m₂/0.5)] ≤ 0 to the monotonicity pairing, "so the base
  monotonicity bound is preserved" (1337–1339): Assumption 2.5 holds with the scalar benchmark's
  constants (Remark D.1 at β = 1, couplings 0.2, c_G = 1: α = 1, β̂₁ = β̂₂ = λ_min); the discrete
  reference (1341–1352) is another clause. B:ass:offdiag (appendices.tex 799–800): C.1 for every
  benchmark coefficient. The proposition: over every filtered probability space and finite ν on a
  countably generated E, for T > 0, λ ≥ 0 and ξ₀ ∈ L²(Ω, ℱ₀), nonlinMeanCoeffs (exactly the printed
  coefficients, m as the state mean of the law argument and the terminal barycentre) is jointly
  Borel and satisfies Assumption 2.2 (ξ₀), Assumption 2.3 with L = 1 + 2λ, Assumption 2.5 with G =
  1, α = 1, β₁ = β₂ = λ̂ = 1 + (1 − √2)/10, Convention31 for every N with 1, L, λ̂, λ̂, Assumption
  C.1 with L_μ = L, and ω ≡ 0. Representation choices: "the base monotonicity bound" is Remark D.1's
  exact λ_min at the base setting (printed floor 0.95, appendices.tex 1051–1052); λ ≥ 0, T > 0, any
  finite ν and any ξ₀ contain the printed λ ∈ {0, 1}, T = 1, unit rate and N(0.75, 1); Assumption
  2.4 (G = 1) is not restated; the conjuncts beyond Assumption 2.5 are this benchmark's instances of
  Convention 3.1's and C.1's assertions and of "globally Lipschitz". The docstring matches the term.
  Change since the reading at 0f005307: B:conv:nodewise no longer names this declaration; the other
  two passages and the statement are unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nonlinmean_admiss ed839d34f480cba1cada2fdbbe75d62d by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:ssec:nonlinear-mean@85755c9d3e1c895042e26cb8dbca2e3ae72ad0ba0fcbdf465489e203105cb447 -->

* `APosteriori.PaperSpec.sec8_nonlinmean_admiss_every_t` (`B:conv:nodewise`). Reading at `3abc637a`.
  B:conv:nodewise (body.tex 341–342), here for the benchmark with nonlinear mean dependence of
  §6.2.2 (body.tex 1328–1339: T = 1, unit-rate Poisson noise, b = 0.2m − y, σ = 0.5 − z, h = 0.5 −
  u, f = x + 0.2m + λ tanh(m/0.5), g = x + 0.2m, λ ∈ {0, 1}; "the base monotonicity bound is
  preserved"). The proposition: over every filtered probability space and finite ν on a countably
  generated E, for T > 0 and λ ≥ 0, nonlinMeanCoeffs (benchCoeffs at G = 1, ā = c̄ = Ḡ = 1/5, β₁ =
  β₂ = 1, σ₀ = h₀ = 1/2, with λ tanh(m/0.5) added to f) satisfies Assumption 2.3 with L = 1 + 2λ,
  Assumption 2.5 with G = 1, α = 1, β₁ = β₂ = λ̂ = 1 + (1 − √2)/10 (Remark D.1's λ_min at the base
  setting), and LipInteriorAt (L), Mono27At (1, λ̂, λ̂) at every t ∈ [0, T], T included.
  Representation choices: λ ≥ 0, T > 0 and any finite ν contain λ ∈ {0, 1}, T = 1 and the unit rate;
  L is printed nowhere ("globally Lipschitz", line 1337); λ̂ is the exact eigenvalue, of which the
  printed 0.95 (appendices.tex 1051–1052) is a floor. The docstring matches the term. Change since
  the reading at 7bff188a: "the hypotheses" became "the conditions"; nothing else. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nonlinmean_admiss_every_t ed839d34f480cba114003c1e14e31679 by=claude-auditor source=B:conv:nodewise@fda60d1a384d76dde96ad173bc3450289970becac7d1073d4bc0762ea782897e -->

* `APosteriori.PaperSpec.sec8_sine_admiss` (`B:ass:offdiag`). Reading at `3abc637a`. B:ass:offdiag
  (appendices.tex 792–801), last sentence (799–800), here for the sine-terminal benchmark of §6.1.3
  (body.tex 1042–1058), none of whose coefficients depends on a law, so C.1 holds with any L_μ ≥ 0.
  The proposition: over every filtered probability space and σ-finite ν on a countably generated E,
  for T > 0, ε, k ≥ 0, a − εk > 0, β₂ > 0, any σ₀, h₀ and ξ₀ ∈ L²(Ω, ℱ₀), sineCoeffs is jointly
  Borel and satisfies Assumption 2.2 (ξ₀), Assumption 2.3 with L = max(β₂, a + εk), Assumption 2.5
  with G = 1, α = a − εk, β₁ = 0, β₂, Convention31 for every N with 1, L, 0, β₂, Assumption C.1 with
  L_μ = L, and ω ≡ 0. The C.1 conjunct is the passage's assertion for this benchmark, stated in the
  parameter range of the other conjuncts (ε, k ≥ 0, read as in `sec8_sine_admiss_every_t`), which
  the printed setting meets (α = 0.4, β₂ = 0.5). Representation choices: L_μ = L; the other
  conjuncts go beyond this passage. The docstring matches the term. Change since the reading at
  0f005307: B:conv:nodewise no longer names this declaration; the remaining passage and the
  statement are unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_admiss ed839d34f480cba14d9671c84d8f88c9 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf -->

* `APosteriori.PaperSpec.sec8_sine_admiss_every_t` (`B:conv:nodewise`). Reading at `3abc637a`.
  B:conv:nodewise (body.tex 341–342), here for the sine-terminal benchmark of §6.1.3 (body.tex
  1042–1058: b = 0, σ = σ₀, h = h₀, f = β₂x, g = ax + c_sin sin(kx); g′ ≥ a − c_sin k = 0.4 = α; β₁
  = 0, β₂ = 0.5, the square-case β₁ = 0 branch). The proposition: over every filtered probability
  space and σ-finite ν on a countably generated E, for T > 0, ε (for c_sin) ≥ 0, k ≥ 0, a − εk > 0,
  β₂ > 0 and any σ₀, h₀, sineCoeffs satisfies Assumption 2.3 with L = max(β₂, a + εk), Assumption
  2.5 with G = 1, α = a − εk, β₁ = 0, β₂, and LipInteriorAt (L), Mono27At (1, 0, β₂) at every t ∈
  [0, T], T included. Representation choices: ε, k ≥ 0 is not printed, but the printed bound g′ ≥ a
  − c_sin k needs c_sin k ≥ 0 and flipping both signs leaves g unchanged; a, c_sin, k are printed
  only through α = 0.4; L is printed nowhere; ν, T, σ₀, h₀ general. The docstring matches the term.
  Change since the reading at 7bff188a: "the hypotheses" became "the conditions"; nothing else.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_admiss_every_t ed839d34f480cba1ca790c0135ea101e by=claude-auditor source=B:conv:nodewise@fda60d1a384d76dde96ad173bc3450289970becac7d1073d4bc0762ea782897e -->

* `APosteriori.PaperSpec.sec8_training_bound` (`B:sec8:training-bound`). Reading at `3abc637a`.
  B:sec8:training-bound (body.tex 1297–1324, §6.2.1): the FBSNN network (t, x) ↦ (Y, Z, U)
  drives the forward-Euler state X̂, McKean–Vlasov terms are read at the training batch's
  empirical laws (μ̂ᵢ of the interior tuple at node i < N, ρ̂_N of X̂_N), the loss is
  𝓛 = E|Ŷ_N − g(X̂_N, ρ̂_N)|² + Σ_{i=0}^{N−1} τ⁻¹ E|Ŷᵢ₊₁ − Ŷᵢ + f̂ᵢτ − ẐᵢΔWᵢ − ∫Ûᵢ dΔÑᵢ|²,
  Eπ^train is (3.8) with the interior coefficients at μ̂ᵢ and the terminal datum at ρ̂_N, and,
  since for these forward-simulated candidates r₀ˣ = 0 and the forward per-step residuals vanish,
  (6.1) plus the terminal term give Eπ^train ≤ max(1, T)𝓛. The orthogonal martingale is scored
  as M̂ = 0 (convention after Definition 3.7). The proposition: for every B ≥ 1, N ≥ 1, n, m, d,
  σ-finite ν on a countably generated E, coefficients C, measure μ on Ω and batch 𝔅 (per particle
  b: states, integrands in ℝᵈ ⊕₂ L²(ν), and a realised increment map w ↦ I⁽ᵇ⁾ᵢ w), if T > 0, the
  batch is forward simulated (X⁽ᵇ⁾₀ = ξ⁽ᵇ⁾₀ and X⁽ᵇ⁾ᵢ₊₁ = X⁽ᵇ⁾ᵢ + τ b(tᵢ, Θ⁽ᵇ⁾ᵢ, μ̂ᵢ)
  + I⁽ᵇ⁾ᵢ (σ, h)(tᵢ, Θ⁽ᵇ⁾ᵢ, μ̂ᵢ), pointwise) and the defects are a.e. measurable, then
  (1/B)Σ_b(E|X₀ − ξ₀|² + E|e|²) + maxᵢ (1/B)Σ_b E|Cˣᵢ|² + maxᵢ (1/B)Σ_b E|Cʸᵢ|²
  ≤ max(1, T) · (1/B)Σ_b(E|e|² + τ⁻¹ Σ_{i<N} E|ρᵢ|²), with the coefficients read at μ̂ᵢ = (1/B)Σ_b
  δ_{Θ⁽ᵇ⁾ᵢ} and ρ̂_N = (1/B)Σ_b δ_{X⁽ᵇ⁾_N} and Cʸ carrying no M term. Representation choices: E is
  the particle average of [0, ∞]-valued integrals against an arbitrary μ (the Dirac mass at a
  realised batch gives the batch mean; μ = P gives the population mean), applied alike to 𝓛 and
  Eπ^train, the maxima taken of the averaged quantities; the increments are an arbitrary map, the
  network an arbitrary candidate, the coefficients arbitrary (the empirical law carries the
  particle mean the benchmark uses); a.e. measurability of the defects is an added regularity
  hypothesis. The lead-in fragment "architecture and optimiser in Table 3" and the split-sample
  sentence (1306–1308) are protocol. Broader only in the data. Changed since the earlier reading:
  the loss's sum now prints its range i = 0, …, N−1, which the Lean sum over `Fin N` had; the
  passage moved from 1327–1354. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_training_bound ed839d34f480cba195734bb056042892 by=claude-auditor source=B:sec8:training-bound@448f4f8e08ee1339e79e34ece44a9ee286eac9f976b1b5a970c5791fe38e063c -->

* `APosteriori.PaperSpec.sec9_inventory_components` (`B:fig:inventory-components`). Reading at
  `3abc637a`. B:fig:inventory-components (body.tex 1761–1765, Figure 6 caption, §7.2.4): panel
  (b) shows the components D_X, D_Y, D_Z, D_U of (1.2) over the same 90 checkpoints; D_M = 0
  since M̂ = M^π = 0; the jump term is D_U = Σ_{i=0}^{N−1} τν(E) E|Ûᵢ − Uᵢ^π|². Context: the
  inventory jumps are a Poisson process of rate ν(E) (§6.2.4), so jump integrands are scalars
  constant in the mark; M̂ = 0 is the scoring convention after Definition 3.7 and M^π = 0 the
  inventory reference. The proposition: in the standing setting with finite ν (countably
  generated E), any n, m, d, T and N ≥ 1 with T/N > 0, and two candidates Θ, Θ' ∈ 𝒮_π over
  `levyL2GridDriversEnl` whose jump integrands are the mark-constants u_{c,i}(ω), u'_{c,i}(ω)
  (`Lp.const`) and whose orthogonal martingales vanish identically: Dπ(Θ, Θ') = D_X + D_Y + D_Z +
  D_U + D_M, with D_X = maxₖ E|δXₖ|², D_Y = maxₖ E|δYₖ|², D_Z = Σᵢ τ Σ_c E|δZ_{c,i}|²,
  D_U = Σᵢ τ ν(E) Σ_c E|u_{c,i} − u'_{c,i}|², D_M = Σ_c E|δM_{c,N}|², and D_M = 0. Representation
  choices: Θ' is any candidate, the exact reference an instance; the constant-in-mark and M = 0
  hypotheses are pointwise in ω, whereas the reference gives M^π = 0 and Uᵢ^π = P_{i+1}h₀ only a.s.,
  so applying the statement to it passes through an a.s. modification, which leaves Dπ unchanged;
  ν(E) is (ν univ).toReal. The checkpoint count, the bands, K = 0 and panel (a) are figure
  content. Broader only in the data. Changed since the earlier reading: the sum in D_U now prints
  its range i = 0, …, N−1, which the Lean sum over `Fin N` had; the caption moved from 1791–1795.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_inventory_components ed839d34f480cba1693fcaed4270f57a by=claude-auditor source=B:fig:inventory-components@4039c2487d09fff13ea32c5ac0c9de70ce51a60a0e25fa36f8a819a9515bb8da -->

* `APosteriori.PaperSpec.sec9_nig_second_moments` (`B:sec9:second-moments`). Reading at `3abc637a`.
  B:sec9:second-moments (body.tex 1612–1615; this clause is 1613–1615): the exactly sampled NIG
  increments have the second moments required by the compensated-Poisson L²(ν) isometry over the
  feature span (1612–1613). Context, §6.1.6 (body.tex 1174–1216): J = 4 disjoint mark types, each
  with the symmetric NIG Lévy measure ν₀(de) = (δα/π)K₁(α|e|)/|e| de on ℝ∖{0}, ν = ∑_j δ_j ⊗ ν₀; the
  cell increments, NIG(α, 0, 0, δτ), are sampled as √V ξ with V inverse Gaussian and ξ standard
  normal, independent within each pair and across types; the features q_j(k, e) = 1{j=k}e, and every
  field has the form c_je. The proposition states: for α, δ, τ > 0, J ∈ ℕ and c, c' : Fin J → ℝ,
  under the product law of independent pairs (V_j, ξ_j), j < J, with V_j inverse Gaussian of mean
  δτ/α and shape (δτ)² and ξ_j ~ N(0, 1) independent of V_j, the increment ∑_j c_j√V_jξ_j has mean 0
  and E[(∑_j c_j√V_jξ_j)(∑_k c'_k√V_kξ_k)] = τ∫(c_je)(c'_je) d(count ⊗ ν₀)(j, e), the value the
  compensated-Poisson isometry gives the profiles (j, e) ↦ c_je over a cell of length τ, with ν₀
  defined from K₁ by its integral representation. Representation choices: the sampler as printed
  (the normal variance mixture), with the inverse-Gaussian parameters, not printed, that make √V ξ
  an NIG(α, 0, 0, δτ) variable; one cell with deterministic profile coefficients and unconditional
  moments, where the isometry is a conditional identity for F_{t_i}-measurable integrands, the
  conditional form following from the independence of the cell draw from F_{t_i}, which is the
  construction and is not stated; no cross moment with ΔW_i (the draws are independent of the
  Brownian increment by construction, and the sentence concerns the jump isometry); general α, δ and
  J, the printed δ = α and J = 4 instances; the feature span as the profiles c_je, which by
  1214–1215 contain every field. Compared with the earlier reading (passage then at body.tex
  1949–1953): the passage now names "the compensated-Poisson L²(ν) isometry" in place of "the L²(ν)
  isometry of Definition 3.3"; the required moments are the same. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_nig_second_moments ed839d34f480cba11363fe4471ad27f4 by=claude-auditor source=B:sec9:second-moments@11e8bf5a8cb94bb2fa68d4aa678235eaf33ca3d0ecf91277ea4fce7d62113c7e -->

* `APosteriori.PaperSpec.sec9_second_moments` (`B:sec9:second-moments`). Reading at `3abc637a`.
  B:sec9:second-moments (body.tex 1612–1615; this clause is 1612–1613): the compensated-Poisson
  L²(ν) isometry makes the direct jump contributions to Eπ and Dπ depend only on the driver's second
  moments over the feature span (the second sentence is read under sec8_infmark_completion and
  sec9_nig_second_moments). The proposition states: for a probability space, a real Hilbert space H,
  N ∈ ℕ and two grid drivers D, D' with integrands in H (node σ-algebras, step τ, and at each node a
  continuous linear map I_i from square-integrable ℱ_i-measurable H-valued integrands to L² with
  ‖I_iU‖² = τ‖U‖², values orthogonal to the square-integrable ℱ_i-measurable variables and
  ℱ_{i+1}-measurable) with the same τ and the same node σ-algebras, and adapted square-integrable
  integrands U, V for D and U' for D' with U'_i = U_i in L²: for every i, ⟨I_iU_i, I_iV_i⟩ = τ⟨U_i,
  V_i⟩; and for every set s of steps, ‖∑_{i∈s} I_iU_i‖² = τ∑_{i∈s}‖U_i‖² and ‖∑_{i∈s} I'_iU'_i‖² =
  ‖∑_{i∈s} I_iU_i‖². Representation choices: the compensated-Poisson isometry as the abstract
  isometry of the grid drivers (for a Lévy driver H = ℝᵈ ⊕₂ L²(ν) and I_i(z, u) = z·ΔW_i + ∫u dÑ_i;
  for the covariance-completed drive H is the feature span, the only space on which that drive has
  the isometry); "the direct jump contributions to Eπ" as the cross moments and cumulative energies
  of the step increments of adapted integrands, the stochastic-integral terms of the cumulative
  residuals, cross terms against the rest of a residual (which depend on the joint law, not only on
  second moments) being excluded as "direct" says and as the module docstring states; the jump term
  ∑_iτE‖δU_i‖²_{L²(ν)} of Dπ is driver-free and not restated; "depend only on the driver's second
  moments" as: these quantities are τ times inner products and norms of the integrands, hence equal
  for any two drivers with the same τ, the comparison being stated on one probability space and one
  node filtration (the first two conjuncts already fix the values for each driver separately, so
  this restricts nothing). Eπ and Dπ themselves do not occur in the proposition; the passage's link
  from these moments to Eπ and Dπ is read as above. Compared with the earlier reading (passage then
  at body.tex 1949–1953): the passage now names "the compensated-Poisson L²(ν) isometry" in place of
  "the L²(ν) isometry of Definition 3.3", Definition 3.3 no longer printing the increment
  identities; the isometry read is the same. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_second_moments ed839d34f480cba16f9975558a483f58 by=claude-auditor source=B:sec9:second-moments@11e8bf5a8cb94bb2fa68d4aa678235eaf33ca3d0ecf91277ea4fce7d62113c7e -->

* `APosteriori.PaperSpec.thm_cont` (`B:abstract`, `B:fig:regimes`, `B:intro:contributions`,
  `B:intro:opening`, `B:thm:cont`). Reading at `3abc637a`. B:thm:cont (body.tex 833–844, the
  first assertion; the rate at 845–851 is rem_cont_rate): under Assumptions 2.2–2.5 and 5.4 on
  the standing basis there are 0 < c ≤ C < ∞ and τ₀ > 0 such that for every 0 < τ < τ₀,
  (c Eπ − C(ω(τ)² + Reg(τ)))₊ ≤ Dc ≤ C(Eπ + ω(τ)² + Reg(τ)) (5.5), ω (5.3) and Reg (5.2) vanishing
  as τ → 0, the constants depending on those of Theorem 4.1 and on the solution's L²-moment bound;
  Dc is Definition 5.1 of a candidate (in 𝒮_π, §3.2) against the unique solution in 𝒮 of the §5
  preamble (710–713). B:abstract (aposteriori_master.tex 29–30): the estimate extends to
  continuous time up to a remainder that vanishes with the mesh. B:intro:opening (4–6) and
  B:intro:contributions (112–113): the same extension, "to the continuous-time error".
  B:fig:regimes (1567–1572): the plot is of Theorem 5.6, and "its lower bound is vacuous when
  Eπ = 0", which the proposition's c·0 − K(…) = 0 in [0, ∞] bears out; the rest is empirical. The
  proposition: τ₀ a function of (L, T, ‖G‖, c_G, α, β₁, β₂, compare m n), c and K functions of
  those and of freezeMoment (T(1 + 2(sup_t E|X_t|² + sup_t E|Y_t|²)) + 2(E∫|Z|² + E∫‖U‖²)), fixed
  first; on the enlarged basis, n, m ≥ 1, T > 0, under joint Borel measurability, Assumptions
  2.2–2.5 and CoeffTimeRegular (Assumption 5.4), for every solution in 𝒮 (ContinuousSolution):
  τ₀ > 0, 0 < c ≤ K < ∞, ω(T/N)² + Reg(T/N) → 0 as N → ∞, and for every N ≥ 1 with T/N < τ₀ and
  every candidate Θ ∈ 𝒮_π, c Eπ − K(ω(T/N)² + Reg(T/N)) ≤ Dc ≤ K(Eπ + ω(T/N)² + Reg(T/N)), the
  truncated subtraction of [0, ∞] giving (·)₊. Representation choices: τ = T/N on uniform grids
  and "as τ → 0" as N → ∞; ω, Reg and Dc in [0, ∞] (a grid with ω = ∞ makes both bounds trivial);
  the moment bound as freezeMoment; τ₀ independent of the moment; every solution in 𝒮 (the unique
  one; existence is cited); no Convention 3.1 hypothesis, as printed (Remark 3.2 supplies it under
  Assumption 5.4). Faithful to Theorem 5.6, B:intro:opening, B:intro:contributions and
  B:fig:regimes. Against B:abstract the candidate class is narrower: the abstract's approximation
  is only square integrable and adapted, and for a non-admissible M̂ the lower bound of (5.5)
  fails (Findings 1). Changed since the earlier reading: the contributions sentence now reads
  "extends the two-sided estimate to the continuous-time error, up to a discretisation
  remainder"; the abstract loses the admissibility qualifier; the theorem is unchanged. Verdict:
  faithful with representation choices to Theorem 5.6; NARROWER than B:abstract (the printed
  prose overclaims).
  <!-- spec-review: APosteriori.PaperSpec.thm_cont ed839d34f480cba1bc0b6f5034ece1ba by=claude-auditor source=B:thm:cont@9967c19295e94fb2b87ed7c60296b15cf870c48282f70785dad1a75c207764ab source=B:abstract@b33298a864226e96d8c0e5b8e1c74deb868953df499d528a4dfd9266a0a079bd source=B:intro:opening@c386c9738dfc27f101dd6f8196fee34d2ed6691e9d9e49aa4e066756e201ec59 source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce source=B:fig:regimes@d0848edb3a368272e0168556ce571548ca31fe522ab74e9f1ffe3b9252dc6d44 -->

* `APosteriori.PaperSpec.thm_discrete` (`B:abstract`, `B:eq:intro-equiv`, `B:intro:contributions`,
  `B:intro:equiv`, `B:intro:opening`, `B:thm:discrete`). Reading at `3abc637a`. B:thm:discrete
  (body.tex 537–565, (4.3) at 559–564): with the representatives of Convention 3.1, under
  Assumptions 2.2–2.5, for 0 < τ < τ₀, c Eπ ≤ Dπ ≤ C Eπ with c := C_eff⁻¹ and the constants of
  (i)–(ii), for candidates Θ̂ ∈ 𝒮_π (§3.2). B:abstract (aposteriori_master.tex 19–26): a
  two-sided estimate under full-tuple law dependence (law of (X, Y, Z, U)) with σ-finite
  intensity, for "a square-integrable adapted grid approximation", the equivalence
  c Eπ ≤ Dπ ≤ C Eπ against the exact Euler solution under monotonicity on fine grids.
  B:intro:opening (4–6): computable two-sided estimates under full-tuple law dependence.
  B:intro:contributions (107–108): Theorem 4.1 gives the two-sided discrete estimate with
  full-tuple law dependence and an L²(ν)-valued jump integrand. B:intro:equiv and
  B:eq:intro-equiv (54–60): (1.4) on fine grids under the monotonicity assumption of §2, for the
  candidate of line 37, "a square-integrable adapted candidate". The proposition: C_eff(L, T) and K
  with 0 < C_eff(L, T) ≤ K(1 + T)²(1 + L)² for L, T ≥ 0, and τ₀, C functions of (L, T, ‖G‖,
  s_min(G)⁻², α, β₁, β₂, compare m n), all fixed before the dimensions, the mark space and the
  basis; on the enlarged basis (any σ-finite countably generated ν, coefficients with law argument
  in P₂(ℋ), h valued in L²(ν; ℝⁿ)), n, m ≥ 1, T > 0, under joint Borel measurability and
  Assumptions 2.2–2.5 (rank G = min(m, n)): τ₀ > 0 and, for every N ≥ 1 with Convention31 at N and
  T/N < τ₀, every exact solution Θπ with X₀ = ξ₀ a.s. and every candidate Θ ∈ 𝒮_π,
  C_eff⁻¹ Eπ ≤ Dπ ≤ C Eπ. Representation choices: "with the constants from (i)–(ii)" as constants
  of the printed kind quantified here (C_eff of the printed growth, positive so that c is
  defined; τ₀, C of the printed dependence), not literally the witnesses of thm_eff and thm_rel;
  Convention 3.1 at the grid with the assumption constants; "under a monotonicity condition"
  (abstract, §1) as shorthand for Assumptions 2.2–2.5. Faithful to Theorem 4.1, B:intro:opening
  and B:intro:contributions. NARROWER than B:abstract, B:intro:equiv and B:eq:intro-equiv as now
  printed: they describe the candidate only as square integrable and adapted, the proposition
  requires M̂ admissible, and without admissibility (1.4) is false (Findings 1). Changed since the
  earlier reading: "with an admissible orthogonal-martingale component" is deleted from the
  abstract and from line 37; Theorem 4.1 is unchanged. Verdict: faithful with representation
  choices to Theorem 4.1; NARROWER than B:abstract, B:intro:equiv and B:eq:intro-equiv (the printed
  prose overclaims).
  <!-- spec-review: APosteriori.PaperSpec.thm_discrete ed839d34f480cba104a4aad1f4e3d993 by=claude-auditor source=B:thm:discrete@b12cd0dad26f0bbd9f1721c8cebd272d9803ce62c28eb0ab6994be7ca6e05f7a source=B:abstract@b33298a864226e96d8c0e5b8e1c74deb868953df499d528a4dfd9266a0a079bd source=B:intro:opening@c386c9738dfc27f101dd6f8196fee34d2ed6691e9d9e49aa4e066756e201ec59 source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce source=B:eq:intro-equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 -->

* `APosteriori.PaperSpec.thm_discrete_printed` (`B:abstract`, `B:intro:equiv`,
  `B:eq:intro-equiv`). Reading at `3abc637a`.
  The passages:
  - B:abstract (aposteriori_master.tex 19–35): "For a square-integrable adapted grid
    approximation, we define a computable residual estimator Eπ from its boundary and
    discrete-equation defects" (22–23). Then "Under a monotonicity condition and on sufficiently
    fine grids, Eπ is equivalent to the squared discrete error Dπ against the exact Euler
    solution: c Eπ ≤ Dπ ≤ C Eπ" (24–26).
  - B:intro:equiv (body.tex 54–60): Theorem 4.1 shows Eπ and Dπ equivalent on sufficiently
    fine grids under the monotonicity assumption of §2, which is (1.4). The objects are those of
    (1.2) (39–46) and (1.3) (47–54) for the candidate of 33–37, "a square-integrable adapted
    candidate" Θ̂ = (X̂, Ŷ, Ẑ, Û, M̂), whose C^X and C^Y are those of Definition 3.7 (510–521).
    No condition is placed on M̂.
  - B:eq:intro-equiv (body.tex 54–60): the display (1.4) in the same sentence.

  The proposition quantifies over every basis in `Type`, every σ-finite countably generated
  mark space, n, m ≥ 1, d, T > 0, L, α, β₁, β₂, G, C and ξ₀. Under joint Borel measurability,
  Assumptions 2.2–2.5 and rank G = min(m, n), it states:
  - there is τ₀ > 0 such that, for every N ≥ 1 with Convention 3.1 and 0 < T/N < τ₀ and every
    exact Euler solution Θπ (`IsScheme`, `Follows`, X₀ = ξ₀ a.s.),
  - there are c > 0 and C′ such that, for every Θ ∈ 𝒮_π and every square-integrable adapted M̂
    (no M̂₀ = 0, no admissibility), c·`epiWith`(Θ, M̂) ≤ `dpiWith`(Θ, M̂; Θπ) ≤ C′·`epiWith`.

  Objects. The tuple (X̂, Ŷ, Ẑ, Û, M̂) is the states and integrands of Θ with M̂. Θ's own
  martingale is unused, and any square-integrable adapted (X̂, Ŷ, Ẑ, Û) is the state of some
  Θ ∈ 𝒮_π (complete it with M = 0). So the class is exactly the printed square-integrable
  adapted tuples, up to strong measurability. `epiWith` is (1.3)/(3.8) with M̂ in C^Y, the
  coefficients read along (X̂, Ŷ, Ẑ, Û) at their own laws. `dpiWith` is (1.2) with
  E|M̂_N − M̄_N|². These are the printed objects for such a candidate.

  It is no stronger than printed:
  - It assumes all hypotheses of Theorem 4.1, which is more than "a monotonicity condition".
  - τ₀ depends on the whole model, and c, C′ on the grid and on Θπ. They are uniform only over
    candidates.
  - Universes are fixed at 0.
  Each of these weakens the statement. Uniformity over candidates is what "equivalent" and the
  display mean. The counterexample (Dπ = 0 < 1 ≤ Eπ) also refutes the candidate-wise reading,
  so this choice does not affect the refutation.

  Refutation (`not_thm_discrete_printed`, `NonAdmissibleCandidate.lean`):
  - It works at the benchmark of Theorem 4.1 (`sec4_hypotheses`: n = m = d = 1, ν = δ₀, T = 1;
    all hypotheses, with Convention 3.1 and an exact solution for N ≥ N₀).
  - It takes N = N₀ + 2 + ⌈τ₀⁻¹⌉, so N ≥ 2 and T/N < τ₀.
  - The candidate is Θπ's states and integrands with M̂ = Mπ + 1_{i=1}, which is square
    integrable and adapted. Then Dπ = 0, because (1.2) reads only M̂_N, and C^Y₀ = −1, so
    Eπ ≥ 1.
  This is the counterexample the claims name. Here M̂ is not admissible: E[ΔM̂₀ | ℱ₀] = 1.

  Correction: `thm_discrete` is Theorem 4.1 for Θ̂ ∈ 𝒮_π (§3.2, 501–503), with τ₀ and C
  functions of the printed constants and c = C_eff⁻¹. It is the right correction: it restores
  the qualifier printed at `0f005307` ("with an admissible orthogonal-martingale component"). It
  implies the printed statement restricted to admissible M̂ (take M̂ = Θ.M), and it is the
  theorem §1 cites.

  Verdict: faithful with representation choices (a fair, not stronger, reading of all three
  passages). This resolves the finding that prompted it: the earlier reading
  of the first round (its Finding 1) found `thm_discrete` NARROWER than the abstract and §1
  after `3abc637a` deleted the admissibility qualifier. The literal claim is now refuted beside
  its correction. The docstring matches the term, and its numbers ((1.4), Theorem 4.1,
  Convention 3.1, §1) are those of `3abc637a`.
  <!-- retired spec-review: APosteriori.PaperSpec.thm_discrete_printed ed839d34f480cba1546a0c4e65ce1a6a by=claude-auditor source=B:abstract@b33298a864226e96d8c0e5b8e1c74deb868953df499d528a4dfd9266a0a079bd source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:eq:intro-equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 -->

* `APosteriori.PaperSpec.thm_eff` (`B:abstract`, `B:intro:contributions`, `B:intro:equiv`,
  `B:thm:discrete`). Reading at `3abc637a`. B:thm:discrete (body.tex 537–548, item (i)): with the
  representatives of Convention 3.1 and under Assumption 2.3, whenever (3.1)–(3.2) has a solution
  Θπ, Eπ ≤ C_eff Dπ (Dπ against Θπ) on any grid, with C_eff ≲ (1 + T)²(1 + L)² depending only on L
  and T; Eπ and Dπ are those of a candidate Θ̂ ∈ 𝒮_π (§3.2, 501–506). B:abstract
  (aposteriori_master.tex 27–28): "Efficiency requires neither monotonicity nor a mesh
  restriction", said of the approximations of lines 22–23, now "a square-integrable adapted grid
  approximation". B:intro:contributions (109): "Its efficiency bound requires only Lipschitz
  continuity". B:intro:equiv (54–60): "its efficiency half holds on arbitrary grids", of Eπ and Dπ
  of (1.2)–(1.3) for the candidate of line 37, now "a square-integrable adapted candidate". The
  proposition: C_eff : ℝ → ℝ → ℝ and K with C_eff(L, T) ≤ K(1 + T)²(1 + L)² for L, T ≥ 0, fixed
  first; for every basis, mark space, n, m, d, T, L, C, ξ₀ and N ≥ 1 with T/N > 0, under joint
  Borel measurability, Assumption 2.3 with L and LipInteriorAt with L at every node i < N, every
  exact solution Θπ (IsScheme, Follows, X₀ = ξ₀ a.s.) and every candidate Θ ∈ 𝒮_π (HVecCand:
  square integrable, adapted, M admissible with M₀ = 0): Eπ(Θ) ≤ C_eff(L, T) Dπ(Θ, Θπ). No
  Assumption 2.2, no G, no Assumption 2.5, no mesh condition. Representation choices: "≲" as an
  absolute K; Convention 3.1 as its Lipschitz half, the only half item (i) uses; "whenever a
  solution exists" as every exact solution in 𝒮_π; "any grid" as every uniform grid T/N; "only
  Lipschitz continuity" as Assumption 2.3 with the standing joint Borel measurability and the node
  representatives. Faithful to item (i) and to B:intro:contributions, and to the
  monotonicity-and-mesh content of B:abstract and B:intro:equiv. NARROWER than B:abstract and
  B:intro:equiv as now printed: their candidate is any square-integrable adapted tuple, the
  proposition's has an admissible M̂, and for a non-admissible M̂ the printed efficiency is false
  (Findings 1). Changed since the earlier reading: `0f005307` printed "with an admissible
  orthogonal-martingale component" in both the abstract and the introduction; `3abc637a` deletes
  it. Verdict: faithful with representation choices to Theorem 4.1(i) and B:intro:contributions;
  NARROWER than B:abstract and B:intro:equiv (the printed prose overclaims).
  <!-- spec-review: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-auditor source=B:thm:discrete@b12cd0dad26f0bbd9f1721c8cebd272d9803ce62c28eb0ab6994be7ca6e05f7a source=B:abstract@b33298a864226e96d8c0e5b8e1c74deb868953df499d528a4dfd9266a0a079bd source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce -->

* `APosteriori.PaperSpec.thm_eff_printed` (`B:abstract`, `B:intro:equiv`). Reading at `3abc637a`.
  The same reader first read an earlier form, which took only the hypotheses of Theorem 4.1(i);
  that reading:
    The passages:
    - B:abstract (aposteriori_master.tex 27–28): "Efficiency requires neither monotonicity nor a
      mesh restriction". This is said of the approximations of 22–23, "a square-integrable
      adapted grid approximation".
    - B:intro:equiv (body.tex 60): "while its efficiency half holds on arbitrary grids", for the
      candidate of line 37.
    - Context: Theorem 4.1(i) (540–548) assumes Assumption 2.3 only. §1 (A) (line 109, not a
      claim of this clause) says "Its efficiency bound requires only Lipschitz continuity".
    
    The proposition: for every basis in `Type`, mark space, n, m, d, T, L, C, ξ₀ and N ≥ 1 with
    T/N > 0, assume joint Borel measurability, Assumption 2.3 and its interior bound at the nodes
    i < N. Then for every exact solution Θπ with X₀ = ξ₀ there is C_eff such that
    `epiWith`(Θ, M̂) ≤ C_eff·`dpiWith`(Θ, M̂; Θπ) for every Θ ∈ 𝒮_π and every square-integrable
    adapted M̂.
    Representation choices:
    - The hypotheses are those of Theorem 4.1(i), as in `thm_eff`.
    - "Arbitrary grids" is every N.
    - C_eff may depend on the model, the grid and Θπ, which is the weakest form.
    - The candidate class and objects are as in `thm_discrete_printed`.
    
    Fairness:
    - Against the abstract the reading is fair. It lifts exactly monotonicity and the mesh
      restriction, and keeps what Theorem 4.1(i) assumes.
    - Against lines 54–60 read alone it is stronger than the sentence. The sentence lifts only the
      mesh restriction, while the proposition also drops the monotonicity assumption of §2 and
      with it Assumptions 2.2, 2.4 and 2.5 and the monotone half of Convention 3.1. §1's context
      (line 109) and Theorem 4.1(i) support the stronger reading.
    - The benchmark used in the refutation satisfies all of Theorem 4.1's hypotheses. So the
      weaker statement, with Theorem 4.1's hypotheses and Convention 3.1 at the grid but no mesh
      restriction, is refuted by the same proof. It would be the weakest reading of both passages
      (Findings 1).
    
    Refutation (`not_thm_eff_printed`): the same tuple at N = N₀ + 2 gives
    Eπ ≥ 1 > 0 = C_eff·Dπ. It is the named counterexample.
    Correction: `thm_eff` is Theorem 4.1(i) for Θ̂ ∈ 𝒮_π on every grid under Lipschitz alone,
    with C_eff(L, T) ≲ (1 + T)²(1 + L)². It is the right correction.
    
    Verdict: faithful with representation choices for B:abstract. For B:intro:equiv it is a fair
    reading only through §1's context, and BROADER-ONLY-IN-HYPOTHESES than lines 54–60 read alone
    (Findings 1). It resolves the earlier finding (`g3b_out.md` Finding 1) for the efficiency half.
    The docstring matches the term, and its numbers (Theorem 4.1(i), §1) are correct.

  The second reading, of the form recorded here:
  The passages:
  - B:abstract (aposteriori_master.tex 27–28): "Efficiency requires neither monotonicity nor a
    mesh restriction". This is said of the approximations of 22–23, "a square-integrable
    adapted grid approximation", whose estimator and error are those of 22–27.
  - B:intro:equiv (body.tex 54–60): Theorem 4.1 shows Eπ and Dπ equivalent on sufficiently fine
    grids "under the monotonicity assumption of Section 2, (1.4), while its efficiency half holds
    on arbitrary grids". The candidate is that of line 37, "a square-integrable adapted
    candidate" Θ̂ = (X̂, Ŷ, Ẑ, Û, M̂), with Dπ (1.2) and Eπ (1.3).

  The proposition quantifies over every basis in `Type`, every σ-finite countably generated
  mark space, n, m ≥ 1, d, T > 0, L, α, β₁, β₂, G, C and ξ₀. Under joint Borel measurability,
  Assumptions 2.2–2.5 and rank G = min(m, n), it states:
  - for every N ≥ 1 with τ = T/N > 0 at which Convention 3.1 holds (with L, β₁, β₂), with no
    mesh restriction, and every exact Euler solution Θπ (`IsScheme`, `Follows`, X₀ = ξ₀ a.s.),
  - there is C_eff such that `epiWith`(Θ, M̂) ≤ C_eff·`dpiWith`(Θ, M̂; Θπ) for every Θ ∈ 𝒮_π
    and every square-integrable adapted M̂.

  Representation choices:
  - "Arbitrary grids" is every uniform grid N ≥ 1, with Convention 3.1 assumed on it.
  - C_eff may depend on the model, the grid and Θπ, and is uniform only over candidates.
  - Universes are fixed at 0.
  - The candidate class and the objects (`epiWith`, `dpiWith`: (1.3)/(3.8) and (1.2) with M̂ in
    place of the admissible martingale) are as in `thm_discrete_printed`, read in the earlier
    entry.
  - The hypotheses are all those of Theorem 4.1, monotonicity included.

  It is no stronger than either passage:
  - §1 lifts only the mesh restriction, and the proposition keeps monotonicity and lifts only
    the mesh restriction.
  - The abstract lifts both monotonicity and the mesh restriction, so a statement that keeps
    monotonicity is weaker than the abstract's.
  - Constants depending on the grid and Θπ weaken it further.
  - The counterexample has Dπ = 0 < 1 ≤ Eπ, so it also refutes a candidate-wise reading of
    C_eff.
  It is therefore the weakest fair reading of both passages.

  Refutation (`not_thm_eff_printed`):
  - It works at the benchmark of `sec4_hypotheses` (n = m = d = 1, ν = δ₀, T = 1). It supplies
    joint Borel measurability, Assumptions 2.2, 2.3 and 2.5, rank 1 = min(1, 1), and, for every
    N ≥ N₀, Convention 3.1 with an exact solution.
  - It takes N = N₀ + 2, so N ≥ 2, and passes every hypothesis (hJ, h22, h23, hG, h25, h31).
  - The candidate is Θπ's states and integrands with M̂ = Mπ + 1_{i=1}
    (`exists_dpiWith_eq_zero_le_epiWith`). Then Dπ = 0 and Eπ ≥ 1, so Eπ ≤ C_eff·0 fails.
  This is the counterexample the claims name, and M̂ is not admissible.

  Correction: `thm_eff` is Theorem 4.1(i) for Θ̂ ∈ 𝒮_π on every grid under Lipschitz continuity
  alone, with C_eff(L, T) ≲ (1 + T)²(1 + L)². It is still the right correction: it restores the
  admissibility of M̂, and it is stronger than the corrected printed reading in its hypotheses,
  which a correction may be.

  The docstring matches the term, and its numbers (Theorem 4.1, Convention 3.1, (1.4), §1) are
  those of `3abc637a`. Its parenthesis "(§1 lifts only the mesh restriction; the abstract lifts
  both)" describes the passages, not the history of the change.

  Verdict: faithful with representation choices, a fair reading of both B:abstract and
  B:intro:equiv.

  What changed since the earlier reading below the entry's first line:
  - The hypotheses were those of Theorem 4.1(i): joint Borel measurability, Assumption 2.3 and
    the node Lipschitz bound. They are now all of Theorem 4.1's, with n, m ≥ 1, T > 0 and
    Convention 3.1 at the grid, still with no mesh restriction.
  - The refutation now passes these hypotheses from `sec4_hypotheses`.
  My earlier Finding 1, that it was BROADER-ONLY-IN-HYPOTHESES than body.tex 54–60, is
  resolved. One loose end is outside the declaration: the clause name in `claims.json` still
  says "without monotonicity" (Findings 1).
  <!-- retired spec-review: APosteriori.PaperSpec.thm_eff_printed ed839d34f480cba189905a24bf50bb07 by=claude-auditor source=B:abstract@b33298a864226e96d8c0e5b8e1c74deb868953df499d528a4dfd9266a0a079bd source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 -->

* `APosteriori.PaperSpec.thm_rel` (`B:intro:contributions`, `B:thm:discrete`). Reading at
  `3abc637a`. B:thm:discrete (body.tex 537–538 and item (ii), 550–556): with the representatives
  of Convention 3.1 and under Assumptions 2.2–2.5 there are τ₀ > 0 and C < ∞, depending only on
  L, T, ‖G‖, c_G, α, β₁, β₂ and the rank case, such that Dπ ≤ C Eπ for every 0 < τ < τ₀; Dπ is
  (1.2) against the exact Euler solution and Eπ is Definition 3.7 of a candidate Θ̂ ∈ 𝒮_π (§3.2,
  501–506). B:intro:contributions (109–110): "reliability additionally requires monotonicity and
  a sufficiently fine grid". The proposition: τ₀ and C are functions of (L, T, ‖G‖, s_min(G)⁻², α,
  β₁, β₂, compare m n), fixed first; on the enlarged basis, n, m ≥ 1, T > 0, under joint Borel
  measurability and Assumptions 2.2–2.5 (rank G = min(m, n)): τ₀ > 0 at these data, and for every
  N ≥ 1 with Convention31 at N (same L, G, β₁, β₂) and T/N < τ₀, every exact solution Θπ with
  X₀ = ξ₀ a.s. and every candidate Θ ∈ 𝒮_π (HVecCand), Dπ(Θ, Θπ) ≤ C Eπ(Θ), Eπ evaluated along
  the candidate at its own laws. Representation choices: constants as functions quantified first;
  Convention 3.1 at the grid with the assumption constants (the reading under which "depending
  only on L, …, β₂" is meaningful); "the exact Euler solution" as every exact solution, its
  existence being Theorem 3.6 (thm_wp), not re-asserted here. The contributions sentence names
  monotonicity and the fine grid; the proposition, like item (ii), also assumes Assumption 2.2 and
  the full rank of G. The sentence says what reliability needs beyond efficiency, not a complete
  list ("requires", not "only"), so it is not contradicted; read as a sufficiency statement it
  would omit Assumption 2.2 (Findings 3, minor). Changed since the earlier reading: "uses" became
  "requires" in the sentence; item (ii) is unchanged. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_rel ed839d34f480cba1a7b3008b207f9315 by=claude-auditor source=B:thm:discrete@b12cd0dad26f0bbd9f1721c8cebd272d9803ce62c28eb0ab6994be7ca6e05f7a source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce -->

* `APosteriori.PaperSpec.thm_wp` (`B:intro:contributions`, `B:thm:wp`). Reading at `3abc637a`.
  B:thm:wp (body.tex 489–494; proof 495–498): under Assumptions 2.2–2.5 and Convention 3.1 there
  is τ₀ > 0 such that for every τ < τ₀ the Euler scheme (3.1)–(3.2) has a unique solution
  Θπ ∈ 𝒮_π. B:intro:contributions (110–111): "We also establish … well-posedness of the Euler
  scheme". The proposition: on the enlarged basis, n, m ≥ 1, T > 0, under joint Borel
  measurability and Assumptions 2.2–2.5 (rank G = min(m, n)), there is τ₀ > 0 such that for
  every N ≥ 1 with Convention31 at N (same L, G, β₁, β₂) and T/N < τ₀ there is an HVecTuple Θπ (in
  𝒮_π: square integrable, adapted, M admissible with M₀ = 0) with IsScheme, Follows and X₀ = ξ₀
  a.s., and every other such tuple agrees with it a.s. in X, Y, the integrand pair (Z, U) and M at
  every node. Representation choices: τ₀ chosen after the data (the theorem states no
  dependence); Convention 3.1 as a per-grid hypothesis with the assumption constants (weaker than
  a standing all-grid hypothesis); "solution of (3.1)–(3.2)" as IsScheme with the coefficients
  along the tuple at its own laws (Follows) and the initial condition; uniqueness componentwise
  a.s. in 𝒮_π. Neither broader nor narrower. Changed since the earlier reading: only the proof
  (uniqueness now "follows from Proposition 3.5 with zero perturbation data"); the statement is
  unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_wp ed839d34f480cba124fd69790cad6514 by=claude-auditor source=B:thm:wp@3d73bb7b14fa260bc492fc13666774d59273f26f67dafcff5ae48b6aef7b8a6a source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce -->

## Readings at `8d96ee2b`

After the re-pin to `8d96ee2b`, eight `claude-auditor` sessions read every statement of the paper
with the instruction to find a defect in each (the adversarial audit of 2026-10-23); the statements
it found narrower or of the wrong object were restated, and the scope notes corrected. Each
statement whose passage, clause or proposition changed at the re-pin or after the audit is then
read by `claude-auditor` beside every passage of `8d96ee2b` that names it, the statement first and
an earlier reading only afterwards; each entry says what changed since and whether the audit's
findings are resolved. The readings were made in five rounds: the first by six readers, the second
by two after the first round's findings had restated or added statements, the third to the fifth
by one reader each after the findings of the round before (`scope.md`, "Re-pin to `8d96ee2b` and
the adversarial audit"). A statement read in several rounds carries its later readings after its
first. Docstrings flagged by the readings were corrected afterwards; the terms, and so the
hashes, are unchanged.

* `APosteriori.PaperSpec.app_exact_eff_shifts` (`B:app:exact-eff-shifts`). Reading at
  `8d96ee2b`. B:app:exact-eff-shifts (appendices.tex 960–963, the end of the Appendix D.1
  computation for Remark 6.1): in the scalar state-law affine benchmark (lines 935–937), with the
  integrand perturbations Vᵢ = Ẑᵢ − Zᵢ, Hᵢ = Ûᵢ − Uᵢ and A := Σ_{i=0}^{N−1} τ E[|Vᵢ|² +
  ‖Hᵢ‖²_{L²(ν)}] (line 942), τ = T/N and ‖u‖²_{L²(ν)} = ∫ |u(e)|² ν(de) (body.tex 163): for a
  real constant ε the deterministic Brownian shift Vᵢ = ε, Hᵢ = 0 gives A = ε²T, and, for
  ν(E) < ∞, the constant-in-mark jump shift Hᵢ(e) = ε, Vᵢ = 0 gives A = ε²ν(E)T. The sentence
  asserts values of A only; "In particular" ties them to Dπ = A, Eπ = (1 + β₁²)A (lines 955–959),
  which is `rem_exact_effectivity` (B:rem:exact-effectivity), as the scope note says. The
  proposition: for every probability space (Ω, P), every measurable space E with any measure ν,
  all real T, ε and N ≥ 1, Σ_{i<N} (T/N) ∫ (|ε|² + ∫ |0|² dν) dP = ε²T, and, if ν is finite,
  Σ_{i<N} (T/N) ∫ (|0|² + ∫ |ε|² dν) dP = ε²·ν(E)·T with ν(E) = (ν univ).toReal.
  Representation choices: A is written out with the shift substituted, not as a functional of
  integrand processes (constants are F_{tᵢ}-measurable and square integrable, so they are
  perturbations the computation allows); E is the Bochner integral over P; the L²(ν) norm is
  ∫ |Hᵢ(e)|² ν(de), whose Bochner value is ε²ν(E) exactly because ν is finite ("for ν(E) < ∞" is
  `IsFiniteMeasure ν`; the Brownian half needs no finiteness and carries none); Vᵢ and Hᵢ(e) are
  real, as the scalar benchmark has them. Broader than printed only in the data (any T, any P, any
  mark space); the benchmark's case (T = 1, one mark) is an instance. The identity is arithmetic,
  as the printed sentence is. Witness `app_exact_eff_shifts_hypotheses`: δ₀ is a probability,
  N = 1 > 0 and ν = δ₀ is finite with ν(E) = 1, so the hypotheses hold together, non-degenerately
  for the jump half; P = δ₀ carries no Brownian motion, but the proposition asks of P only that it
  be a probability. Docstrings: the quotation is verbatim; "Appendix D.1" and "Remark 6.1" are
  the numbers at `8d96ee2b` (the remark is the first numbered environment of §6, body.tex 950).
  Changed since the reading at `3abc637a`: the printed shift is now ε (it was εζ, ζ undefined in
  the passage) and the statement was restated to ε; the sentence is now lines 960–963. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_exact_eff_shifts ed839d34f480cba1fa2d6a0939d9154c by=claude-auditor source=B:app:exact-eff-shifts@64a7216fb9dd25cbbf30e3dc18eb23e81234e11c82bd77f784995154fa33448f -->

* `APosteriori.PaperSpec.app_inventory_admissible` (`B:app:inv-admiss`, `B:ass:offdiag`,
  `B:ssec:lqinv`). Reading at `8d96ee2b`. B:app:inv-admiss (appendices.tex 967–1006, Appendix
  D.2), for the Hamiltonian system of §6.2.4 (body.tex 1400–1406: b = −κX − ām − R⁻¹Y, σ = σ₀,
  h = h₀, f = −κY − āE[Y] + Q(X − m) + Q̄m, g = Q_T(X_T − m_T) + Q̄_T m_T, m = E[X]): "The
  benchmark satisfies Assumptions 2.2–2.5, so Theorem 4.1 applies" (967–968); "Take G = 1 (scalar
  n = m = d = 1; Assumption 2.4 holds with c_G = 1)" (970–971); Assumption 2.5 over law-consistent
  inputs (971–973); "One obtains β₁ = 0, β₂ = min{Q, Q̄} > 0 and terminal α = min(Q_T, Q̄_T) > 0,
  under cost-positivity Q, Q̄, R, Q_T, Q̄_T > 0 alone" (1000–1001), so with no restriction on κ, ā.
  B:ass:offdiag (appendices.tex 793–802, Assumption C.1), last sentence (800–801): every
  benchmark coefficient is globally Lipschitz in its measure argument and satisfies C.1.
  B:ssec:lqinv (body.tex 1416–1418): h₀ is independent of U, so the model lies in the β₁ = 0,
  G-injective branch of Assumption 2.5. The proposition: over every filtered probability space and
  σ-finite ν on a countably generated E, for n ≥ 1, any d, T > 0, any κ, ā, σ₀ ∈ ℝ^{n×d},
  h₀ ∈ L²(ν; ℝⁿ), R, Q, Q̄, Q_T, Q̄_T > 0 and every strongly F₀-measurable ξ₀ ∈ L²(P), with
  C = `inventoryCoeffs` (exactly the displayed system, the adjoint term −ā m_Y(μ) included) and
  L = max(|κ| + |R|⁻¹ + |Q| + 2|ā| + |Q̄ − Q|, |Q_T| + |Q̄_T − Q_T|): the joint Borel
  measurability of §2.2; Assumption 2.2 with ξ₀; Assumption 2.3 with L; Assumption 2.5 with
  G = I_n, α = min(Q_T, Q̄_T), β₁ = 0, β₂ = min(Q, Q̄) (admissible constants included, which give
  α > 0 and β₂ > 0); rank I_n = min(n, n) and (s_min(I_n)²)⁻¹ = 1 (Assumption 2.4 with c_G = 1);
  Convention 3.1 on every grid with I_n, L, 0, min(Q, Q̄); Assumption C.1 with L_μ = L; and
  Assumption 5.4. What each passage gets: D.2's first sentence is the block of joint Borel
  measurability, Assumptions 2.2–2.5 and Convention 3.1, which are the hypotheses of Theorem 4.1
  (body.tex 536–563), "applies" being read as "its hypotheses hold"; the constants and "alone" are
  the Assumption 2.5 conjunct under no hypothesis on κ, ā; C.1's last sentence is the AssumptionC1
  conjunct; §6.2.4 is the Assumption 2.5 conjunct at β₁ = 0 with the injective G = I_n (that β₁
  must be 0 is `app_inventory_beta1_forced`). Representation choices: the vector system with
  G = I_n and scalar parameters, the printed scalar case n = m = d = 1 an instance; any σ-finite ν
  and h₀ ∈ L²(ν) where the paper has a constant h₀ against a Poisson process of rate ν(E); diagonal
  inputs (Θ, Law Θ) as the law-consistent inputs; an explicit L where D.2 prints none, reused as
  L_μ; Convention 3.1 at the nodes i < N; the pairing expectations of Assumption 2.5 required to
  exist. Stronger than D.2 prints, harmlessly: Assumption 5.4 and the explicit L. Not narrower:
  the only hypotheses beyond cost positivity are n ≥ 1, T > 0 and the conditions on ξ₀ that
  Assumption 2.2 itself contains. Witness `app_inventory_admissible_hypotheses`: n = 1, T = R =
  Q = 1, Q̄ = 4/5, Q_T = 9/10, Q̄_T = 7/10 are positive (Q, Q̄, Q_T, Q̄_T are the canonical values
  behind the minima of lines 1005–1006; R and T are not printed); ξ₀ is not instantiated, but
  ξ₀ = 0 meets both conditions. Non-degenerate. The docstring lists every conjunct, quotes lines
  967–968 and 970, and matches the term. Changed since the reading at `3abc637a`: the conjuncts
  rank I_n = min(n, n) and (s_min(I_n)²)⁻¹ = 1 were added (Assumption 2.4 with c_G = 1, which
  "so Theorem 4.1 applies" needs), and the docstring now names the conjuncts. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba15eea9ad66dcdc61b by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 source=B:app:inv-admiss@22e64c1b2e8c88b4d040a9f7a72394e67e8689e4660678a7b7db3e78418d1b90 -->

* `APosteriori.PaperSpec.app_inventory_beta1_forced` (`B:app:inv-admiss`, `B:ssec:lqinv`).
  Reading at `8d96ee2b`. B:app:inv-admiss (appendices.tex 996): "The additive noise leaves no δZ,
  δU on the left, so β₁ = 0 is forced": with σ = σ₀ and h = h₀ constant (974) the left of the
  interior inequality of Assumption 2.5 has no δZ, δU term, while the right has
  −β₁E[|δZ|²_F + ‖δU‖²]; so every admissible β₁ vanishes. B:ssec:lqinv (body.tex 1416–1418): "The
  forward jump size h₀ is independent of U, so the model lies in the β₁ = 0, G-injective branch",
  the jump channel as the reason. The proposition: over every filtered probability space and
  σ-finite ν on a countably generated E, for n ≥ 1, any d, T > 0, all real κ, ā, R, Q, Q̄, Q_T,
  Q̄_T, α, β₁, β₂ and all σ₀, h₀: if d > 0 or ν ≠ 0, and `inventoryCoeffs` satisfies Assumption
  2.5 with G = I_n and (α, β₁, β₂), then β₁ = 0. Representation choices: the vector system with
  G = I_n; "forced" as "every constant triple for which Assumption 2.5 holds has β₁ = 0"; no cost
  positivity, which the forcing does not use; the disjunction states both printed reasons, d ≥ 1
  the δZ channel of D.2 (the paper's d = 1) and ν ≠ 0 the δU channel of §6.2.4 (the paper's
  Poisson process of rate ν(E)). With d = 0 and ν = 0 the model has no integrand channel and
  nothing forces β₁ = 0; that case is outside the clause and outside the paper's model. Broader
  than printed only in the data. Witness `app_inventory_beta1_forced_hypotheses`: on a one-point
  probability space with the trivial filtration, n = d = 1, ν = δ₀, T = 1, κ = 1/2, ā = 3/10,
  R = Q = 1, Q̄ = 4/5, Q_T = 9/10, Q̄_T = 7/10, σ₀ = 1/2, h₀ = 0, Assumption 2.5 holds with
  β₁ = 0: the premise is satisfiable, so the implication is not vacuous (one-point Ω and h₀ = 0
  are degenerate but harmless for this purpose). The docstring quotes both sentences and matches
  the term. Changed since the reading at `0f005307`: the hypothesis 0 < d became 0 < d ∨ ν ≠ 0,
  so the §6.2.4 jump-channel inference is stated also when d = 0; lines moved. Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_beta1_forced ed839d34f480cba1eab65638de5ee804 by=claude-auditor source=B:ssec:lqinv@844ec82fa2f23578dd6af7cf81431fde91acd3bf9d8e3ce592cde928c18287c0 source=B:app:inv-admiss@22e64c1b2e8c88b4d040a9f7a72394e67e8689e4660678a7b7db3e78418d1b90 -->

* `APosteriori.PaperSpec.app_wp_complete` (`B:app:wp`). Reading at `8d96ee2b`. B:app:wp
  (appendices.tex 523–526, in step (ii); the norm 359–364; admissibility is Definition 3.3,
  body.tex 381–395): the admissibility constraints on M (conditional mean zero and the two
  conditional orthogonalities Eᵢ[ΔMᵢΔWᵢᵀ] = 0, Eᵢ[ΔMᵢ(∫ a ΔÑᵢ)ᵀ] = 0 for every square-integrable
  ℱ_{tᵢ}-measurable a) are kernels of continuous linear maps on the finite product of L² spaces,
  hence closed, so 𝒮_π is complete and the fixed-point argument applies. The proposition: for
  every probability space, complete real inner product space H of integrands, N, n, m and grid
  drivers: (1) if square-integrable M_j (j ∈ ℕ) each satisfy M₀ = 0 a.s., E[ΔMᵢ | ℱᵢ] = 0 and
  ⟪IᵢU, ΔMᵢ⟫ = 0 for every U ∈ L²(ℱᵢ; H), and converge in L² to a square-integrable M' at every
  coordinate and node, then M' has the same three properties; (2) every sequence of candidates
  (`HVecCand`: adapted square-integrable states, ℱᵢ-measurable integrands, admissible M) that is
  Cauchy for Dπ converges in Dπ to a candidate. Representation choices: drivers and H are general,
  the paper's basis being the instance H = ℝᵈ ⊕₂ L²(ν); unconditional orthogonality to every IᵢU
  is the printed pair of conditional orthogonalities, coordinatewise, because U ranges over
  ℱᵢ-measurable integrands (indicator multiples included) in both the Brownian and jump channels;
  "closed" is sequential closedness under coordinatewise L² convergence; Dπ is the squared 𝒮_π
  distance, its M term E|δM_N|² equal to max E|δMᵢ|² for admissible differences (body.tex
  417–420); limits are modulo a.s. equality; the closure of M₀ = 0 is an extra; the adaptedness of
  the limit is in (2), not (1), as (1) follows the passage's list of constraints. Witness:
  `app_wp_complete_hypotheses` (grid drivers on ℝ ⊕₂ L²(δ₀) exist); the hypotheses of (1) are met
  by M = 0; minimal but sufficient. Changes since the earlier reading (`3abc637a`): line numbers
  (+1) only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_complete ed839d34f480cba1d8fad6b019e51ced by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_full_tuple_complete` (`B:app:wp`). Reading at `8d96ee2b`.
  B:app:wp (appendices.tex 523–526), as for `app_wp_complete`: 𝒮_π, martingale channel included,
  is complete in the stability norm of lines 359–364. The proposition is conjunct (2) of
  `app_wp_complete`: for every probability space, complete H and grid drivers, every sequence of
  `HVecCand` (admissible M included) Cauchy for Dπ converges in Dπ to an `HVecCand`.
  Representation choices: as for `app_wp_complete` (general drivers and H; Dπ the squared
  distance, E|δM_N|² standing for max E|δMᵢ|²; limits modulo a.s. equality). Witness:
  `app_wp_full_tuple_complete_hypotheses` (a constant sequence over drivers on ℝ ⊕₂ L²(δ₀));
  degenerate, but the only hypothesis is Cauchyness. Changes since the earlier reading
  (`3abc637a`): line numbers only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_full_tuple_complete ed839d34f480cba1b6342a1646cc54e5 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_homotopy` (`B:app:wp`). Reading at `8d96ee2b`. B:app:wp
  (appendices.tex 364–405, step (i)), under the hypotheses of Theorem 3.6 (Assumptions 2.2–2.5,
  Convention 3.1): E_λ, λ ∈ [0, 1], is the scheme with the generator 𝒢^λ = (1 − λ)𝒢_lin + λ𝒢_sch,
  where 𝒢_lin = (−β₁G*y, −β₁G*z, −β₁G*u, β₂Gx, Gx); E₀ is linear and E₁ is the scheme (364–368).
  The Lipschitz and monotonicity hypotheses pass to 𝒢^λ with common constants (373–375):
  |δ𝒢^λ| ≤ L'|·| with L' = max{L, β₁‖G‖, β₂‖G‖, ‖G‖} (377–385); the interior monotonicity holds
  with the same β₁, β₂ (388–397); the terminal datum is coercive with
  (1 − λ) + λα ≥ α_* = min{1, α} (397–399); Case B and Case A supply the coercivity (399–401).
  Lines 386–387 and 401–405 then conclude that Proposition 3.5 holds for every E_λ uniformly in λ,
  with threshold τ*_stab, and that each E_λ has at most one solution; that conclusion is stated by
  `lem_contstep`. The proposition: on the enlarged basis, for n, m ≥ 1, T > 0 and C jointly Borel
  (§2.2) with Assumptions 2.2, 2.3 (L), rank G = min(m, n) and 2.5 (α, β₁, β₂), for every N ≥ 1
  at which Convention 3.1 holds for C with (L, β₁, β₂) and every λ ∈ [0, 1], the coefficients
  C_λ = (1 − λ)·linearGenerator(G, β₁, β₂) + λ·C (componentwise, terminal function included) are
  jointly Borel, satisfy Assumption 2.3 with L', Assumption 2.5 with (min{1, α}, β₁, β₂), the
  admissible constants included (which carries the Case A/B closure: min{1, α} > 0 iff α > 0),
  and Convention 3.1 on that grid with (L', β₁, β₂). Representation choices: "preserved under the
  convex combination with common constants" is read as the printed assumption predicates for C_λ
  (interior a.e., terminal, and at the nodes); the grid-free conclusions sit under a grid at which
  Convention 3.1 holds for C, a standing hypothesis of Theorem 3.6 they do not need, so nothing the
  passage uses is lost; joint Borel measurability and Convention 3.1 for C_λ are extra, true
  conclusions. Not stated: the per-λ terminal constant (1 − λ) + λα (only its lower bound α_* is);
  the identity M(𝒢^λ) = (1 − λ)M(𝒢_lin) + λM(𝒢_sch) (a step); Assumption 2.2 for C_λ, which the
  passage does not print and whose use (Proposition 3.5 for every E_λ) `lem_contstep` states.
  Witness: `sec4_hypotheses`, the linear benchmark (n = m = d = 1, G = 1, ν = δ₀, T = 1, Gaussian
  datum), meets JointBorel, Assumptions 2.2–2.5 and Convention 3.1 on every fine grid together;
  not degenerate, though it exhibits only the square case. Changes since the earlier reading
  (`3abc637a`): none in step (i); line numbers unchanged. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_homotopy ed839d34f480cba1875ce71299ffc4e6 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_linear_base_stab` (`B:app:wp`). Reading at `8d96ee2b`. B:app:wp
  (appendices.tex 407–521, step (ii), with step (i) for its constants): E₀ is solved by the ansatz
  Yᵢ = PᵢXᵢ + pᵢ (Riccati recursion, Kunita–Watanabe projection, the offset recursion and the
  channel matching with Bᵢ = I + β₁P_{i+1}G*, ‖Bᵢ⁻¹‖ ≤ 1). "Moreover E₀ is well-posed with an
  arbitrary square-integrable adapted source (χᵢ, γᵢ, ηᵢ, φᵢ, ζ)" (458–459), with no mesh
  restriction on that sentence. For every such source the resolvents give square-integrable
  adapted pᵢ, Zᵢ, Uᵢ and admissible Mᵢ completing Θ ∈ 𝒮_π (508–511). For τ < τ*_stab,
  Proposition 3.5 applied to the zero solution and Θ, with the uniform constants of step (i),
  gives ‖Θ‖²_{𝒮_π} ≤ C(E|ξ₀|² + E|ζ|² + 𝒫), C independent of τ and N (512–520); the same estimate
  makes 𝓘₀ uniformly Lipschitz (520–521). The proposition: (0) some pair (τ_stab, C_stab) of
  functions of (L, T, ‖G‖, c_G, α, β₁, β₂, rank case) satisfies `TwoSourceStability`
  (Proposition 3.5 for two tuples with sources); and for every such pair, under the hypotheses of
  Theorem 3.6, with τ*_stab = τ_stab(L', T, ‖G‖, c_G, min{1, α}, β₁, β₂, rank) and C = C_stab at
  the same arguments, on every grid N ≥ 1: (a) `GridWP` of the linear generator: for every
  adapted L² source s and every L² ℱ₀-measurable datum there is a solution with that initial
  value, unique up to Dπ = 0; (b) if Convention 3.1 holds for C with (L, β₁, β₂) and
  T/N < τ*_stab, every solution Θ with source s satisfies
  max_k E|X_k|² + max_k E|Y_k|² + Σᵢ τ(E|Zᵢ|²_F + E‖Uᵢ‖²) + E|M_N|² ≤ C(E|X₀|² + E|ζ|² + 𝒫(s)).
  Representation choices: τ*_stab and C are read from every pair valid in the two-source form, the
  form in which Lemma A.1's proof applies Proposition 3.5, with (0) against vacuity; sources are
  `HVecPert` (χ, φ, ζ, and an H-valued forward defect pairing a row of γ with a coordinate of η),
  so `s.pζ` = E|ζ|² and `s.normSq` = 𝒫; Zᵢ is H-valued, pairing a row of Z with a coordinate of U,
  so the integrand term is E|Zᵢ|²_F + E‖Uᵢ‖²; E|X₀|² is E|ξ₀|²; the hypotheses on C (Assumptions
  2.2–2.5, Convention 3.1 for C) are the standing context and are superfluous for E₀. Broader than
  the passage's argument, not than its text: (a) asserts uniqueness on every grid and for every
  datum, the literal reading of the unrestricted "E₀ is well-posed" (458), whereas the passage
  prints uniqueness only below τ*_stab (404–405); it is true (backward induction gives
  Yᵢ = PᵢXᵢ + pᵢ for any solution, and the channel matching with Bᵢ invertible fixes Zᵢ, Uᵢ, ΔMᵢ);
  (b) bounds every solution, which by (a) is the constructed one. Not stated: Bᵢ and ‖Bᵢ⁻¹‖ ≤ 1
  (491–506), the offset recursion (460–472) and the channel matching (474–502), steps of (a);
  the 𝓘₀ sentence (520–521) follows from (b) by linearity and is `lem_contstep`'s first conjunct
  at λ = 0. The clause name ("solvable on every grid, and below tau*_stab it is well posed")
  understates (a), which is well-posedness on every grid; the scope note and docstring state the
  term correctly. Witness: `sec4_hypotheses` (as above); the inner hypotheses of (b) (Convention
  3.1 on fine grids, T/N < τ*_stab with τ*_stab > 0) can be met there. Changes since the earlier
  reading (`3abc637a`): line numbers (+1) only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_linear_base_stab ed839d34f480cba180e42475fa25beea by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_matrix_riccati` (`B:app:wp`). Reading at `8d96ee2b`. B:app:wp
  (appendices.tex 408–444): the ansatz yields P_N = G, Pᵢ = (I + β₁τP_{i+1}G*)⁻¹(P_{i+1} + β₂τG)
  (408–412); in the SVD G = VΣQᵀ, Pᵢ = VDᵢQᵀ with one scalar recursion per singular value, in
  every rank case (413–427); since d ≥ 0, I + β₁τP_{i+1}G* = V(I + β₁τD_{i+1}Σᵀ)Vᵀ has
  eigenvalues 1 + β₁τσ_k d_{i+1} ≥ 1 and the inverted block exists unconditionally (429–435);
  under τ‖G‖√(β₁β₂) ≤ 1, sup_{0≤i≤N} ‖Pᵢ‖ = sup_{i,k} dᵢ ≤ K_P, independent of τ and N
  (437–444). The proposition: for every n, m, every G ∈ ℝ^{m×n} (no rank condition), β₁, β₂ ≥ 0,
  T > 0, N ≥ 1 and τ = T/N, there are P₀, …, P_N with P_N = G satisfying the recursion (Mathlib's
  total matrix inverse) such that, at every step, P_{i+1}Gᵀ is positive semidefinite (hence
  symmetric) and I + β₁τP_{i+1}Gᵀ is positive definite with real spectrum in [1, ∞), and, if
  τ‖G‖√(β₁β₂) ≤ 1, every ‖P_k‖ (Euclidean operator norm) is at most K_P as printed.
  Representation choices: the eigenvalue statement is read as positive definiteness with spectrum
  in [1, ∞), which also makes the total inverse the genuine one, so the ∃ names the unique
  solution of the recursion; positive semidefiniteness of P_{i+1}Gᵀ is the content of
  P_{i+1}G* = VD_{i+1}ΣᵀVᵀ with D_{i+1}Σᵀ diagonal and nonnegative; the printed equality
  sup‖Pᵢ‖ = sup d is replaced by the bound it serves; every G is allowed, matching "every rank
  case". Not stated: the SVD form Pᵢ = VDᵢQᵀ (413–421), and Bᵢ = I + β₁P_{i+1}G* with
  ‖Bᵢ⁻¹‖ ≤ 1 (503–506), which follows in one line from the semidefinite conjunct (Bᵢ ⪰ I).
  Witness: `app_wp_matrix_riccati_hypotheses` (0 ≤ 1 ∧ 0 < 1, i.e. β₁ = β₂ = T = 1); the
  hypotheses are sign conditions only, so this is all there is to meet. Changes since the earlier
  reading (`3abc637a`): line numbers only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_matrix_riccati ed839d34f480cba17253ff258baa4fe3 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_scalar_map` (`B:app:wp`). Reading at `8d96ee2b`. B:app:wp
  (appendices.tex 444–449): "The scalar iteration x ↦ (x + β₂τσ_k)/(1 + β₁τσ_k x) is increasing
  on [0, ∞) precisely when β₁β₂τ²σ_k² ≤ 1. For β₁ > 0, under that condition it also leaves
  [0, K_P] invariant, the map lying below the identity above its fixed point √(β₂/β₁) ≤ K_P, and
  backward induction from d_N = σ_k ≤ K_P gives the bound", with K_P = max{‖G‖, √(β₂/β₁)} for
  β₁ > 0; β₁ = 0 is treated separately (449–450). The proposition: for β₁, β₂, σ ≥ 0 and τ > 0,
  (φ monotone on [0, ∞) ⇔ β₁β₂τ²σ² ≤ 1), and for every K ≥ 0 with β₁β₂τ²σ² ≤ 1 and
  β₂ ≤ β₁K², φ maps [0, K] into [0, K]. Representation choices: "increasing" is read as monotone
  (non-decreasing): φ'(x) = (1 − β₁β₂τ²σ²)/(1 + β₁τσx)², so at β₁β₂τ²σ² = 1 with σ > 0 the map is
  the constant √(β₂/β₁); the printed "precisely when ≤ 1" is true in this reading and false at the
  boundary in a strict one (the scope note now records the reading). "Leaves invariant" is
  maps-into. τ, σ and K are general; the printed claim is the instance τ = T/N, σ = σ_k, K = K_P
  with β₁ > 0, since K_P ≥ √(β₂/β₁) gives β₂ ≤ β₁K_P². At β₁ = 0 the hypothesis forces β₂ = 0 (the
  identity map), so nothing is claimed at β₁ = 0 < β₂, where the passage now claims no invariance
  either. The printed mesh condition τ‖G‖√(β₁β₂) ≤ 1 is not needed: it implies β₁β₂τ²σ_k² ≤ 1.
  Not stated: that √(β₂/β₁) is the fixed point and that φ(x) ≤ x for x ≥ √(β₂/β₁) (447–448); the
  invariance conjunct gives φ(x) ≤ x for such x only under the monotonicity condition. Both are
  the printed justification, true and minor. Witness: `app_wp_scalar_map_hypotheses`
  (β₁ = β₂ = σ = 1, τ = 1/10, K = 1): σ > 0, the condition strict, K at the fixed point; not
  degenerate. Changes since the earlier reading (`3abc637a`): there the sentence carried no
  "For β₁ > 0" and was refuted as printed (`app_wp_scalar_map_printed`,
  `not_app_wp_scalar_map_printed`), this proposition being its correction; now the passage prints
  the restriction, the refuted clause and its refutation are deleted, and this clause is the
  original, its term unchanged. Audit b3 Finding 1 (a dangling `corrects` and a status reporting
  "refuted as printed"): resolved; the clause carries no `corrects`, ACCEPTANCE.md lists B:app:wp
  as "formal: proved, review pending", the deleted names survive only in review history, and the
  monotone reading is in the scope note. Its sub-point (the fixed-point sentence is stated by no
  clause) remains, minor (Findings). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_map ed839d34f480cba1a02f4417108ce698 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_scalar_riccati` (`B:app:wp`). Reading at `8d96ee2b`. B:app:wp
  (appendices.tex 421–430, 437–450): one decoupled scalar recursion per singular value σ_k ≥ 0,
  dᵢ = (d_{i+1} + β₂τσ_k)/(1 + β₁τσ_k d_{i+1}), d_N = σ_k (421–425); along σ_k = 0 it reads
  dᵢ = d_{i+1} from 0, so d ≡ 0 (426–427); backward induction keeps dᵢ ≥ 0 with denominator ≥ 1
  (429–430); under τ‖G‖√(β₁β₂) ≤ 1, sup_{i,k} dᵢ ≤ K_P, K_P = max{‖G‖, √(β₂/β₁)} (β₁ > 0) or
  (1 + β₂T)‖G‖ (β₁ = 0), independent of τ and N (437–444); for β₁ > 0 by the invariance of
  [0, K_P] and backward induction from σ_k ≤ K_P (446–449); "For β₁ = 0 the recursion is
  dᵢ = d_{i+1} + β₂τσ_k, so dᵢ ≤ (1 + β₂T)σ_k" (449–450). The proposition: for β₁, β₂, σ ≥ 0,
  T > 0, N ≥ 1 and τ = T/N, every r : {0, …, N} → ℝ with r_N = σ satisfying the recursion has
  r_k ≥ 0, 1 ≤ 1 + β₁τσr_{i+1}, σ = 0 → r ≡ 0, and, if τσ√(β₁β₂) ≤ 1, r_k ≤ max{σ, √(β₂/β₁)}
  when β₁ > 0 and r_k ≤ (1 + β₂T)σ when β₁ = 0. Representation choices: σ is a free nonnegative
  scalar standing for σ_k; the mesh condition and the bound are per direction with σ in place of
  ‖G‖; since σ_k ≤ ‖G‖ the printed mesh condition implies the per-direction one and the
  per-direction bound is at most K_P, so the proposition is stronger than printed; at β₁ = 0 the
  mesh condition is 0 ≤ 1, matching the unconditioned β₁ = 0 sentence, and the recursion
  dᵢ = d_{i+1} + β₂τσ_k is the hypothesis at β₁ = 0. Witness: `app_wp_scalar_riccati_hypotheses`
  (β₁ = β₂ = σ = T = 1 on every grid: the recursion exists); not degenerate (σ > 0, β₁β₂ > 0),
  and only the β₁ > 0 branch is exhibited. Changes since the earlier reading (`3abc637a`): the
  passage now prints the β₁ = 0 sentence (449–450), which this clause's β₁ = 0 branch states;
  earlier the β₁ = 0 bound rested on the refuted invariance. Audit b3 Finding 4 (the scope note
  placed that sentence at "lines 448–449"): resolved, the scope note now says 449–450. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_riccati ed839d34f480cba10a4f4896ece68b28 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_tau_wp` (`B:app:wp`, `B:app:wp-steps`). Reading at `8d96ee2b`.
  B:app:wp (appendices.tex 528–533, with step (i), 401–405, for τ*_stab, the threshold of
  Proposition 3.5 at L' and α_*): "For the continuation argument, take
  τ < τ_wp := min{τ*_stab, 1/(‖G‖√(β₁β₂)), 1}, the middle entry read as +∞ when β₁β₂ = 0".
  B:app:wp-steps (619–621): iterating Lemma A.1 from E₀ in steps of c⋆ reaches E₁ in ⌈1/c⋆⌉
  steps, "proving existence in Theorem 3.6 with τ₀ = τ_wp", that is, under the hypotheses of
  Theorem 3.6 the scheme has a solution in 𝒮_π for every τ < τ_wp. The proposition: (0) some pair
  satisfies `TwoSourceStability`; and for every such pair, under the hypotheses of Theorem 3.6,
  with τ*_stab = τ_stab(L', T, ‖G‖, c_G, min{1, α}, β₁, β₂, rank) and τ_wp = min{τ*_stab, 1} if
  β₁β₂ = 0 and min{τ*_stab, 1/(‖G‖√(β₁β₂)), 1} otherwise: τ_wp > 0, and for every N ≥ 1 with
  T/N < τ_wp at which Convention 3.1 holds for C (L, β₁, β₂) there is an exact discrete solution
  Θπ ∈ 𝒮_π (`IsScheme`, `Follows C T`) with X₀ = ξ₀ a.s. Representation choices: τ*_stab is the
  threshold of the two-source form, in which Lemma A.1 uses it, ranging over every valid
  threshold function (stronger than one choice; (0) guards against vacuity); "+∞" is dropping the
  entry, and ‖G‖ > 0 by full rank, so there is no division junk; Convention 3.1 per grid at the
  assumptions' constants; uniqueness is not part of "existence". The step count of
  B:app:wp-steps is `app_wp_finite_continuation`, not on this list. Witness: `sec4_hypotheses`.
  Changes since the earlier reading (`3abc637a`): line numbers (+1) only. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_tau_wp ed839d34f480cba1db6d7b731621c219 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 source=B:app:wp-steps@9ffc210403bdedadb00526b38c9ce4fdb2aaf7d675e0a61e5d13cedbbb755d91 -->

* `APosteriori.PaperSpec.def_Dpi_norm` (`B:sec3:Dpi-norm`). Reading at `8d96ee2b`. B:sec3:Dpi-norm
  (body.tex 528–531, end of §3.2): with the 𝒮_π norm of lines 412–416 (maxima over the nodes 0, …, N
  of E|Xᵢ|², E|Yᵢ|² and E|Mᵢ|², plus Σᵢ τ(E|Zᵢ|²_F + E‖Uᵢ‖²_{L²(ν)})), the error (1.2) of a
  candidate Θ̂ ∈ 𝒮_π against the exact solution is Dπ = ‖Θ̂ − Θπ‖²_{𝒮_π}; (1.2) and the norm differ
  only in the martingale term (E|δM_N|² against maxᵢ E|δMᵢ|²), equal by lines 417–420 since δM is
  admissible. The proposition: on the enlarged basis of a Lévy driver, for every N ≥ 1 with T/N > 0
  and all Θ, Θ' ∈ 𝒮_π (`HVecCand`), `Θ.Dpi Θ'` equals maxₖ Σₐ E|δX_{a,k}|² + maxₖ Σ_c E|δY_{c,k}|² +
  Σᵢ T/N (Σ_c E|δZ_{c·,i}|² + Σ_c E‖δU_{c,i}‖²_{L²(ν)}) + maxₖ Σ_c E|δM_{c,k}|², maxima over k = 0,
  …, N. Representation choices: the norm of the difference written out (no norm object); vectors as
  coordinate sums; the integrand of row c as a pair in ℝᵈ ⊕₂ L²(ν) split by `.fst`/`.snd` into the
  Frobenius and L²(ν) parts. Broader than printed in one respect: any two elements of 𝒮_π, the
  printed identity being the instance Θ' = Θπ.cand. Witness: `def_Dpi_norm_hypotheses`, the §6.1.1
  benchmark with an exact solution Θπ and a candidate whose martingale differs from Θπ's with
  positive terminal energy, so the martingale identity is exercised non-degenerately. No audit
  finding names it; unchanged since the reading at `0f005307` (lines moved). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.def_Dpi_norm ed839d34f480cba157190a4c79071c36 by=claude-auditor source=B:sec3:Dpi-norm@15b0c3e6870f149452b1ae3bc52429a8645b9f1afdab261a2865a485638e7a2d -->

* `APosteriori.PaperSpec.def_reg_projection` (`B:def:Reg`). Reading at `8d96ee2b`. B:def:Reg
  (body.tex 728–746, Definition 5.2): X̌ᵢ := X_{tᵢ}, Y̌ᵢ := Y_{tᵢ}, Žᵢ := τ⁻¹Eᵢ[∫_{tᵢ}^{tᵢ₊₁} Z_s
  ds] and Ǔᵢ likewise, for the continuous solution of the §5 preamble (709–712); "Then Žᵢ and Ǔᵢ are
  the L²-projections of Z and U onto the ℱ_{tᵢ}-measurable constants on [tᵢ, tᵢ₊₁]" (737–738) is the
  only assertion; the formula (5.2) of Reg is a definition (`reg`, `regState`, `regIntegrand`, which
  match it). The proposition: for every probability space, filtration ℱ, real Hilbert space H,
  jointly strongly measurable V : Ω → ℝ → H and a < b with E∫_{[a,b]}‖V_t‖² dt < ∞, the cell average
  V̌ = (b − a)⁻¹E[∫_{[a,b]} V_t dt | ℱ_a] (`cellAvg`) is ℱ_a-strongly measurable and in L², and for
  every ℱ_a-measurable A ∈ L²(Ω; H), with err(A) := E∫_{[a,b]}‖A − V_t‖² dt: err(A) = (b − a)E‖A −
  V̌‖² + err(V̌), err(V̌) ≤ err(A), and err(A) = err(V̌) iff A = V̌ a.s. Representation choices:
  "the L²-projection onto the ℱ_{tᵢ}-measurable constants" as the Pythagoras identity, minimality
  and a.s. uniqueness of the minimiser in L²(Ω × [a, b]); generic in V and H, Ž and Ǔ being the
  instances V = Z (values in ℝ^{m×d}) and V = U (`uFib`, values in L²(ν; ℝᵐ), fibres outside L²(ν)
  sent to 0, a null set for a solution in 𝒮) with a = tᵢ, b = tᵢ₊₁ and ℱ the enlarged filtration
  (`zCell`, `uCell`). Broader only in generality. Witness: `def_reg_projection_hypotheses`, V ≡ 0 on
  a one-point space: it shows the hypotheses can hold but is degenerate (audit b3 witness note,
  unchanged); Z of the benchmark solution of `sec6_hypotheses` would be a non-degenerate instance.
  Unchanged since the earlier reading. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.def_reg_projection ed839d34f480cba1fae8d08c569680b5 by=claude-auditor source=B:def:Reg@388cde41d45d7220c3eae08b500f65070079bb1cb68910aa96efbdd7c238ee21 -->

* `APosteriori.PaperSpec.lem_contstep` (`B:lem:contstep`, `B:app:wp`). Reading at `8d96ee2b`.
  B:lem:contstep (appendices.tex 567–575): if E_{λ₀} is well-posed in 𝒮_π for every
  square-integrable adapted source, then so is E_{λ₀+c} (again for every such source) for every
  c ∈ (0, min(c⋆, 1 − λ₀)], with c⋆ = ½(K⋆_stab L_hom)⁻¹ > 0 independent of λ₀, K⋆_stab being the
  source-to-𝒮_π Lipschitz constant of Proposition 3.5 (the square root of its uniform
  squared-estimate constant). In force: Theorem 3.6's hypotheses, step (i)'s constants (L', α_*,
  τ*_stab), "take τ < τ_wp" (528–533), and the proof (576–618), which applies Proposition 3.5 to
  two solutions driven by s¹, s² with data s¹ − s² "with step (i)". B:app:wp contributes lines
  386–387 and 401–405 (Proposition 3.5 for every E_λ uniformly with L', α_*; at most one solution),
  520–521 (𝓘₀ uniformly Lipschitz) and 535–549 (‖s‖_src, L_lin = ‖G‖max{1, β₁, β₂},
  L_hom = (L + L_lin)√(10 max{1, T} + 4)). The proposition: (0) some pair satisfies
  `TwoSourceStability`; and for every such pair, under Theorem 3.6's hypotheses, with
  τ*_stab = τ_stab(L', …, min{1, α}, …), K = √C_stab at the same arguments and L_lin, L_hom as
  printed: τ*_stab > 0, L_hom > 0, and on every grid N ≥ 1 with Convention 3.1 for C (L, β₁, β₂)
  and T/N < τ*_stab, with C_λ = (1 − λ)·lin + λ·C: (b) for every λ ∈ [0, 1], any two solutions
  Θ, Θ' of E_λ with sources s, s' (any initial values) satisfy
  Dπ(Θ, Θ') ≤ K²(E|X₀ − X₀'|² + E|ζ' − ζ|² + 𝒫(s' − s)); (c) for every λ ∈ [0, 1], every c with
  0 < c ≤ 1 − λ and 2K L_hom c ≤ 1, and every L² ℱ₀-measurable datum ξ,
  GridWPAt(E_λ, ξ) → GridWPAt(E_{λ+c}, ξ). Representation choices: K⋆_stab is √C_stab for every
  pair valid in the two-source form at (L', α_*); the lemma names no threshold and τ*_stab of step
  (i) is read as its threshold; c ≤ c⋆ is 2K L_hom c ≤ 1, with c⋆ = ∞ when K = 0, and "c⋆ > 0"
  is L_hom > 0; "well-posed for every source" is `GridWPAt` (a solution for every `HVecPert`
  source, unique up to Dπ = 0) at a datum; ‖s‖²_src = 𝒫 + E|ζ|² (`normSq` + `pζ`), η inside the
  H-valued γ; the Lipschitz bound is in squared form, Dπ = ‖Θ − Θ'‖²_{𝒮_π}; a negative C_stab
  gives K² = 0, harmless since `TwoSourceStability` then forces Dπ ≤ 0; Convention 3.1 is imposed
  for C with L and carried to C_λ with L' by `app_wp_homotopy`. Broader than printed, each with the
  printed claim as an instance: τ*_stab in place of τ_wp ≤ τ*_stab; every datum, not only ξ₀;
  every valid pair; in (b) two arbitrary sources and initial values. Coverage of B:app:wp: (b) is
  "Proposition 3.5 holds for every E_λ, uniformly in λ" (386–387, 401–404), initial-value term
  included; (b) with s = s' and equal initial values is "at most one solution" (404–405); (b) at
  λ = 0 is the 𝓘₀ sentence (520–521). Not stated: (A.10) (550–553) and its derivation (554–566),
  filed as the proof step B:eq:hom-source-lip; the lemma states its conclusion at L_hom directly,
  so it does not rest on (A.10) being a clause. I checked the derivation: Minkowski with
  W₂ ≤ √Hᵢ gives 3L√Hᵢ, and (3L + L_lin)² ≤ 10(L + L_lin)², (2L + ‖G‖)² ≤ 4(L + L_lin)² since
  ‖G‖ ≤ L_lin, so L_hom is consistent. Witness: `sec4_hypotheses` for the hypotheses; the
  antecedent of (c) at λ = 0 is met on that instance by `app_wp_finite_continuation_hypotheses`.
  Changes since the earlier reading (`3abc637a`): line numbers (+1) only; the term (already with
  the initial-value term in (b)) is unchanged. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.lem_contstep ed839d34f480cba195e574da27d59958 by=claude-auditor source=B:lem:contstep@1290e246296bc15e6dc81410c411e634afe3645ae58a40e4b8b0015a3d8bd047 source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.prop_benchreg_moduli` (`B:sec5:rate-condition`; also named by
  `B:prop:benchreg`). Reading at `8d96ee2b`. B:sec5:rate-condition (body.tex 880–885): cited work
  gives first-order path regularity in Brownian and decoupled jump settings, which "does not
  directly yield the required L²(ν) time regularity of U" here (about cited work, not formal);
  "Proposition 6.2 verifies Reg(τ) = O(τ) for the affine benchmarks considered here" (884–885) is
  the formal sentence. B:prop:benchreg (body.tex 967–972): for the linear benchmark of §6.1.1
  (892–906: b = āG⁺G EX − β₁G*Y, σ = σ₀ − β₁G*Z, h(e) = h₀ − β₁G*U(e), f = β₂GX + c̄G EX,
  g = GX + ḠG EX, one mark, admissible by Remark D.1) and its weighted infinite-activity variant
  of §6.1.5 (ν = Λe⁻²de on (0, 1], floor h₀χ_∞), Reg(τ) = O(τ); the proof (appendices.tex 876–930)
  shows the integrand projection error O(τ²) and the state and value increments O(τ). The
  proposition: on the enlarged basis, for every σ-finite ν on a countably generated E, n, m ≥ 1,
  d, T > 0, G of full rank, β₁ > 0, β₂ ≥ 0 (β₂ > 0 if m > n), c̄, Ḡ ≥ 0, ā²c_G/4 < (β₂ + c̄)β₁,
  σ₀, h₀ ∈ L²(ν; ℝⁿ), ξ₀ and every continuous solution in 𝒮 of `benchCoeffs` (the printed
  coefficients; G⁺G the projector onto (ker G)^⊥, EX the state mean of the law), there are finite
  K_S, K_I, K_R with, for every N, the state part of Reg(T/N) ≤ K_S T/N, the integrand part
  ≤ K_I (T/N)² and Reg(T/N) ≤ K_R T/N. Representation choices: O(τ) as a bound on every grid with
  instance- and solution-dependent constants; the two printed benchmarks as instances of one family
  (single mark: ν = ν(E)δ_{e₀}, constant h₀; infinite activity: ν = Λe⁻²de, floor h₀χ_∞, G = 1);
  c̄ ≥ 0 added to Remark D.1's range, which every reported setting meets. Broader than printed:
  every dimension, horizon, σ-finite ν and L² floor (the continuous-mark and NIG profiles of §6.1.4
  and §6.1.6 are instances too) and the two proof-step bounds as conjuncts, both printed in the
  proof. On "the affine benchmarks considered here": read literally the phrase also covers the
  full-tuple-law variant (§6.1.2, whose exact solution is affine, 1021–1022) and the mean-field
  inventory model (§6.2.4, "The exact solution is affine", 1412), for which neither Proposition 6.2
  nor any clause states Reg(τ) = O(τ); the scope note reads the phrase as the two benchmarks of
  Proposition 6.2 without saying that it narrows it (Findings 5). Witness: `sec6_hypotheses`, the
  single-mark benchmark at the reported parameters with a continuous solution, non-degenerate; no
  infinite-activity instance is exhibited. No audit finding names it; unchanged in substance since
  `0f005307` (the passage after Theorem 5.6 was reworded). Verdict: faithful with representation
  choices (the prose sentence is the one read narrowly).
  <!-- spec-review: APosteriori.PaperSpec.prop_benchreg_moduli ed839d34f480cba134b21a65f1948b94 by=claude-auditor source=B:prop:benchreg@8d25e26e430955b2d47bc3ccff81f332c18e31ebd6d6890f532b59883453524e source=B:sec5:rate-condition@fcbdad218eb0beddee7395390f417fcec2eae16fdb58db9dda0b09ecdcdf72ae -->

* `APosteriori.PaperSpec.prop_discerr` (`B:prop:discerr`). Reading at `8d96ee2b`.
  B:prop:discerr (body.tex 775–785, Proposition 5.5): under Assumptions 2.2–2.5 and 5.4 there are
  τ₀ > 0 and C < ∞ with maxᵢ(E|X_{tᵢ} − X^π_i|² + E|Y_{tᵢ} − Y^π_i|²) + Σᵢ τ(E|Žᵢ − Z^π_i|²_F +
  E‖Ǔᵢ − U^π_i‖²_{L²(ν)}) + E|M^π_N|² ≤ C(ω(τ)² + Reg(τ)) for every τ < τ₀, Θ the comparator of
  709–712 and Ž, Ǔ of Definition 5.2. The proposition: τ₀ a function of (L, T, ‖G‖, c_G, α, β₁, β₂,
  rank case) and K a function of these and of `freezeMoment` (T(1 + 2(sup E|X_t|² + sup E|Y_t|²))
  + 2(E∫|Z|² + E∫‖U‖²)), fixed first; on the enlarged basis, n, m ≥ 1, T > 0, joint Borel
  measurability, Assumptions 2.2–2.5 (rank G = min(m, n)) and 5.4 (`CoeffTimeRegular`), for every
  continuous solution in 𝒮: τ₀ > 0, K < ∞ and, on every grid with T/N < τ₀ and for every exact
  discrete solution Θπ with X₀ = ξ₀, `discErr` (exactly the printed left side, with the maximum of
  the X–Y sum) ≤ K(ω(T/N)² + Reg(T/N)). Representation choices: constants as functions of the named
  data quantified first (stronger than the printed bare existence); "the exact discrete solution"
  as every one; no Convention 3.1, as printed (Remark 3.2 gives it under Assumption 5.4); ω and
  Reg in [0, ∞]. The existence of Θπ below τ₀ is presupposed, as in Theorem 4.1; the scope note
  does not say so, though B:thm:discrete's does (Findings 6). Witness: `sec6_hypotheses` (the
  benchmark with a continuous solution); it does not export an exact discrete solution, which
  `sec4_hypotheses` gives at the same instance. No audit finding names it; unchanged. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_discerr ed839d34f480cba132a5e7c9e3893f92 by=claude-auditor source=B:prop:discerr@19f58536befaace36fe9f8fc8f09325e6736335a4f4d4bb344e9e84004aa3b22 -->

* `APosteriori.PaperSpec.prop_lawbridge` (`B:sec9:candlaw-gap`; also `B:prop:lawbridge`). Reading
  at `8d96ee2b`. B:sec9:candlaw-gap (body.tex 1782–1783): "Proposition C.2 bounds the gap between
  the two functionals [the frozen-pilot-law score and the own-law Eπ] without fixing its size".
  B:prop:lawbridge (appendices.tex 804–825): under Assumption C.1 (793–802:
  ‖ψ(t, θ, μ) − ψ(t, θ, ϱ)‖ ≤ L_μW₂(μ, ϱ) for ψ ∈ {b, σ, h, f}, t ∈ [0, T], θ ∈ H, and likewise for
  g), for a candidate Θ̂ ∈ 𝒮_π and any law flow (ϱᵢ)_{i<N} ⊂ P₂(H), ϱ_N ∈ P₂(ℝⁿ), with a universal
  C: |√Eπ^plug(ϱ) − √Eπ| ≤ C L_μ(1 + T)𝒲(ϱ), and the two squared consequences. The proposition:
  ∃ K > 0, chosen before everything; on the enlarged basis, for every T, L_μ, coefficients with
  joint Borel measurability and `AssumptionC1 T L_μ C`, every grid, every Θ ∈ 𝒮_π along which
  b, (σ, h), f at (tᵢ, Θ̂ᵢ, Law Θ̂ᵢ) and g(X̂_N, Law X̂_N) are square integrable, and every
  ξ₀, ϱ, ρ: the three displays with C = K, 𝒲 = `lawGap` (the maximum of maxᵢ W₂(μ̂ᵢ, ϱᵢ) and
  W₂(Law X̂_N, ρ)) and Eπ^plug = `EpiPlug` (only the law arguments replaced). Representation
  choices: one K for the three displays (equivalent: K = max(C₁, 2C₁²)); the finiteness of Eπ
  that the printed square roots presuppose as the square integrability of the evaluations (where
  Eπ = ∞ the printed bound has no meaning); ξ₀ any map. Broader in hypotheses only (no Assumptions
  2.2–2.5 or Convention 3.1). B:sec9:candlaw-gap: the bound is in terms of 𝒲, which the
  proposition does not estimate, as "without fixing its size" says; the pilot statistics of §6.2
  enter through any law flow carrying them. Witness: `prop_lawbridge_hypotheses`, the benchmark
  with C.1 and the L² evaluations along every candidate, non-degenerate. No audit finding names
  it; unchanged since `0f005307`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_lawbridge ed839d34f480cba16d445431fe34857d by=claude-auditor source=B:prop:lawbridge@7127158909dcca594ab122de5e19dda4b0326a91e1d0e2806cfe174715a3c12f source=B:sec9:candlaw-gap@ab699ebecd430e3a51c4eca995b2368db8cbf1c30f7ee2691078673619ddc31f -->

* `APosteriori.PaperSpec.prop_pert` (`B:prop:pert`; also `B:intro:contributions`). Reading at
  `8d96ee2b`. B:prop:pert (body.tex 479–493, with 453–477): under Assumptions 2.2–2.5 and
  Convention 3.1, for the exact solution Θπ and a perturbed solution Θ' ∈ 𝒮_π of (3.3)–(3.4), with
  ℱ_{tᵢ}-measurable square-integrable χᵢ, γᵢ, ηᵢ, φᵢ, ζ ∈ L²(ℱ_T) and the coefficients read along
  Θ' at its own laws, there are τ_stab > 0 and C_stab < ∞, depending only on L, T, ‖G‖, c_G, α,
  β₁, β₂ and the rank case, with (3.5) for all τ < τ_stab. B:intro:contributions (111–112): "We
  also establish discrete perturbation stability". The proposition states exactly this: τ_s, C_s
  functions of the listed data fixed first; n, m ≥ 1, T > 0, joint Borel measurability,
  Convention31 on the grid and T/N < τ_s; Θπ with X₀ = ξ₀; every Θ' with `IsPerturbedScheme pert`
  and `Follows C T`; left side `Θπ.cand.Dpi Θ'.cand`, right side C_s(E|δX₀|² + E|ζ|² + 𝒫) with
  𝒫 = Σᵢ τ(Σₐ Eχ² + Σₐ E‖(γ, η)_{a,i}‖² + Σ_c Eφ²). Representation choices: (γᵢ, ηᵢ) per forward
  coordinate as one element of ℝᵈ ⊕₂ L²(ν); Convention 3.1 with the constants of the assumptions
  (the printed dependence list names those); the ordered δ replaced by the symmetric Dpi. Witness:
  `sec4_hypotheses`, Θ' = Θπ with zero data, where (3.5) reads 0 ≤ 0: degenerate (audit b2
  finding 3). The scope note now records the degeneracy and that the proof of Theorem 4.1(ii) uses
  the proposition with nonzero data; the witness is unchanged, so the finding is disclosed, not
  resolved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba14c3c357584d16cb7 by=claude-auditor source=B:prop:pert@6a71245f5df9121c321a03b0ea64f719787534680f9b8f04f95dde1ff016f08c source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce -->

* `APosteriori.PaperSpec.prop_wp_exist` (`B:app:wp`). Reading at `8d96ee2b`. B:app:wp
  (appendices.tex 356–358, 368): "We prove the existence assertion of Theorem 3.6 by the standard
  continuation method", and "Three facts give well-posedness of E₁ in 𝒮_π". Theorem 3.6 (body.tex
  497–502): under Assumptions 2.2–2.5 and Convention 3.1 there is τ₀ > 0 such that for every
  τ < τ₀ the scheme (3.1)–(3.2) admits a unique solution in 𝒮_π; this clause is its existence
  half. The proposition: on the enlarged basis (𝒢₀ independent of the driver's filtration, ν
  σ-finite on a countably generated E), for n, m ≥ 1, T > 0, C jointly Borel (§2.2) with
  Assumptions 2.2–2.5 (L, α, β₁, β₂, G of full rank), there is τ₀ > 0 such that for every N ≥ 1
  with T/N < τ₀ at which Convention 3.1 holds (L, β₁, β₂) there is Θπ ∈ 𝒮_π (adapted, square
  integrable, admissible M) solving the scheme with the coefficients evaluated at the nodes along
  its node states and their laws (`IsScheme` ∧ `Follows C T`), with X₀ = ξ₀ a.s. Representation
  choices: τ₀ is chosen after the model (the printed "there is" carries no dependence claim; the
  data-only τ₀ = τ_wp is `app_wp_tau_wp`); τ = T/N; Convention 3.1 per grid at the assumptions'
  constants (a larger L can be taken in both, which covers Remark 3.2's L̂); 𝒮_π coordinatewise
  with integrands in ℝᵈ ⊕₂ L²(ν). "Well-posedness of E₁" (368) is existence here; uniqueness is
  `thm_wp` (B:thm:wp) and (b) of `lem_contstep` at λ = 1. Witness: `sec4_hypotheses`, which also
  exhibits an exact solution on fine grids; not degenerate. Changes since the earlier reading
  (`3abc637a`): body.tex line numbers only. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_wp_exist ed839d34f480cba10cb10b350d73fffe by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.rem_cont_rate` (`B:abstract`, `B:intro:contributions`,
  `B:sec5:rate-condition`, `B:thm:cont`). Reading at `8d96ee2b`. B:thm:cont (body.tex 838–844):
  if moreover ω(τ) = O(τ^{1/2}) and Reg(τ) = O(τ) as τ ↓ 0, then, after adjusting C and τ₀ if
  necessary to depend also on these regularity bounds, (c Eπ − Cτ)₊ ≤ Dc ≤ C(Eπ + τ) (5.6), with
  the c of (5.5). B:abstract (master 31–32): the remainder "is O(τ) when the coefficient time
  modulus is O(τ^{1/2}) and the solution has first-order path regularity"; B:intro:contributions
  (114–116): the same with "the path-regularity modulus is O(τ)"; B:sec5:rate-condition (880–885):
  why Reg(τ) = O(τ) is a hypothesis (cited work, not formal). The proposition: τ₀ of the
  structural data, c and K of these and `freezeMoment`, K_rate of these and (K_ω, K_R), fixed
  first; for every model and solution as in `thm_cont`: (a) τ₀ > 0, 0 < c ≤ K < ∞ and (5.5) on
  every grid with T/N < τ₀ for every Θ ∈ 𝒮_π; (b) for all K_ω, K_R ≥ 0 and δ > 0, if
  ω(τ) ≤ K_ω τ^{1/2} for 0 < τ < δ and Reg(T/N) ≤ K_R T/N on every grid with T/N < δ, then
  c ≤ K_rate < ∞ and on every grid with T/N < min(τ₀, δ) every Θ ∈ 𝒮_π has
  c Eπ − K_rate T/N ≤ Dc ≤ K_rate(Eπ + T/N), with the same c. Representation choices: O(·) as an
  explicit pair (constant, δ); the adjusted τ₀ as min(τ₀, δ) and the adjusted C as K_rate of the
  rate constants (independent of δ, a mild strengthening); the Reg rate along τ = T/N, the grids
  on which Reg is defined; (·)₊ as truncated subtraction; (a) restates (5.5) to fix the c reused
  in (b). "First-order path regularity" is Reg(τ) = O(τ) (880). All four passages agree with (b);
  against B:abstract, Assumptions 2.2–2.5 are left to the theorem as for `thm_cont` (Assumption
  5.4 is implied by ω = O(τ^{1/2})). Change since `0f005307`: the rate part held "eventually in N"
  with an unconstrained N₀ (audit b3 finding 2, NARROWER); it now holds on the explicit range
  T/N < min(τ₀, δ), the form b3 proposed — resolved. The witness gap of the same finding is closed
  by `rem_cont_rate_hypotheses` (benchmark, K_ω = 0 since the coefficients are time independent,
  K_R from Proposition 6.2, δ = 1): non-degenerate in Reg, trivial in ω, as at every benchmark of
  the paper. The B:thm:cont scope note still describes the clause as "eventually in N (an adjusted
  τ₀)", the superseded form (Findings 4). The docstring matches the term, omitting only the
  conjunct c ≤ K_rate < ∞. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_cont_rate ed839d34f480cba1b0360d557dcffc22 by=claude-auditor source=B:thm:cont@9936ee13fb2ba2a55f44f4439c09368b9443cd0ee72a78ce44e3e757b3b0b2b5 source=B:abstract@781a90f0fef4d1e4abdcb146a60bae57dc14a9ed07565c825ce0c541c82c60be source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce source=B:sec5:rate-condition@fcbdad218eb0beddee7395390f417fcec2eae16fdb58db9dda0b09ecdcdf72ae -->

* `APosteriori.PaperSpec.rem_direct_benchmark_mono` (`B:rem:direct-benchmark-mono`). Reading at
  `8d96ee2b`. B:rem:direct-benchmark-mono (appendices.tex 1011–1057, Remark D.1), for the
  benchmark of §6.1.1 (body.tex 892–906: b = āG⁺G EX − β₁G*Y, σ = σ₀ − β₁G*Z,
  h(e) = h₀ − β₁G*U(e), f = β₂GX + c̄G EX, g = GX + ḠG EX, T = 1, one mark; the β₁ > 0 branch,
  908–909; G of full rank with c_G = s_min(G)⁻², Assumption 2.4): with a = |G EδX|,
  y = |G* EδY|, |G⁺G EδX| ≤ √c_G·a bounds the cross term by |ā|√c_G·a·y (1012–1015);
  M = [[β₂ + c̄, −|ā|√c_G/2], [−|ā|√c_G/2, β₁]] (1016–1019); with positive diagonal entries M is
  positive definite precisely when (β₂ + c̄)β₁ > ā²c_G/4 (1020–1021); with λ_min = λ_min(M) > 0
  the interior pairing is at most −β₂(E|GδX|² − a²) − β₁(E|G*δY|² − y² + E|G*δZ|²_F +
  E‖G*δU‖²) − (a, y)M(a, y)ᵀ, so Assumption 2.5 holds with β̂₁ = min{β₁, λ_min},
  β̂₂ = min{β₂, λ_min}, α = 1, provided β₂ ≥ 0, β₂ > 0 when m > n, and Ḡ ≥ 0, the terminal
  pairing being E|GδX_T|² + Ḡ|G EδX_T|² (1022–1039). The proposition is a conjunction. (i) For
  all n, m, every G ∈ ℝ^{m×n} and all real ā, c̄, β₁, β₂ with β₁ > 0 and β₂ + c̄ > 0, the 2×2
  matrix with the printed entries (−|ā|·√c_G/2 off the diagonal, c_G = (s_min(G)²)⁻¹) is
  `Matrix.PosDef` iff ā²c_G/4 < (β₂ + c̄)β₁. (ii) Over every filtered probability space and
  σ-finite ν on a countably generated E, for n, m ≥ 1, any d, T > 0, every G with
  rank G = min(m, n), all real ā, c̄, Ḡ, β₁, β₂ and all σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ): if β₁ > 0,
  β₂ ≥ 0, β₂ > 0 when n < m, Ḡ ≥ 0 and ā²c_G/4 < (β₂ + c̄)β₁, then λ_min > 0 and `benchCoeffs`
  satisfies Assumption 2.5 (terminal inequality for all F_T-measurable square-integrable X_T,
  X'_T; interior inequality for a.e. t ∈ [0, T] on 𝒟_t with the pairing integrable; admissible
  constants) with G, α = 1, min(β₁, λ_min), min(β₂, λ_min). λ_min is the closed form
  ((p + r) − √((p − r)² + 4q²))/2 of the smaller eigenvalue, computed with q = −ā√c_G/2, which
  has the square of the printed entry, so it is the λ_min of the printed M. Representation
  choices: (i) is stated at every G; at a rank-deficient G, c_G is Lean's 0⁻¹ = 0 and the
  equivalence is still the 2×2 criterion, a case no printed use reaches. The benchmark is read
  over every T, ν, σ₀, h₀ ∈ L²(ν), n, m, d and real couplings; the reported settings are
  instances. In (ii) β₂ + c̄ > 0 follows from β₁ > 0 and the determinant condition. The cross-term
  bound, the interior bound (1022–1031) and the terminal-pairing identity are steps whose
  conclusion (ii) states. The hypotheses of (ii) are now exactly the printed ones: β₁ > 0 (the
  β₁ > 0 branch and the positive diagonal), β₂ ≥ 0 with β₂ > 0 when m > n and Ḡ ≥ 0 (1037–1039),
  full rank (Assumption 2.4). The remark's other sentences are other clauses: "which holds for
  every reported setting" (1021) is `tab_certcard_scalar` and `tab_certcard_rank_geometry`;
  "Every reported setting has β₂ > 0 and Ḡ > 0" (1039) is the rank-case conjuncts of the latter
  and, for the scalar sweeps, no clause (Findings); lines 1041–1050 are `rem_joint_admiss`; the
  floors (1052–1054) are `rem_direct_benchmark_mono_floors`; line 1056 points to Remark D.2.
  Witness `rem_direct_benchmark_mono_hypotheses`: G = 1 has full rank, β₁ = 1 > 0,
  β₂ + c̄ = 6/5 > 0 and (1/5)²·c_G/4 < 6/5: the base scalar setting, non-degenerate (ā ≠ 0); n, m,
  T > 0, β₂ ≥ 0 and Ḡ ≥ 0 are not stated but hold trivially there. The docstring quotes the
  current text (−|ā|√c_G/2, the proviso of 1037) and matches the term. Changed since the reading
  at `0f005307`: M's off-diagonal entry is now −|ā|√c_G/2 in the text and in (i) (it was −ā); the
  hypotheses β₂ ≥ 0, β₂ > 0 when m > n and Ḡ ≥ 0, which that reading found unprinted, are now
  printed; the remark moved to lines 1011–1057. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_direct_benchmark_mono ed839d34f480cba11361d350d85ecf55 by=claude-auditor source=B:rem:direct-benchmark-mono@9d935ef40eb67bd67acad4ddb7afcac01939479447b119b0ba1b04daa56de1e0 -->

* `APosteriori.PaperSpec.rem_direct_benchmark_mono_floors` (`B:rem:direct-benchmark-mono`,
  `B:macros:apocert`, `B:macros:mono`). Reading at `8d96ee2b`. B:rem:direct-benchmark-mono
  (appendices.tex 1052–1054): "For β₁ = β₂ = 1, 2, 0.3 at c_G = ν(E) = 1, the computed eigenvalue
  floors are 0.95, 1.95, 0.25", the couplings being those of the scalar sweeps, ā = c̄ = 0.2
  (body.tex 903). B:macros:apocert (results-macros.tex 3, 6–8): coupling 0.2, β = 1, 2, 0.3.
  B:macros:mono (figs/aposteriori_mono.tex 1–3): the printed 0.95, 1.95, 0.25 (line 4, 0.84, is
  other clauses'). The proposition: with λ(β) the smaller eigenvalue of
  [[β + 1/5, −1/10], [−1/10, β]] (`benchLambdaMin` at G = 1, ā = c̄ = 1/5, β₁ = β₂ = β),
  0.95 ≤ λ(1) < 0.96, 1.95 ≤ λ(2) < 1.96 and 0.25 ≤ λ(3/10) < 0.26. Values: λ(β) =
  β + (1 − √2)/10 ≈ β − 0.0414, i.e. 0.9586, 1.9586, 0.2586. Representation choices: a "computed
  floor" is the two-decimal truncation of λ_min (a lower bound within 0.01); rounding would give
  0.96, 1.96, 0.26, so truncation is the reading the printed values admit; c_G = 1 through G = 1
  (M depends on G only through c_G); ν(E) does not enter M; the floor read as
  β̂ = min{β, λ_min} gives the same numbers, since λ_min < β. Closed proposition: no hypotheses,
  no witness. The docstring quotes lines 1052–1054 and matches the term. Changed since the reading
  at `0f005307`: only line numbers (then 1048–1050). Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_direct_benchmark_mono_floors ed839d34f480cba1f3401436164f15a3 by=claude-auditor source=B:rem:direct-benchmark-mono@9d935ef40eb67bd67acad4ddb7afcac01939479447b119b0ba1b04daa56de1e0 source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 source=B:macros:mono@49179d8fcbd4953bd59db4ac762b4d991d6503d928e2fda1a25c1ae3b329847a -->

* `APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr` (`B:rem:exact-effectivity`,
  `B:fig:matched`, `B:ssec:matched`). Reading at `8d96ee2b`. B:rem:exact-effectivity (Remark 6.1,
  body.tex 950–965): on the scalar state-law affine benchmark (m = n = d = 1, G = 1), perturbing
  only Z and U by arbitrary square-integrable ℱ_{t_i}-measurable integrands, with X, Y, M
  unchanged and A = Σ_i τ E(|Ẑ_i − Z_i|² + ‖Û_i − U_i‖²_{L²(ν)}): Dπ = A, Eπ = (1 + β₁²)A, so
  Dπ/Eπ = (1 + β₁²)⁻¹ whenever A > 0, also with a deterministic mark-dependent jump profile; this
  clause is the ratio. B:fig:matched (body.tex 1675–1678): the curve of Figure 3 is "the
  population prediction (1 + β₁²)⁻¹" of the integrand effectivity on the continuous-mark
  benchmark, and the three integrand markers overlap near their common predicted values (the rest
  describes plotted output). B:ssec:matched (body.tex 1650–1653): "Remark 6.1 explains the
  integrand ratios ... with β₂ = 1 ..., the feedback coefficients β₁ = 0.3 and 2 give predictions
  1/1.09 ≃ 0.9174 and 1/5 = 0.2", Remark 6.1's ratio on the continuous-mark benchmark at those β₁
  (the arithmetic is sec9_matched_predictions). The proposition: for every enlarged Lévy basis
  with d = 1 and σ-finite ν, τ = T/N > 0, all ā, c̄, Ḡ, β₁, β₂, σ₀, h₀ ∈ L²(ν) and ξ₀, every exact
  discrete solution Θπ of the benchmark with G = 1 (IsScheme, Follows, X₀ = ξ₀ a.s.) and every
  candidate Θ ∈ S_π whose X, Y, M agree a.s. with those of Θπ at every node: if
  A = Σ_i τ E‖(Ẑ_i, Û_i) − (Z_i, U_i)‖²_{ℝ ⊕₂ L²(ν)} > 0, then Eπ > 0 and Dπ/Eπ = 1/(1 + β₁²).
  Representation choices: the exact solution is a hypothesis; Eπ at the true ξ₀ and own laws (an
  integrand-only perturbation leaves the state mean, the only law input, unchanged, so the
  control-variate input of the measurements gives the same population value); h₀ is any L²(ν)
  profile and ν any σ-finite measure, which covers the continuous-mark benchmark (ν = Λde on
  [0, 1], h₀ := h₀χ) and each integrand direction Z, U_∥, U_⊥; β₁ is unconstrained, so 0.3 and 2
  are instances; every grid. Broader in data only. Witness `rem_exact_effectivity_hypotheses`: the
  exact solution of `bench_instance` (ν = δ₀, ā = 0, σ₀ = h₀ = 0, ξ₀ = 0) with a unit Brownian
  shift, A > 0: degenerate data, not vacuous. Since the audit (b7 Finding 5) the clause is a clause
  of B:ssec:matched, with that claim's scope note naming it for the predictions: resolved.
  Otherwise unchanged since `0f005307`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_ratio_corr ed839d34f480cba18513cc687a8742c2 by=claude-auditor source=B:rem:exact-effectivity@d02b39a21543af716db8f934daece687a9cc5951e4add9ff310afce2884b77da source=B:fig:matched@2b6868ddca81fb515980a4771026581d502e0f860070d00a630a391e08fb4ec9 source=B:ssec:matched@220710852cc5b46ad16f11d9914bf828d3911ef6cbe085fd1d8a08bf81250a25 -->

* `APosteriori.PaperSpec.rem_joint_admiss` (`B:rem:direct-benchmark-mono`,
  `B:subsec:benchmark-protocol`, `B:ass:offdiag`, `B:sec9:omega-zero`, `B:macros:apocert`).
  Reading at `8d96ee2b`. The proposition: under the hypotheses of (ii) of
  `rem_direct_benchmark_mono` (every filtered probability space, σ-finite ν on a countably
  generated E, n, m ≥ 1, any d, T > 0, G of full rank, any ā, c̄, σ₀, h₀, β₁ > 0, β₂ ≥ 0 with
  β₂ > 0 when n < m, Ḡ ≥ 0, ā²c_G/4 < (β₂ + c̄)β₁), with C = `benchCoeffs`, λ = λ_min(M) and
  L = max{β₁‖G‖, β₂‖G‖, |ā| + |c̄|‖G‖, ‖G‖ max{1, |Ḡ|}} (‖G‖ the operator norm of x ↦ Gx): λ > 0;
  Assumption 2.3 with L; Assumption 2.5 with G, α = 1, min(β₁, λ), min(β₂, λ); for every N,
  Convention 3.1 on the grid tᵢ = iT/N, i < N, with G, L, min(β₁, λ), min(β₂, λ); Assumption C.1
  with L_μ = L; and timeModulus T C τ = 0 for every τ. B:rem:direct-benchmark-mono (appendices.tex
  1041–1050): the mean map is 1-Lipschitz for W₂ and ‖G⁺G‖ ≤ 1, "Thus Assumption 2.3 holds with
  L := max{…}" (the conjunct, with exactly the printed L); only b, f, g depend on the law, with
  constants |ā|, |c̄|‖G‖, |Ḡ|‖G‖, "hence Assumption C.1 holds with L_μ = L" (the conjunct);
  "Time independence gives Convention 3.1 at every node and ω ≡ 0" (the last two conjuncts); the
  λ > 0 and Assumption 2.5 conjuncts restate 1020–1039. B:subsec:benchmark-protocol (body.tex
  908–922): the jump term is dissipative, so the benchmark is in the β₁ > 0 branch (β̂₁ =
  min(β₁, λ) > 0 from β₁, λ > 0, not a separate conjunct); "Each setting satisfies Assumption 2.5"
  is the Assumption 2.5 conjunct for every setting meeting the determinant condition, σ₀ = 0
  (setting (iv)) through the quantifier over σ₀; "The terminal constant is α = 1"; that each
  reported setting meets the condition is `tab_certcard_scalar` and `tab_certcard_rank_geometry`.
  B:ass:offdiag (appendices.tex 800–801): the AssumptionC1 conjunct is the last sentence for the
  linear family, stated only on Remark D.1's range (β₁ > 0, Ḡ ≥ 0, the determinant condition),
  although the bound needs none of it; every reported setting is in that range. B:sec9:omega-zero
  (body.tex 1554 from column 36 to 1555): "Here ω ≡ 0 because the coefficients are time
  independent", for the benchmark of Figure 2(a): the last conjunct, on the same range (the
  general "because" is `rem_omega_independent`). B:macros:apocert (results-macros.tex 3–8): the
  coupling 0.2 and β ∈ {1, 2, 0.3} are values of the quantified parameters; α = 1 is printed
  literally (body.tex 922, appendices.tex 1035); line 5 (apocert.G = 1) is printed nowhere.
  Representation choices: those of `rem_direct_benchmark_mono` (ii); one bundle under all of the
  remark's hypotheses, so for Assumption 2.3, C.1 and ω ≡ 0, which hold for every β₁, β₂ ≥ 0, it
  carries hypotheses those sentences do not need, though not hypotheses the remark's setting lacks;
  Convention 3.1 as `Convention31` at the nodes i < N (every node including T is
  `rem_joint_admiss_every_t`); ω as `timeModulus` on [0, T] for every real τ. The mean-map bound
  and the per-coefficient law constants are steps it does not state (Findings). Joint Borel
  measurability and Assumption 2.2, printed for this benchmark nowhere, are not in it. Witness
  `rem_joint_admiss_hypotheses`: G = 1 has full rank, β₁ = 1 > 0 and the determinant condition
  holds at ā = c̄ = 1/5 (the base scalar setting); β₂ ≥ 0, Ḡ ≥ 0 and T > 0 are not stated but hold
  trivially. Non-degenerate. The docstring quotes lines 1042–1050 and matches the term. Changed
  since the reading at `3abc637a`: the remark now prints β₂ ≥ 0 (β₂ > 0 when m > n) and Ḡ ≥ 0, so
  the proposition no longer adds unprinted hypotheses; M now prints −|ā|; the remark's lines
  moved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_joint_admiss ed839d34f480cba15c4b620485a8780d by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:rem:direct-benchmark-mono@9d935ef40eb67bd67acad4ddb7afcac01939479447b119b0ba1b04daa56de1e0 source=B:subsec:benchmark-protocol@bcd76bfdc805dd69d77fc434aa7711d0b10fe988a9d3cf5ee479edfdcc625865 source=B:sec9:omega-zero@32424df7145483d81377a67f7e295b2b6f0dfc4aaa0b294415e91ed3a65d46fd source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 -->

* `APosteriori.PaperSpec.rem_lawplugin` (`B:rem:lawplugin`). Reading at `8d96ee2b`.
  B:rem:lawplugin (appendices.tex 847–869): the conditioning protocol (848–850); with C_eff and
  C_rel the efficiency and reliability constants of Theorem 4.1, K_μ := C L_μ(1 + T) with C the
  universal constant of Proposition C.2, and 𝒲 := 𝒲(ϱ^A), on grids satisfying the reliability
  restriction, C_eff⁻¹(√Eπ^plug − K_μ𝒲)₊² ≤ Dπ ≤ C_rel(√Eπ^plug + K_μ𝒲)² (851–862); 863–864 (no
  rate for 𝒲) and 866–868 (protocol) belong to other clauses or none. The proposition: for every
  K > 0 with which the body of `prop_lawbridge` holds, every C_eff, K' with
  0 < C_eff(L, T) ≤ K'(1 + T)²(1 + L)² for L, T ≥ 0, and every τ₀, C_rel with which the body of
  `thm_discrete` holds with this C_eff: on the enlarged basis, n, m ≥ 1, T > 0, joint Borel
  measurability, Assumptions 2.2–2.5, C.1 with L_μ, every grid with Convention31 and T/N < τ₀,
  every exact Θπ with X₀ = ξ₀, every Θ ∈ 𝒮_π with square-integrable evaluations, and every ϱ, ρ:
  C_eff(L, T)⁻¹ max(√EpiPlug − K L_μ(1 + T)𝒲, 0)² ≤ Dπ ≤ C_rel(·)(√EpiPlug + K L_μ(1 + T)𝒲)². The
  two hypothesis bodies are verbatim those of `prop_lawbridge` and `thm_discrete`. Representation
  choices: "the constants" of the two results read universally (every witness of each); ϱ^A as
  any fixed (ϱ, ρ); the L² hypothesis is redundant under Convention 3.1 and Assumption 2.3; the
  conditioning of 848–850 is `rem_lawplugin_sample_split`. Change since `0f005307`: the constants
  were fresh existentials linked neither to Proposition C.2 nor to Theorem 4.1 (audit b8 finding 1,
  NARROWER); they are now those of the two results, one of b8's faithful forms — resolved, and the
  scope note describes the new form. Witness: `rem_lawplugin_hypotheses` (both results hold, so
  the quantified constants exist; the benchmark with C.1, Convention 3.1, an exact solution and
  the L² evaluations), non-degenerate. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_lawplugin ed839d34f480cba1d41d6a1492ea4129 by=claude-auditor source=B:rem:lawplugin@fd8f9858933f3596ad06783518b32d4e98ebd07d90618a79040b27e5e4cd9415 -->

* `APosteriori.PaperSpec.sec3_orthogonal_witness` (`B:sec:scheme`). Reading at `8d96ee2b`.
  B:sec:scheme (body.tex 445–450, after Lemma 3.4): "The discrete orthogonal component need not
  vanish. For d ≥ 1, ΔMᵢ = ((ΔW⁽¹⁾ᵢ)² − τ)e₁ is a nonzero admissible increment", admissible as in
  Definition 3.3 (381–395: Eᵢ[ΔMᵢ] = 0, Eᵢ[ΔMᵢΔWᵢᵀ] = 0 and Eᵢ[ΔMᵢ(∫a ΔÑᵢ)ᵀ] = 0 for every
  square-integrable ℱ_{tᵢ}-measurable a). The proposition: on the enlarged basis, for every τ > 0,
  N, step i < N and Brownian coordinate j < d, the scalar (ΔWᵢʲ)² − τ is `IsAdmissibleIncr` (in L²,
  ℱ_{tᵢ₊₁}-measurable, Eᵢ-centred, Eᵢ-orthogonal to every ΔWᵢᵏ and to ∫a ΔÑᵢ for every
  square-integrable a ∈ L²(ν) measurable at tᵢ) and is not a.s. zero. Representation choices: the
  vector increment as its one nonzero coordinate (admissibility in ℝᵐ is coordinatewise, the other
  coordinates being 0); every j, not only j = 1; d ≥ 1 as the nonemptiness of `Fin d`; "nonzero"
  as not a.s. zero; "need not vanish" carried by the witness (by the uniqueness of Lemma 3.4,
  R := ΔMᵢ is its own orthogonal component). Change: the unprinted conjunct
  E[((ΔWᵢʲ)² − τ)²] = 2τ² (audit b2 finding 2, BROADER) is dropped, and the docstring matches the
  term — resolved. Witness: `sec3_orthogonal_witness_hypotheses`, a Lévy driver with d = 1; the
  non-vanishing conclusion makes the instance non-degenerate. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec3_orthogonal_witness ed839d34f480cba13c2ca528ed44f170 by=claude-auditor source=B:sec:scheme@1bac2e4341a57032a1c6e89a5166e5ed47a232a6669273292aa5df03e0af781f -->

* `APosteriori.PaperSpec.sec6_continuous_wellposed` (`B:sec:contres`). Reading at `8d96ee2b`.
  B:sec:contres (body.tex 709–712): under Assumptions 2.2–2.5 the continuous system (1.1) has a
  unique solution Θ ∈ 𝒮 [companion paper, Theorems 3.3 and 3.5]; "The continuous-time error below
  is measured against this solution" fixes the comparator (a definition). The basis of §2.1
  (126–136) carries "a d-dimensional Brownian motion" with no range for d, and line 446 ("For
  d ≥ 1, …") shows that d = 0 is in the paper's range. The proposition: on the enlarged basis,
  n, m ≥ 1, T > 0 and d ≥ 1, joint Borel measurability and Assumptions 2.2–2.5 (rank
  G = min(m, n)): some (X, Y, Z, U) is a `ContinuousSolution` (a solution of (1.1) in 𝒮 with an
  existential representative of the jump coefficient), and any two solutions have X and Y
  indistinguishable on [0, T] and Z, U differences of zero energy. Representation choices: 𝒮
  through the dependency's weak solution with sup_t E|·|² bounds; uniqueness modulo the
  identifications of 𝒮; n, m ≥ 1 and T > 0. Narrower than printed: d ≥ 1 is assumed, so for d = 0
  (a pure-jump system, in the paper's range) existence and uniqueness of the comparator are not
  stated, and the §5 clauses, which admit d = 0, then rest on an assumed solution. The scope note
  records the restriction as the range of the cited theorems (audit b3 finding 3: recorded in the
  claim, as one of b3's options); the docstring ("§5 preamble: existence and uniqueness of the
  continuous comparator.") still does not mention it, and the manuscript does not print d ≥ 1.
  Witness: `sec4_hypotheses` (the d = 1 benchmark), non-degenerate. Verdict: NARROWER (d = 0
  excluded; disclosed in the scope note only).
  <!-- spec-review: APosteriori.PaperSpec.sec6_continuous_wellposed ed839d34f480cba13c2db498323fe325 by=claude-auditor source=B:sec:contres@a17ba58c752dbcaaee1000ffeb6f55c0649ba9c5bace616d50ec9bfaa7630af5 -->

* `APosteriori.PaperSpec.sec8_contmark_reference` (`B:ssec:contmark`). Reading at `8d96ee2b`.
  B:ssec:contmark (body.tex 1078–1095): on E = [0, 1] with ν = Λ de (Λ = 1, `contLambdaVal`) and
  the jump coefficient h(e) = h₀χ(e) − β₁U(e), χ(e) = 1 + (√2/2)cos(πe), under the Table 1
  protocol: since the compensated integral is conditionally centred, the affine coefficient Aᵢ
  satisfies the Riccati recursion of §6.1.1, and the exact jump integrand is
  Uᵢ(e) = A_{i+1}h₀χ(e)/(1 + β₁A_{i+1}), an element of L²(ν) per step, "depending nontrivially on
  the mark e". The proposition states, in the standing setting (Lévy driver of intensity dt ν,
  enlarged filtration with an independent 𝒢₀, τ = T/N > 0) with marks in ℝ: for every σ-finite ν
  on ℝ, the scalar benchmark n = m = 1, G = 1 with β₁, β₂ ≥ 0 and any ā, c̄, Ḡ, σ₀, a floor
  h₀ ∈ L²(ν) equal ν-a.e. to hχ, A_N = 1 and Aᵢ = (A_{i+1} + τβ₂)/(1 + τβ₁A_{i+1}), every exact
  discrete solution has (i) Yₖ = AₖXₖ + pₖ a.s. with pₖ ∈ ℝ at every node, (ii) a.s., ν-a.e.,
  Uᵢ(e) = A_{i+1}hχ(e)/(1 + β₁A_{i+1}) at every step, and (iii) if ν = Λ·Leb|[0,1] with Λ > 0 and
  h ≠ 0, then at every step, a.s., e ↦ Uᵢ(e) is not ν-a.e. equal to any constant. Representation
  choices: E = [0, 1] as ℝ with ν carried by [0, 1]; the printed scalar h₀ is h and the floor field
  is hχ; A is the §6.1.1 recursion at G = 1; "an element of L²(ν)" is the type of the integrand;
  "depending nontrivially" as "not ν-a.e. constant", which needs h ≠ 0 (at h = 0, Uᵢ = 0) and holds
  because A_{i+1} > 0 and χ is strictly decreasing on [0, 1]; the exact discrete solution as
  IsScheme ∧ Follows benchCoeffs. Broader than printed in (i)–(ii) (any σ-finite ν, any
  coefficients); (iii) at exactly the printed family ν = Λ de. Witness:
  `sec8_contmark_reference_hypotheses` at ν = Leb|[0,1] (Λ = 1, with the conjunct
  ν = ofReal 1 • Leb|[0,1], so the hypotheses of (iii) hold too), h = 1, β₁ = β₂ = 1 and A > 0, so
  the integrand is nonzero; ā = 0, σ₀ = 1 instead of the Table 1 values, which is harmless. Compared
  with the earlier reading (rereads.md 1285–1295): conjunct (iii) is new; it resolves audit b4
  Finding 5 (no clause stated "depending nontrivially on the mark"). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_reference ed839d34f480cba1b1d9000c5a728c12 by=claude-auditor source=B:ssec:contmark@b03b713b78a73eadf019ab7f7f5a7c2df86867dc351e118e912b6b13b56e47fb -->

* `APosteriori.PaperSpec.sec8_contmark_single_mark` (`B:ssec:contmark`, `B:sec9:offprofile`,
  `B:tab:jumpladder`). Reading at `8d96ee2b`. B:ssec:contmark (body.tex 1078 and 1100–1102): the
  benchmarks of §6.1.1–§6.1.3 carry a single mark, "so Uᵢ has one degree of freedom per step", and
  an off-profile error, which keeps the component along the exact profile, "cannot arise in a
  single-mark model". B:sec9:offprofile (body.tex 1601): every jump structure except the single
  mark admits an off-profile perturbation; this clause gives the exception. B:tab:jumpladder
  (body.tex 1616–1617, Table 6 caption): "An off-profile mark-shape perturbation requires more than
  one integrand degree of freedom", a necessary condition. The proposition states (a) for every
  measure ν on any measurable space with rank_ℝ L²(ν) ≤ 1 and every nonzero χ ∈ L²(ν): every
  g ∈ L²(ν) is rχ for some real r, and every δ ∈ L²(ν) with ⟨δ, χ⟩ = 0 is zero; and (b) for every
  mark e₀ and mass c ∈ [0, ∞], rank_ℝ L²(c δ_{e₀}) ≤ 1. Representation choices: the degrees of
  freedom of the jump integrand of one step are the dimension of L²(ν) (Module.rank of the L²
  classes), applied to Uᵢ(ω) and to the error ω by ω; "off-profile" is "orthogonal to a nonzero
  profile"; "one degree of freedom" is read as "at most one" (that L²(c δ_{e₀}) has dimension
  exactly one for 0 < c < ∞ is not stated; nothing printed uses it). The caption is stated in its
  general form, whose contrapositive is exactly the printed necessary condition: a nonzero
  direction orthogonal to a nonzero profile forces dim L²(ν) > 1. Witness:
  `sec8_contmark_single_mark_hypotheses`, unit mass at 0 ∈ ℝ with the nonzero constant profile;
  not degenerate. Compared with the earlier reading (rereads.md 5015–5034: the statement then held
  only for L²(c δ_{e₀}), c ≠ ∞): generalised to every measure with dim L²(ν) ≤ 1, which resolves
  audit b7 Finding 6 (caption read only at point masses). Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_single_mark ed839d34f480cba16fd36f12ed534eee by=claude-auditor source=B:ssec:contmark@b03b713b78a73eadf019ab7f7f5a7c2df86867dc351e118e912b6b13b56e47fb source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 source=B:tab:jumpladder@57de78fd7666a1c6fc589016dffe552409e2de3b8cd7d895110e4a7e11e53a29 -->

* `APosteriori.PaperSpec.sec8_infmark_completion` (`B:ssec:infmark`, `B:sec9:second-moments`).
  Reading at `8d96ee2b`. B:ssec:infmark (body.tex 1146–1151): each cell carries the small-jump
  contribution through a Gaussian increment with covariance τΣ(η); "these increments are
  independent across cells, of ΔW and of the simulated marks e > η"; for integrands in V_J the
  completed increments are conditionally centred, orthogonal to ΔWᵢ, and satisfy the
  compensated-Poisson isometry with respect to the full Lévy measure, for every η; lines 1153–1156
  draw the consequence that the direct jump contributions keep their second moments.
  B:sec9:second-moments (body.tex 1610–1613): the covariance-completed increments have the second
  moments the isometry requires (no independence is printed there). The proposition states, for
  τ > 0, Λ > 0, 0 < η < 1 on any probability space: if L : Fin 4 → Ω → ℝ and W are measurable and
  square integrable, G has law N(0, τΣ(η)) (Σ(η) the Gram on (0, η], J = 4), m ≤ mΩ is a
  σ-algebra with E[Lⱼ | m] = 0, E[LⱼLₖ | m] = τΓ(η)ⱼₖ (Γ(η) the Gram on (η, ∞)) and E[WLⱼ | m] = 0,
  and G is independent of m ∨ σ(L) ∨ σ(W), then for all m-measurable coefficient vectors a, b with
  E‖Σⱼaⱼqⱼ‖²_{L²(ν)} < ∞ and E‖Σₖbₖqₖ‖²_{L²(ν)} < ∞, writing Sⱼ = Lⱼ + Gⱼ: E[ΣⱼaⱼSⱼ | m] = 0,
  E[W·ΣⱼaⱼSⱼ | m] = 0 and E[(ΣⱼaⱼSⱼ)(ΣₖbₖSₖ) | m] = τ∫(Σⱼaⱼqⱼ)(Σₖbₖqₖ) dν with the full ν.
  Representation choices: one cell with node σ-algebra m (ℱ_{tᵢ}); the exactly simulated large-jump
  increments enter only through their conditional moments, taken as hypotheses (the witness derives
  them from a driver); scalar W, the d-dimensional statement coordinatewise; integrands in V₄
  through node-measurable coordinates; "for every η" as η ∈ (0, 1); independence across cells is
  carried by G ⫫ m when m contains the earlier cells' draws. Narrower than printed, by a hypothesis
  the passage does not print. The passage lists three independences (across cells, of ΔW, of the
  simulated marks); the clause assumes G independent of the whole node σ-algebra jointly with the
  cell's ΔW and large-jump increments, and in the paper's basis ℱ_{t₀} contains the initial datum
  X₀ ~ N(0, 1) (body.tex 132–134, Table 1). The printed list does not give this, and without it
  the printed conclusion fails: take G₀ = f(X₀) with f a Borel map pushing N(0, 1) to N(0, τΣ(η))
  and fresh draws in the later cells; every printed independence holds (jointly, even) and the
  law is the printed one, yet for the integrand q₀, E[S₀ | ℱ_{t₀}] is the first coordinate of G₀,
  not 0 (Σ(η)₀₀ = Λη > 0), and the conditional isometry fails as well. The standing basis also puts
  "any auxiliary randomness used to construct the candidate" into ℱ₀ (body.tex 133–134), and the
  passage does not say with respect to which filtration the completed drive is conditioned. The
  scope note (the printed list, the joint independence the clause takes, the first-cell
  counterexample, "a manuscript issue asks for it to be printed") and the docstring (lines 59–63)
  record this difference correctly: the record is honest. Two gaps remain. The scope note ascribes
  the need only to "the conditional centring", while the isometry's cross terms E[LⱼGₖ | m] = 0
  need the joint independence from L too, which the pairwise printed list does not give. And by
  acceptance/README.md ("the theorem takes no premise the manuscript does not state"; a false
  printed claim "is refuted and a corrected statement is added beside it") this is a corrected
  statement in the place of the original clause, with no refuting clause and no `corrects` link,
  so B:ssec:infmark and B:sec9:second-moments can reach "accepted" while body.tex 1147–1151, as
  printed, is false. Witness: `sec8_infmark_completion_hypotheses` (Λ = 1, η = 10⁻³, τ = 1/20,
  cell (t₁, t₂]): L the compensated large-jump feature integrals of a Lévy driver, W = ΔW₁,
  m = ℱ_{t₁} enlarged by a Gaussian initial datum, G an independent coordinate of a product space,
  Σ(η)₀₀ = 1/1000 and Γ(η)₀₀ = 999/1000 positive; not degenerate. Compared with the earlier reading
  (rereads.md 7154–7194, made before the marks were printed; it already flagged the independence
  "beyond the literal text"): the proposition is unchanged; the docstring now quotes the 8d96ee2b
  sentence (audit b5 Finding 4 resolved); docstring and scope note now name the initial datum and
  the joint independence (audit b5 Finding 1 resolved as a record, its proposition kept, as that
  finding allowed); the printed sentence still lacks the independence. Verdict: NARROWER (an
  unprinted joint independence from the node σ-algebra, without which the printed claim is false;
  documented, not refuted and corrected).
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completion ed839d34f480cba143e3bfa58cbda809 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 source=B:sec9:second-moments@11e8bf5a8cb94bb2fa68d4aa678235eaf33ca3d0ecf91277ea4fce7d62113c7e -->

* `APosteriori.PaperSpec.sec8_infmark_cov` (`B:ssec:infmark`). Reading at `8d96ee2b`.
  B:ssec:infmark (body.tex 1145–1146): the small-jump channel (0, η] contributes the closed-form
  covariance Σ(η) = O(η) on V_J. The proposition states, for Λ > 0, 0 ≤ η ≤ 1 and all j, k ∈ ℕ:
  |∫_{(0,η]} qⱼqₖ dν| ≤ 2Λη. Representation choices: Σ(η) is defined as the Gram ∫_{(0,η]} qⱼqₖ dν
  (markGram); that this Gram is the per-unit-time covariance of the compensated sub-η feature
  increments is an instance of the compensated-Poisson isometry that no clause states (the scope
  note says so); O(η) as the explicit bound 2Λη, uniform in j, k (stronger than O(η) on V₄);
  "closed-form" is not formalised. Witness: Λ = 1, η = 10⁻³. Audit b5 Finding 3 (the covariance
  τΣ(η) of the sub-η increments is unstated) is not resolved; it is conceded in the scope note.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_cov ed839d34f480cba1ac0dfbf04182a931 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 -->

* `APosteriori.PaperSpec.sec8_infmark_gram` (`B:ssec:infmark`, `B:sec9:offprofile`). Reading at
  `8d96ee2b`. B:ssec:infmark (body.tex 1121–1125): with φⱼ the cosine basis of §6.1.4 the weighted
  features qⱼ(e) = eφⱼ(e) have Gram (⟨qⱼ, qₖ⟩_{L²(ν)}) = ΛI. B:sec9:offprofile (body.tex 1601):
  at infinite activity an off-profile perturbation exists; with `sec8_infmark_integrand` (exact
  integrand along q₀ + ½q₁) this Gram makes q₂, q₃ orthogonal to the profile. The proposition
  states, for Λ > 0 and all j, k ∈ ℕ: qⱼ ∈ L²(ν) and ∫qⱼqₖ dν = Λ if j = k and 0 otherwise.
  Representation choices: φ₀ = 1, φⱼ = √2 cos(jπe) (cosBasis); all j, k ∈ ℕ rather than j, k < J;
  the orthogonality of q₂, q₃ to q₀ + ½q₁ used by §7.1.6 is an immediate consequence, not a
  conjunct. Witness: Λ = 1. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_gram ed839d34f480cba1d2c252fa3d006ef8 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 -->

* `APosteriori.PaperSpec.sec8_infmark_integrand` (`B:ssec:infmark`, `B:sec9:offprofile`). Reading
  at `8d96ee2b`. B:ssec:infmark (body.tex 1129–1136): for the driving profile χ_∞(e) = eχ(e) the
  affine decoupling has the same form, and the exact jump integrand
  Uᵢ(e) = A_{i+1}h₀χ_∞(e)/(1 + β₁A_{i+1}) lies in V_J = span{q₀, …, q_{J−1}}, J = 4.
  B:sec9:offprofile (body.tex 1601) uses that it lies along q₀ + ½q₁. The proposition states, for
  Λ > 0, a Lévy driver over nuInf Λ, the scalar benchmark n = m = 1, G = 1 with β₁, β₂ ≥ 0 and any
  ā, c̄, Ḡ, σ₀, a floor h₀ ∈ L²(ν) equal ν-a.e. to hχ_∞ and the scalar recursion A: every exact
  discrete solution has Yₖ = AₖXₖ + pₖ a.s. at every node and, at every step, a.s. and ν-a.e.,
  Uᵢ(e) = κᵢhχ_∞(e) = κᵢh q₀(e) + ½κᵢh q₁(e), κᵢ = A_{i+1}/(1 + β₁A_{i+1}). Representation choices:
  the jump coefficient h₀χ_∞ − β₁U (what "for the driving profile χ_∞" means), the printed h₀ as h;
  membership of V₄ as explicit coordinates in span{q₀, q₁}; "the pointwise Kunita–Watanabe
  identification is independent of ν(E)" is the reason given, not a conjunct. Witness:
  `sec8_infmark_integrand_hypotheses` at Λ = 1, h = 1, β₁ = β₂ = 1 and A > 0 (ā = 0, σ₀ = 1), so
  the integrand is nonzero. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_integrand ed839d34f480cba19c3fef537c158028 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 source=B:sec9:offprofile@086cf9673a5db64c47e522e9884e370f7ef7e8a8aa233b40367013313c078ff3 -->

* `APosteriori.PaperSpec.sec8_infmark_measure` (`B:ssec:infmark`). Reading at `8d96ee2b`.
  B:ssec:infmark (body.tex 1110–1121): E = (0, 1], ν = Λe⁻²de (Λ = 1, `infLambdaVal`) has
  ν(E) = ∞, ∫e dν = ∞, ∫e² dν = Λ, and multiplication by ρ(e) = e is an isometry L²(ρ²ν) → L²(ν)
  since ρ²ν = Λ de. The proposition states, for every Λ > 0, with nuInf Λ = Leb|(0,1] with density
  Λ/e² (a measure on ℝ carried by (0, 1]): total mass ∞, ∫⁻ e dν = ∞, ∫⁻ e² dν = Λ, ν with density
  e² equals Λ·Leb|(0,1], and ∫⁻ |e f(e)|² dν = ∫⁻ |f|² d(e²ν) for every measurable f.
  Representation choices: E = (0, 1] as ℝ with ν carried by (0, 1]; general Λ > 0, the printed
  Λ = 1 an instance; the isometry as equality of the (possibly infinite) L² norms for every
  measurable f, which is what "isometry" prints (surjectivity is not printed). Witness:
  `sec8_infmark_Lambda_hypotheses` (0 < 1), adequate since Λ > 0 is the only hypothesis. Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_measure ed839d34f480cba115afe80e79db79c7 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 -->

* `APosteriori.PaperSpec.sec8_infmark_offprofile` (`B:ssec:infmark`). Reading at `8d96ee2b`.
  B:ssec:infmark (body.tex 1159–1165): discarding the sub-η marks charges mark-shape errors at the
  truncated Gram ΛI − Σ(η) only, so scoring the full-measure Dπ against its Eπ inflates the
  off-profile ratio over matched scoring by exactly Λ/(Λ − Σ(η)₂₂) = 1 + O(η). The proposition
  states, for any measure P, Λ > 0, 0 ≤ η < 1, j, N, τ, coefficients aᵢ, and reals σⱼⱼ, S, Dfull,
  Dtrunc equal to Σ(η)ⱼⱼ, Σᵢ τE aᵢ², Σᵢ τE‖aᵢqⱼ‖²_{L²(ν)} and Σᵢ τE‖aᵢqⱼ‖²_{L²(ν|(η,∞))}:
  Dfull = ΛS, Dtrunc = (Λ − σⱼⱼ)S, Λ − σⱼⱼ > 0, Dfull/x = Λ/(Λ − σⱼⱼ)·(Dtrunc/x) for every real x,
  1 ≤ Λ/(Λ − σⱼⱼ), and Λ/(Λ − σⱼⱼ) ≤ 1 + 4η when η ≤ 1/4. Representation choices: the two energies
  are the jump-energy charges of the integrand-only perturbation aᵢqⱼ under matched and truncated
  scoring (the estimator's common factor 1 + β₁² is left to `sec8_infmark_truncated_scoring`);
  "Σ(η)₂₂" read with 0-based features (q₂ is off-profile), the clause covering every j; "1 + O(η)"
  as the explicit bound 1 + 4η for η ≤ 1/4 (the factor 1.107 at the η = 0.05 of §7.1.6 is within
  it). The conjunct with a free x is Dfull = Λ/(Λ − σⱼⱼ)·Dtrunc divided by x; it does not by itself
  concern Dπ/Eπ, which the sibling clause states. Witness: Λ = 1, η = 10⁻³ ≤ 1/4, and S = 1 > 0
  for a ≡ 1 on one step. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_offprofile ed839d34f480cba18149ce8ff25ae911 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 -->

* `APosteriori.PaperSpec.sec8_infmark_rate` (`B:ssec:infmark`, `B:macros:infmark`). Reading at
  `8d96ee2b`. B:ssec:infmark (body.tex 1138–1143): the marks e > η are simulated explicitly, and at
  η = 10⁻³ their number per unit time per path has mean ∫_η^1 Λe⁻²de = Λ(η⁻¹ − 1) = 999.
  B:macros:infmark (figs/aposteriori_infmark.tex 9–11): `infLambdaVal` = 1, `infEpsVal` = 10⁻³,
  `infRateVal` = 999. The proposition states: for Λ > 0 and 0 < η ≤ 1, ∫_η^1 Λ/e² de = Λ(η⁻¹ − 1),
  ν((η, ∞)) = Λ(η⁻¹ − 1), and every Poisson random measure of intensity dt ⊗ ν has
  E N((s, t] × (η, ∞)) = (t − s)Λ(η⁻¹ − 1) for 0 ≤ s ≤ t; and at Λ = 1, η = 1/1000 the integral,
  Λ(η⁻¹ − 1) and ν((η, ∞)) are 999. Representation choices: "per unit time per path" as the
  expected count over (s, t] divided by t − s; ν on ℝ carried by (0, 1]. Witness:
  `sec8_infmark_rate_hypotheses` (Λ = 1, η = 10⁻³, s = 0, t = 1, a Poisson random measure of
  intensity dt ⊗ ν exists). Verdict: faithful.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_rate ed839d34f480cba1c0f641df8a27a628 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 source=B:macros:infmark@853a2760c854ca31f3c8580525e4032ee095f201e16ffe0b23f0a965fb147f89 -->

* `APosteriori.PaperSpec.sec8_infmark_truncated_scoring` (`B:ssec:infmark`). Reading at `8d96ee2b`.
  B:ssec:infmark (body.tex 1159–1165), as for the previous entry. The proposition states: for
  Λ > 0, 0 ≤ η < 1, T ≥ 0, grid drivers D on ℝ ⊕₂ L²(ν) and Dη on ℝ ⊕₂ L²(ν|(η,∞)) of step T/N
  whose node σ-algebras lie in a filtration (HGridDrivers: isometric up to τ, orthogonal to the
  past), exact discrete solutions Θπ, Θπη of the scalar benchmark over ν and over ν_η with the same
  ā, c̄, Ḡ, β₁, β₂, σ₀ and initial datum ξ₀ (floors h₀, h₀η arbitrary), and candidates Θ, Θη with
  the exact states and martingales and jump integrands Uᵢ + aᵢv, v = Σₖwₖqₖ ∈ V₄: with
  S = Σᵢ τEaᵢ², Dπ(Θ, Θπ) = Λ|w|²S, Eπ(Θ) = (1 + β₁²)Λ|w|²S, Eπ(Θη) = (1 + β₁²)wᵀ(ΛI − Σ(η))w S,
  and for w = eⱼ, Dπ/Eπ(Θη) = Λ/(Λ − Σ(η)ⱼⱼ)·Dπ/Eπ(Θ). Representation choices: truncation-only
  scoring as the same perturbation of the exact solution of the truncated model, scored by the
  estimator over the truncated increments (for an integrand-only perturbation of an exact solution
  Eπ depends only on the perturbation, so the truncated baseline does not matter); abstract grid
  drivers with d = 1; Eπ and Dπ as Definition 3.7 and (1.2) (body.tex 514, 41); Σ(η)₂₂ as the
  j = 2 instance; the "1 + O(η)" half is `sec8_infmark_offprofile`. Witness:
  `sec8_infmark_truncated_scoring_hypotheses` at Λ = 1, η = 10⁻³, T = 1, direction q₂, aᵢ = 1
  (S = 1 > 0), over a Lévy driver and its truncated increments, floors χ_∞/2, initial datum 0; the
  zero datum does not affect the energies. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_truncated_scoring ed839d34f480cba19b9cdb485bc867a0 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 -->

* `APosteriori.PaperSpec.sec8_nig_fields` (`B:ssec:nigmark`). Reading at `8d96ee2b`.
  B:ssec:nigmark (body.tex 1206–1213): on E = {1, …, 4} × (ℝ ∖ {0}), ν = Σⱼ δⱼ ⊗ ν₀ (ν₀ the
  symmetric NIG measure, δ = α), the affine decoupling and pointwise Kunita–Watanabe calculation of
  §6.1.5 apply with the typewise profile χ_NIG(j, e) = aⱼe, a = (1, 0.7, 0.4, 0)/√1.65, and the
  evaluated fields are hᵢ(j, e) = γᵢaⱼe and Uᵢ(j, e) = uᵢaⱼe for deterministic scalars γᵢ, uᵢ. The
  proposition states: for every σ-finite ν₀ on ℝ, marks Fin 4 × ℝ with ν = count ⊗ ν₀, the scalar
  benchmark n = m = 1, G = 1 with β₁, β₂ ≥ 0 and any ā, c̄, Ḡ, σ₀, a floor h₀ ∈ L²(ν) equal ν-a.e.
  to h·aⱼe, and the scalar recursion A: every exact discrete solution has Yₖ = AₖXₖ + pₖ a.s.
  (pₖ ∈ ℝ) at every node and, at every step, a.s. and ν-a.e., hᵢ(j, e) = h/(1 + β₁A_{i+1})·aⱼe
  (the jump part of the forward integrand, i.e. h₀ − β₁Uᵢ read along the solution) and
  Uᵢ(j, e) = A_{i+1}h/(1 + β₁A_{i+1})·aⱼe. Representation choices: the types 1–4 as Fin 4 (the
  fourth type, index 3, has a₄ = 0); ℝ ∖ {0} as ℝ with ν₀ arbitrary (the NIG measure, which does
  not charge 0, an instance); the benchmark's jump coefficient h₀χ_NIG − β₁U, with the printed
  h₀ = 0.5 as h; γᵢ, uᵢ given explicitly, deterministic as printed. Broader than printed (any
  σ-finite ν₀, any coefficients). Witness: `sec8_nig_fields_hypotheses` over count ⊗ NIG(1, 1)
  with h = 1/2 (floor not ν-a.e. zero), ā = c̄ = Ḡ = 1/5, β₁ = β₂ = 1, σ₀ = 1/2 and A > 0, so both
  fields are nonzero. New at this revision; with `sec8_riccati_affine` attached to the claim it
  resolves the rest of audit b5 Finding 2 (the h form was unstated). Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_nig_fields ed839d34f480cba1bfe1dd840c1b194c by=claude-auditor source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_riccati_affine` (`B:sec8:riccati-ref`, `B:ssec:nigmark`). Reading at
  `8d96ee2b`. B:sec8:riccati-ref (body.tex 924–929, with 944): for the monotone linear benchmark of
  §6.1.1 (b = ā G⁺G EX − β₁GᵀY, σ = σ₀ − β₁GᵀZ, h = h₀ − β₁GᵀU, f = β₂GX + c̄ G EX,
  g = GX + Ḡ G EX, one mark, Table 1), the exact discrete solution satisfies Yᵢ = PᵢXᵢ + pᵢ with
  deterministic pᵢ, and substituting the forward step and matching the backward step gives
  P_N = G, Pᵢ = (I + β₁τP_{i+1}Gᵀ)⁻¹(P_{i+1} + β₂τG). B:ssec:nigmark (body.tex 1206–1212): "the
  affine decoupling ... of Section 6.1.5 therefore apply" at the NIG marks
  E = {1, …, 4} × (ℝ ∖ {0}), ν = Σⱼ δⱼ ⊗ ν₀, profile χ_NIG; this clause supplies the affine relation
  there. The proposition states: in the standing setting (ν σ-finite on a countably generated E,
  Lévy driver of intensity dt ν, filtration enlarged by an independent 𝒢₀, τ = T/N > 0), for every
  G ∈ ℝ^{m×n}, all real ā, c̄, Ḡ, all β₁, β₂ ≥ 0, σ₀ ∈ ℝ^{n×d}, h₀ ∈ L²(ν; ℝⁿ), every matrix
  sequence P satisfying exactly the printed recursion and every vector tuple Θ solving the scheme
  and following benchCoeffs, at every node i some deterministic p ∈ ℝᵐ has Yᵢ = PᵢXᵢ + p a.s.
  Representation choices: the exact discrete solution as IsScheme ∧ Follows over
  levyL2GridDriversEnl, with an orthogonal martingale M on each backward coordinate; G⁺G as the
  orthogonal projection onto (ker G)^⊥ (kerPerpProj); EX as the X-mean of Law(Θᵢ) in the interior
  and the barycentre of Law(X_N) at the terminal time; a mark-dependent floor h₀ ∈ L²(ν; ℝⁿ) in
  place of the printed constant; Mathlib's matrix inverse (the matrix is invertible for β₁ ≥ 0, by
  `sec8_riccati_solvable`). Broader than printed in G of every rank, every grid, every mark measure
  and floor, every sign of ā, c̄, Ḡ; the Table 1 benchmark (G = 1, ν = δ, ā = c̄ = Ḡ = 0.2,
  β₁ = β₂ = 1, σ₀ = h₀ = 0.5) and the NIG benchmark (n = m = 1, G = 1, ν = count ⊗ ν₀, floor
  h₀χ_NIG) are instances. Witness: `sec8_riccati_hypotheses` (ν = δ₀, Table 1 coefficients,
  σ₀ = h₀ = 1/2, positive recursion) and `sec8_riccati_nig_hypotheses` (ν = count ⊗ NIG(1, 1),
  h₀ = ½χ_NIG not ν-a.e. zero, ā = c̄ = Ḡ = 1/5, β₁ = β₂ = 1, σ₀ = 1/2, P > 0); neither is
  degenerate in the jump channel. Compared with the earlier reading (rereads.md 1709–1720): the
  proposition is unchanged; it is now also a clause of B:ssec:nigmark with a NIG witness, and the
  §6.1.1 witness has a nonzero jump floor, which resolves audit b5 Finding 2 (affine relation at the
  NIG marks attached to no clause of that claim; only witness degenerate in U). Verdict: faithful
  with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_affine ed839d34f480cba13493cc61aa553723 by=claude-auditor source=B:sec8:riccati-ref@4208d88c01df8a3291bf2ae1ba5df608b90eddd081b761cca3ec901208f17f6a source=B:ssec:nigmark@d0360db1621bcb41ac39e9317f15a0074d89a062e2bf301c90994cf37c56cda6 -->

* `APosteriori.PaperSpec.sec8_riccati_centred` (`B:sec8:riccati-ref`). Reading at `8d96ee2b`.
  B:sec8:riccati-ref (body.tex 929–930): "with pᵢ ≡ 0 for the centred benchmark of Table 1": the
  offset vanishes when the initial datum is centred (Table 1: X₀ ~ N(0, 1); scalar sweeps
  ā = c̄ = Ḡ = 0.2, β₁ = β₂ ∈ {1, 2, 0.3}; rank cases ā = c̄ = Ḡ = 0.15, β₁ = β₂ = 1; the case
  σ₀ = 0), on the grids used, with no mesh condition printed. The proposition states: in the
  standing setting, for every G, all ā, c̄, Ḡ, β₁, β₂ ≥ 0, any σ₀, h₀, every T, N with τ = T/N > 0,
  every square-integrable 𝒢₀-measurable ξ₀ with Eξ₀ = 0, P the printed recursion, and every exact
  discrete solution with X₀ = ξ₀ a.s., Yᵢ = PᵢXᵢ a.s. at every node i (i = N included) and every
  coordinate. Representation choices: as for `sec8_riccati_affine`; "centred benchmark" read as
  Eξ₀ = 0 (Gaussianity not used). Broader than printed (every grid, every G, every nonnegative
  coefficient, every centred L² datum); every Table 1 setting is an instance, all its printed
  coefficients being nonnegative (results-macros.tex 3, 6–8; body.tex 903–905). Witness:
  `sec8_riccati_centred_hypotheses`: ξ ~ N(0, 1) independent of the driver, 𝒢₀ = σ(ξ), Table 1
  coefficients (G = 1, ā = c̄ = Ḡ = 1/5, β₁ = β₂ = 1, σ₀ = h₀ = 1/2), exact solutions started at ξ
  on grids of every fineness; not degenerate. Compared with the earlier reading (rereads.md
  1722–1733: ∃ τ₀ > 0 and the admissible range of Remark D.2): the mesh restriction is gone, so
  audit b4 Finding 1 (NARROWER: no Table 1 grid certified) is resolved. The clause name in
  claims.json still reads "(a centred initial datum, in the mesh regime of Theorem 3.6)", which no
  longer describes the proposition; the scope note is current. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_riccati_centred ed839d34f480cba1bdb80cbb9db287e1 by=claude-auditor source=B:sec8:riccati-ref@4208d88c01df8a3291bf2ae1ba5df608b90eddd081b761cca3ec901208f17f6a -->

* `APosteriori.PaperSpec.sec8_split_condindep` (`B:sec:deepsolver`). Reading at `8d96ee2b`.
  B:sec:deepsolver (body.tex 1244–1247): a fresh scoring batch B is generated with independent
  driving noise and initial samples; every scoring trajectory is propagated, and its residuals
  evaluated, with the frozen pilot statistics; "Conditional on the trained parameters and ϱ^A,
  the scoring trajectories are independent." The proposition: on any probability space, for a
  measurable random element θ : Ω → Θs, measurable scoring noises S_1, …, S_B : Ω → Ξ that are
  mutually independent (`iIndepFun`) with θ independent of the vector (S_r)_r, and a measurable
  Φ : Θs × Ξ → V: for every finite set s of paths and measurable sets A_r,
  E[1{Φ(θ, S_r) ∈ A_r for all r ∈ s} | σ(θ)] = Π_{r∈s} E[1{Φ(θ, S_r) ∈ A_r} | σ(θ)] a.s., that is,
  the Φ(θ, S_r) are conditionally independent given θ. Representation choices: a trajectory (or
  its residual vector) is Φ(θ, S_r), a measurable function of the conditioning variable and of its
  own noise only, which encodes the printed protocol (propagation and residual evaluation with
  the frozen statistics, no statistic of batch B); conditioning "on the trained parameters and
  ϱ^A" is conditioning on σ(θ) at θ := (trained parameters, ϱ^A), the instance the docstring
  names; the freshness of batch B is the hypothesis that θ is independent of the noises. Broader
  only in the generality of θ and Φ. Witness `sec8_split_condindep_hypotheses`:
  N(0, 1) ⊗ N(0, 1)^{⊗2} with θ = ω₁, S_r = ω₂(r), Φ(t, y) = t + y; θ is genuinely random.
  Since the audit (b6 Finding 5) the docstring quotes the printed sentence and names the instance
  θ := (trained parameters, ϱ^A): resolved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_condindep ed839d34f480cba1b6c7aee9aca040e3 by=claude-auditor source=B:sec:deepsolver@02d2270429ec99af933ba5e17b7d66d33432bdcba75f4feeff05482c1b187dda -->

* `APosteriori.PaperSpec.sec8_split_forward` (`B:sec:deepsolver`, `B:sec9:pilot-forward`,
  `B:sec9:heldout-estimator`). Reading at `8d96ee2b`. B:sec:deepsolver (body.tex 1238–1262; this
  clause 1254–1258): every scoring trajectory is propagated with the frozen pilot-law input ϱ^A,
  which also evaluates its residuals (1245–1246); "because the same frozen law is used to
  propagate X̂ and to evaluate the forward coefficients, C_i^X ≡ 0 analytically in every study";
  the imposed initial condition gives r_0^X = 0; hence Eπ^plug = max_{i<N} E|C_i^Y|² + E|r_T^Y|²,
  where Eπ^plug(ϱ) is (3.8) with ϱ_i in every interior coefficient evaluation and ϱ_N in the
  terminal datum (Proposition C.2, appendices.tex 804–811). "Appears numerically only at
  round-off level" is a numerical output, "comprising the cumulative backward defect and terminal
  residual" exposition. B:sec9:pilot-forward (body.tex 1788–1791): "At the frozen pilot law the
  scoring and propagation laws coincide, so C_i^X ≡ 0"; the rest is numerical. B:sec9:heldout-
  estimator (body.tex 1826–1829): for the forward-simulated linear and inventory neural
  candidates (1817–1819) the forward residuals vanish under the frozen pilot law, and Eπ^plug uses
  the terminal residual and the largest mean-square cumulative backward defect (the sentences on
  L and on the own-law Eπ belong to other entries). The proposition: on the grid drivers of the
  enlarged filtration of a Lévy driver (𝒢₀ independent of the driver's filtration), τ = T/N > 0,
  for all coefficients C, law flows ϱ ∈ P₂(H)^N, terminal laws ρ ∈ P₂(ℝⁿ), initial data ξ₀ and
  candidates Θ ∈ S_π (`HVecCand`) with X₀ = ξ₀ a.s. and
  X_{i+1} = X_i + τ b(t_i, Θ_i, ϱ_i) + I_i(σ, h)(t_i, Θ_i, ϱ_i) a.s. for every i < N: Cˣ_i(ϱ) = 0
  a.s. for every i and coordinate, and
  Eπ^plug(ϱ, ρ) = Σ_c E|Y_N − g(X_N, ρ)_c|² + max_{i<N} Σ_c E|Cʸ_i(ϱ)_c|².
  Representation choices: the frozen input is any law flow and terminal law, the pilot
  statistics entering only through them; Θ_i is the full node state (X̂, Ŷ, Ẑ, Û) at which the
  forward coefficients are read; the recursion and Cˣ use the one increment map `D.incr` (the L²
  increment of a square-integrable ℱ_{t_i}-measurable integrand, 0 otherwise), so the vanishing is
  the cancellation the text calls analytic; r_0^X = 0 is carried by the identity (the initial and
  forward terms of Eπ^plug drop out) rather than stated apart; squared norms are coordinate sums.
  Broader than printed (any coefficients, law flow, terminal law and candidate obeying the
  recursion); not narrower. Witness `sec8_split_forward_hypotheses`: an exact discrete solution
  of the scalar linear benchmark (ν = δ₀, σ₀ = 1) satisfies the recursion at its own law flow, so
  the hypotheses hold with ξ₀ := X₀; it shows no frozen law distinct from the own law, which is
  harmless for a universal statement (as b7 observed). Unchanged since the reading at `0f005307`
  except for line numbers. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_forward ed839d34f480cba10488c94785666d5f by=claude-auditor source=B:sec:deepsolver@02d2270429ec99af933ba5e17b7d66d33432bdcba75f4feeff05482c1b187dda source=B:sec9:pilot-forward@381672573d74515ee0ce0a0b7a1e8b08e2fbe5ea700de66b355f5c6e4acca887 source=B:sec9:heldout-estimator@e6678d8c1af75acea37223826abbe27ce34950465f9ba30114e05713856736a4 -->

* `APosteriori.PaperSpec.sec8_split_rollout` (`B:sec:deepsolver`). Reading at `8d96ee2b`.
  B:sec:deepsolver (body.tex 1258–1262): "These solvers learn only (Ŷ, Ẑ, Û); X̂ is generated by
  the forward recursion, and scoring sets M̂ ≡ 0 as in Definition 3.7, so any remaining backward
  variation appears in C_i^Y. The resulting five-component tuple is adapted and square-integrable,
  so the population estimates apply." The solvers are the FBSNN network (t, x) ↦ (Y, Z, U) of tanh
  units and the Picard/LSMC regression on a linear basis in the node-standardised state (Table 3,
  1264–1289; 1357–1378), and conditional on training the fields and ϱ^A are fixed (Remark C.3,
  appendices.tex 848–850). The proposition: on the enlarged Lévy grid drivers, for jointly Borel
  coefficients C (§2.2), a law flow ϱ, learned fields y_k : ℝⁿ → ℝᵐ (k ≤ N) and
  zu_i : ℝⁿ → ℝ^{m×d} ⊕₂ L²(ν; ℝᵐ) (i < N), continuous with ‖y_k(x)‖, ‖zu_i(x)‖ ≤ K(1 + ‖x‖),
  b, σ, h of linear growth K(1 + ‖θ‖) at (t_i, ·, ϱ_i) on the nodes, and ξ₀ square integrable and
  ℱ₀-measurable: there is Θ ∈ S_π (adapted, square integrable, admissible martingale) with
  X₀ = ξ₀, X_{i+1} = X_i + τ b(t_i, Θ_i, ϱ_i) + I_i(σ, h)(t_i, Θ_i, ϱ_i), Y_k = y_k(X_k),
  (Z_i, U_i) = zu_i(X_i) and M ≡ 0, all pointwise. These equations determine the tuple, so the
  existential says that the rollout itself lies in S_π. Representation choices: trained
  parameters and ϱ are fixed data, so the fields are deterministic maps of the state indexed by
  the node; continuity and linear growth stand for the printed architectures (bounded tanh
  networks, affine LSMC fields), where Borel measurability with growth would do; M ≡ 0 is the
  scoring convention (B:sec3:zero-M-scoring); "so the population estimates apply" is read as the
  conclusion Θ ∈ S_π, the candidate class of Theorem 4.1. Narrower than the unqualified sentence
  only by the growth of b, σ, h at the frozen law, which the text does not print and Assumption
  2.3 alone does not give; sec8_split_rollout_c1 derives it from Assumption 2.3 at the nodes and
  Assumption C.1, so the pair covers the sentence. Witness `sec8_split_rollout_hypotheses`: the
  scalar linear benchmark (ν = δ₀, σ₀ = 1) at the frozen law δ₀ with y(x) = x, zu = 0, ξ₀ = 1:
  minimal, not vacuous. Unchanged since `0f005307`. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_rollout ed839d34f480cba1c4f601a60c82fdc0 by=claude-auditor source=B:sec:deepsolver@02d2270429ec99af933ba5e17b7d66d33432bdcba75f4feeff05482c1b187dda -->

* `APosteriori.PaperSpec.sec8_split_rollout_c1` (`B:sec:deepsolver`). Reading at `8d96ee2b`.
  B:sec:deepsolver (body.tex 1258–1262), as for sec8_split_rollout, read under the paper's
  hypotheses: Assumption 2.3 (253–265) at the grid nodes, as Convention 3.1 fixes, and Assumption
  C.1 (appendices.tex 793–802), which the paper imposes for scoring at an estimated law and states
  for every benchmark coefficient. The proposition: as sec8_split_rollout, with the assumed growth
  of b, σ, h at the frozen law replaced by JointBorel, `LipInteriorAt` (the interior bound of
  Assumption 2.3 over diagonal inputs of the enlarged filtration) at every node t_i, i < N, with
  L ≥ 0, and `AssumptionC1 T L_μ C` with L_μ ≥ 0; same conclusion (Θ ∈ S_π with X₀ = ξ₀, the
  recursion at ϱ, Y_k = y_k(X_k), (Z_i, U_i) = zu_i(X_i), M ≡ 0) for every law flow ϱ.
  Representation choices: as for sec8_split_rollout (deterministic fields of linear growth, ϱ
  fixed); only the interior part of Assumption 2.3 at the nodes and C.1 are assumed (Assumption
  2.2 is not needed, the origin values at a fixed node being finite), so the clause is broader in
  hypotheses than the standing assumptions. Witness `sec8_split_rollout_c1_hypotheses`: the scalar
  linear benchmark (ν = δ₀, σ₀ = e₁₁) satisfies JointBorel, `LipInteriorAt` at every time on every
  filtered space with the printed constant, C.1 with L_μ = L, with y(x) = x, zu = 0, ξ₀ = 1: not
  vacuous. Unchanged since `0f005307`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_rollout_c1 ed839d34f480cba1cb928b154df7ac19 by=claude-auditor source=B:sec:deepsolver@02d2270429ec99af933ba5e17b7d66d33432bdcba75f4feeff05482c1b187dda -->

* `APosteriori.PaperSpec.sec9_inftrap_factor` (`B:sec9:inftrap`, `B:macros:inftrap`). Reading at
  `8d96ee2b`. B:sec9:inftrap (body.tex 1606 col 15 to 1607 col 21): "Truncation-only scoring
  inflates it by a factor of [1.11] at η = [0.05]", "it" being the off-profile ratio Dπ/Eπ of the
  cutoff infinite-activity benchmark under covariance-completed drive and full-measure scoring
  (1603–1605). §6.1.5 (1159–1164) gives its population value: discarding the sub-η marks charges
  mark-shape errors at the truncated Gram ΛI − Σ(η) only and inflates the off-profile ratio over
  matched scoring by exactly Λ/(Λ − Σ(η)₂₂), with ν(de) = Λe⁻²de on (0, 1], q_j(e) = eφ_j(e),
  φ₂(e) = √2 cos(2πe), Σ(η) the Gram of the q_j over (0, η]. B:macros:inftrap
  (figs/aposteriori_infmark.tex 15–16): the macros `infTrapEpsVal` = 0.05 and `infTrapFacVal` =
  1.11 (the former also ends the cutoff sweep at 1604, protocol). The proposition: for every
  measure space (Ω, P), Λ > 0, N, τ and a_i : Ω → ℝ, with Dfull = Σ_i τ ∫∫ (a_i q₂)² dν dP and
  Dtrunc the same over e > 0.05: Σ(0.05)₂₂ = Λ(0.05 + sin(4π·0.05)/(4π)); Dfull =
  Λ/(Λ − Σ(0.05)₂₂)·Dtrunc; Λ/(Λ − Σ(0.05)₂₂) = 1/(0.95 − sin(π/5)/(4π)); and
  |1/(0.95 − sin(π/5)/(4π)) − 1.11| < 0.005. Checked: q₂² dν = 2Λcos²(2πe)de, whose integral over
  (0, η] is Λ(η + sin(4πη)/(4π)); the factor is 1/0.90323 = 1.10714. Representation choices: the
  inflation of the ratio is encoded, as in sec8_infmark_offprofile (B:ssec:infmark), by the ratio
  of the full-measure energy Σ τ E‖δU_i‖²_{L²(ν)} (the charge of matched scoring) to the energy
  over (η, 1] (the charge of truncation-only scoring) of the off-profile perturbation
  δU_i = a_i q₂, Dπ being the full energy under both scorings and the factor 1 + β₁² of an
  integrand-only perturbation being common to both charges; that each scoring's Eπ is that
  factor times these energies is stated neither here nor in sec8_infmark_offprofile (see
  Findings); the printed 1.11, reported as a measured inflation, is read as the population factor
  rounded to two decimals; Λ is general (1 printed) and the factor does not depend on it. Witness
  `sec9_inftrap_factor_hypotheses`: Λ = 1 > 0 and one step with a = 1 on a one-point space
  (Σ τ E a² = 1 > 0); the other hypotheses are defining equations for Dfull, Dtrunc and always
  hold. New since the audit, which found this sentence pinned by no claim (b7 Finding 3(a)): the
  sentence and the two macros now carry this clause; resolved. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_inftrap_factor ed839d34f480cba14e49eaff5b96f620 by=claude-auditor source=B:sec9:inftrap@7e77ef00f336d63f51ce45ebb4a600df11b5b9e7c314fbe81bfc6163bb1a993a source=B:macros:inftrap@f9dda23d4aab7bb709692f297d9615d4ccf131fc5964fe2e75de5a00462c70c0 -->

* `APosteriori.PaperSpec.sec9_matched_scaling` (`B:ssec:matched`). Reading at `8d96ee2b`.
  B:ssec:matched (body.tex 1634–1642): on the continuous-mark benchmark (§6.1.4: ν = Λde on
  [0, 1], h(e) = h₀χ(e) − β₁U(e), otherwise the linear benchmark of §6.1.1 under Table 1) one of
  X, Y, Z, U_∥, U_⊥, M is perturbed along a direction scaled by ε; "For the Monte Carlo estimates
  D̂π, Êπ, the scaling ε = (d/D̂π(1))^{1/2} gives the common target d ∈ {10⁻⁴, 10⁻³, 10⁻²}.
  Calibration and scoring share paths and the control-variate law convention. Both quantities
  scale quadratically, so their ratio is unchanged across targets to round-off." The
  control-variate convention (976–981; Remark C.3, appendices.tex 866–868) reads the mean-field
  coefficients at the exact mean of the unperturbed benchmark plus the sampled change in mean the
  candidate produces. The proposition: for any ν, P paths, N ≥ 1, T, G ∈ ℝ^{m×n}, ā, c̄, Ḡ, β₁,
  β₂, σ₀, h₀ ∈ L²(ν; ℝⁿ), realised increments incr_{p,i} linear on ℝᵈ ⊕₂ L²(ν), per-path initial
  data ξ_{p,0}, means m^π_i ∈ H and m^π_N ∈ ℝⁿ, path values Θπ, Θ¹, Θᵉ (`PathCand`) and ε: if Θπ
  solves the scheme on every path with these increments at the Dirac laws of the m^π (`SolvesAt`)
  and Θᵉ = Θπ + ε(Θ¹ − Θπ) on every path in X, Y, (Z, U) and M, then D̂π(Θᵉ) = ε² D̂π(Θ¹) and
  Êπ(Θᵉ) = ε² Êπ(Θ¹) (`trueError` against Θπ with τ = T/N, `cvEstimate`); for every d ≥ 0 with
  D̂π(Θ¹) > 0, ε = (d/D̂π(Θ¹))^{1/2} gives D̂π(Θᵉ) = d; and for ε ≠ 0, D̂π/Êπ at Θᵉ equals D̂π/Êπ at
  Θ¹. The printed objects are the clause's objects: sampled estimators on shared paths (one
  `incr`, one ξ₀, one Θπ for all candidates), Êπ at the control-variate law input, and
  D̂π(1) = D̂π(Θ¹). Representation choices: the exact tuple enters as path values solving the
  scheme at Dirac laws of its exact means (the benchmark sees the law only through the state mean
  and barycentre, and the exact tuple's sampled residuals vanish, as 1597–1599 report at
  round-off); m^π is a free parameter, only `SolvesAt` being used; the realised increments are
  any linear functionals (the cosine-basis evaluation of §6.1.4 is one); perturbations may move
  every channel (one is printed); G, ν, h₀ are general (the continuous-mark benchmark is G = 1,
  ν = Λde, h₀ := h₀χ); "to round-off" is numerical. Broader in data only. Witness
  `sec9_matched_scaling_hypotheses`: one path, one step, ν = δ₀, zero floors, the zero exact tuple,
  a unit Brownian-integrand shift and ε = 1/2, with ε² ≠ 1 and D̂π(Θ¹) = 1: minimal, and the
  identity is not 0 = 0. Changed since `0f005307`: the population identity at own laws is
  replaced by the sampled identity under the control-variate input, which resolves b7 Finding 1
  (WRONG OBJECT). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_scaling ed839d34f480cba19c8284738812b9eb by=claude-auditor source=B:ssec:matched@220710852cc5b46ad16f11d9914bf828d3911ef6cbe085fd1d8a08bf81250a25 -->

* `APosteriori.PaperSpec.sec9_nig_second_moments` (`B:sec9:second-moments`). Reading at
  `8d96ee2b`. B:sec9:second-moments (body.tex 1610–1613): the compensated-Poisson L²(ν) isometry
  makes the direct jump contributions to Eπ and Dπ depend only on the driver's second moments over
  the feature span; "Both the covariance-completed cutoff increments and the exactly sampled NIG
  increments have the required second moments"; this clause is the NIG half. The sampler
  (§6.1.6, 1170–1214): J = 4 disjoint types, each with the symmetric NIG Lévy measure ν₀ (δ = α),
  ν = Σ_j δ_j ⊗ ν₀, ∫e²ν₀ = δ/α; cell increments NIG(α, 0, 0, δτ) sampled as √V ξ with V
  inverse-Gaussian and ξ standard normal, independent within each pair and across types; the
  feature span is {(j, e) ↦ c_j e}. "Required" means, as for the cutoff counterpart
  sec8_infmark_completion: conditionally on the node σ-algebra, the increment of a node-measurable
  integrand of the span is centred, orthogonal to ΔW_i, and satisfies the isometry. The
  proposition: for α, δ, τ > 0, J, a measurable draw Q = (V_j, ξ_j)_j of law
  ⊗_j IG(mean δτ/α, shape (δτ)²) ⊗ N(0, 1), W ∈ L² measurable, a sub-σ-algebra m with σ(Q)
  independent of m ∨ σ(W), and m-measurable c, c' with E ∫ (c_j e)² d(count ⊗ ν₀) < ∞ (and the
  same for c'): with I(c) = Σ_j c_j √V_j ξ_j, E[I(c) | m] = 0, E[W I(c) | m] = 0 and
  E[I(c) I(c') | m] = τ ∫ (c_j e)(c'_j e) d(count ⊗ ν₀), a.s. Checked: `nigMixDensity` is the IG
  density of mean a/α and shape a², a = δτ, so E V_j = δτ/α = τ ∫e²ν₀. Representation choices: one
  cell, m standing for the node σ-algebra and W for the cell's Brownian increment; the
  independence of the fresh draw from the past and from ΔW is a hypothesis (the construction by
  fresh draws gives it, the text does not print it, as the scope note says); δ general (δ = α
  printed); K₁ through its integral representation (`nigK1`). Witness
  `sec9_nig_second_moments_hypotheses`: α = δ = τ = 1, J = 4, on a product space with W and an
  independent past generating m ≠ ⊥: non-degenerate. Changed since `0f005307` (unconditional
  moments, deterministic coefficients, no Brownian cross moment): now conditional, with
  node-measurable coefficients and orthogonality to ΔW, which resolves b7 Finding 2 (NARROWER).
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_nig_second_moments ed839d34f480cba184c12b2eb46d998a by=claude-auditor source=B:sec9:second-moments@11e8bf5a8cb94bb2fa68d4aa678235eaf33ca3d0ecf91277ea4fce7d62113c7e -->

* `APosteriori.PaperSpec.tab_certcard_rank_geometry` (`B:ssec:rank`,
  `B:subsec:benchmark-protocol`, `B:rem:direct-benchmark-mono`, `B:macros:apocert`). Reading at
  `8d96ee2b`. B:subsec:benchmark-protocol (body.tex 903–905, 915, 919–922): the vector rank cases
  use ā = c̄ = Ḡ = 0.15 and β₁ = β₂ = 1; setting (iii) is the three rank regimes m < n, m = n,
  m > n; each satisfies Assumption 2.5 through the 2×2 matrix of Remark D.1, positive definite "in
  each case at its own c_G", with α = 1. B:rem:direct-benchmark-mono (appendices.tex): the
  determinant condition "holds for every reported setting" (1021); "Every reported setting has
  β₂ > 0 and Ḡ > 0" (1039); "Each vector rank case is checked with its own c_G = s_min(G)⁻²"
  (1055). B:ssec:rank (body.tex 1486–1488): the family is evaluated in the three admissible rank
  regimes of Assumption 2.5, (n, m) = (2, 1), (2, 2), (1, 2); the rest of the passage is other
  clauses' or numerical output. B:macros:apocert (results-macros.tex 6): β = 1. The proposition,
  closed: for G_wide = (1, 1/2) ∈ ℝ^{1×2}, G_square = ((1, 3/10), (1/5, 1)) ∈ ℝ^{2×2} and
  G_tall = (1, 1/2)ᵀ ∈ ℝ^{2×1}, the ranks are 1, 2, 1 (full), (3/20)²·c_G/4 < (1 + 3/20)·1 holds
  for each with c_G = s_min(G)⁻² from the smaller Gram matrix (c_G = 0.8, ≈ 1.772, 0.8), and
  0 < 1 and 0 < 3/20. Representation choices: the shapes are Matrix (Fin m) (Fin n), matching
  (n, m) = (2, 1), (2, 2), (1, 2); exact rationals; β₁ = 1, β₂ + c̄ = 1 + 3/20 substituted;
  "β₂ > 0 and Ḡ > 0" are the literals 0 < 1 and 0 < 3/20, tied to no parameter; Assumption 2.5 for
  these settings is not stated: it follows by instantiating `rem_joint_admiss` at these G with
  ā = c̄ = Ḡ = 3/20, β₁ = β₂ = 1, whose hypotheses are all among the conjuncts, as the scope notes
  say. What rests on unprinted data: the three matrices. The manuscript prints only the shapes and
  the couplings; the determinant condition at these couplings holds iff c_G < 4·1.15/0.0225 ≈
  204.4 (s_min(G) > ≈ 0.07), so the printed "holds in each case at its own c_G" is true or false
  according to G, and the text does not fix G. The entries come from the authors' reproduction
  guide, which the scope notes quote and which is not vendored: I checked the Lean against that
  quotation (it agrees) and the arithmetic (it holds), not against any printed matrix. Against the
  printed text the proposition is one admissible instantiation, not a reading. No hypotheses, no
  witness. The docstring matches the term but does not name the matrices; the module docstring
  (AppDCertificates.lean 15–16) gives their source as "the `case_arrays` definition of the paper's
  benchmark code", where the three scope notes cite `make_case` (vector.py 21–29) and
  docs/reproduction.md 136–142. Changed since the reading at `0f005307`: the conjuncts 0 < 1 (β₂)
  and 0 < 3/20 (Ḡ) were added for line 1039; the scope notes now record the unprinted provenance;
  lines moved. Verdict: faithful with representation choices to the unprinted matrices; NOT
  DETERMINED BY THE PRINTED TEXT (see Findings).
  <!-- spec-review: APosteriori.PaperSpec.tab_certcard_rank_geometry ed839d34f480cba1f821d495c5d2f2f7 by=claude-auditor source=B:rem:direct-benchmark-mono@9d935ef40eb67bd67acad4ddb7afcac01939479447b119b0ba1b04daa56de1e0 source=B:subsec:benchmark-protocol@bcd76bfdc805dd69d77fc434aa7711d0b10fe988a9d3cf5ee479edfdcc625865 source=B:ssec:rank@eba6d5cf5e560b07faacead1b0424a9725b2c0e43f36f05a1766189f7e0f22f0 source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 -->

* `APosteriori.PaperSpec.thm_cont` (`B:abstract`, `B:thm:cont`; also `B:intro:opening`,
  `B:intro:contributions`, `B:fig:regimes`). Reading at `8d96ee2b`. B:thm:cont (body.tex
  828–837): under Assumptions 2.2–2.5 and 5.4 there are 0 < c ≤ C < ∞ and τ₀ > 0 with
  (c Eπ − C(ω(τ)² + Reg(τ)))₊ ≤ Dc ≤ C(Eπ + ω(τ)² + Reg(τ)) for 0 < τ < τ₀, the constants depending
  on those of Theorem 4.1 and on the solution's L²-moment bound, Dc (Definition 5.1) taken against
  the comparator of 709–712; the rate sentence (838–844) is `rem_cont_rate`. B:abstract (master
  30–31): the estimate "extends to continuous time up to a discretisation remainder that vanishes
  with the mesh"; B:intro:contributions (113–114) the same; B:intro:opening (4–6) the estimates in
  general; B:fig:regimes (1569–1570): the lower bound is vacuous when Eπ = 0. The proposition: τ₀
  of the structural data, c and K of these and `freezeMoment`, fixed first; on the enlarged basis,
  n, m ≥ 1, T > 0, joint Borel measurability, Assumptions 2.2–2.5, `CoeffTimeRegular`, every
  continuous solution in 𝒮: τ₀ > 0, 0 < c ≤ K < ∞, ω(T/N)² + Reg(T/N) → 0, and on every grid with
  T/N < τ₀, for every Θ ∈ 𝒮_π, c Eπ − K(ω² + Reg) ≤ Dc ≤ K(Eπ + ω² + Reg) in [0, ∞] (truncated
  subtraction for (·)₊). Representation choices: τ = T/N; ω, Reg and Dc in [0, ∞]; "the L²-moment
  bound" as `freezeMoment`; τ₀ independent of the moment; every solution in 𝒮 (equivalent by
  uniqueness); no Convention 3.1 (Remark 3.2 supplies it under 5.4); the vanishing conjunct is the
  abstract's "vanishes with the mesh" (Assumption 5.4 with Lemma 5.3). B:fig:regimes: c·0 − KR = 0
  in [0, ∞], as printed. Against B:abstract and B:intro:contributions: the clause assumes
  Assumption 5.4, which neither sentence names; both notes record it, with a manuscript issue
  (audit b1 finding 5, recorded). The B:abstract note also records the countably generated mark
  space (b1 finding 7, recorded), but not that the clause, like Theorem 5.6, assumes Assumptions
  2.2–2.4 (integrability at the origin, Lipschitz, full rank of G), which the abstract leaves to the
  theorem; B:intro:opening's note records no hypothesis and not the 𝒮_π reading of "numerical
  approximations" (Findings 2, 3). Witness: `sec6_hypotheses`, the benchmark with Assumption 5.4
  and a solution in 𝒮, non-degenerate; its docstring now names Assumption 5.4 (audit b6 finding 7,
  resolved). Unchanged since `0f005307`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_cont ed839d34f480cba1bc0b6f5034ece1ba by=claude-auditor source=B:thm:cont@9936ee13fb2ba2a55f44f4439c09368b9443cd0ee72a78ce44e3e757b3b0b2b5 source=B:abstract@781a90f0fef4d1e4abdcb146a60bae57dc14a9ed07565c825ce0c541c82c60be source=B:intro:opening@c386c9738dfc27f101dd6f8196fee34d2ed6691e9d9e49aa4e066756e201ec59 source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce source=B:fig:regimes@d0848edb3a368272e0168556ce571548ca31fe522ab74e9f1ffe3b9252dc6d44 -->

* `APosteriori.PaperSpec.thm_discrete` (`B:abstract`, `B:sec9:candlaw-gap`; also
  `B:thm:discrete`, `B:intro:opening`, `B:intro:equiv`, `B:eq:intro-equiv`,
  `B:intro:contributions`). Reading at `8d96ee2b`. B:abstract (master 19–27): a two-sided estimate
  for fully coupled MV-FBSDEJs under full-tuple law dependence (coefficients depending on the law
  of (X, Y, Z, U), σ-finite intensity), for a square-integrable adapted grid approximation with an
  admissible orthogonal-martingale component (22–24); "Under a monotonicity condition and on
  sufficiently fine grids", c Eπ ≤ Dπ ≤ C Eπ against the exact Euler solution. B:sec9:candlaw-gap
  (body.tex 1780–1783, to column 40): "Theorem 4.1 is stated at the candidate's own law".
  B:thm:discrete (body.tex 536–563): with the representatives of Convention 3.1, under Assumptions
  2.2–2.5, c Eπ ≤ Dπ ≤ C Eπ for 0 < τ < τ₀, c := C_eff⁻¹, with the constants from (i)–(ii). The
  proposition: C_eff(L, T), K with 0 < C_eff ≤ K(1 + T)²(1 + L)² for L, T ≥ 0, and τ₀, C functions
  of (L, T, ‖G‖, c_G, α, β₁, β₂, rank case), fixed before the basis, the dimensions and the mark
  space; on the enlarged basis (σ-finite ν on a countably generated E), n, m ≥ 1, T > 0, joint
  Borel measurability, Assumptions 2.2–2.5 (rank G = min(m, n)): τ₀ > 0 and, for every N with
  Convention31 and T/N < τ₀, every exact solution Θπ with X₀ = ξ₀ and every Θ ∈ 𝒮_π,
  C_eff⁻¹Eπ ≤ Dπ ≤ C Eπ, where Eπ reads b, (σ, h), f at (tᵢ, Θ̂ᵢ, Law Θ̂ᵢ), Θ̂ᵢ the full node tuple,
  and g at (X̂_N, Law X̂_N). Representation choices: "the constants from (i)–(ii)" as constants of
  the printed kind quantified here (the universal reading is the composition of `thm_eff` and
  `thm_rel`); Convention 3.1 with the constants of the assumptions; the exact solution presupposed,
  not asserted (the B:thm:discrete note records this and the route through `app_wp_tau_wp`: audit
  b2 finding 1, resolved by disclosure). B:sec9:candlaw-gap: Eπ is the own-law functional, as
  printed. Against B:abstract: the note says the clauses carry "three hypotheses that the abstract
  leaves to the theorems" (Assumption 5.4, which `thm_discrete` does not carry; the countably
  generated mark space; Convention 3.1), but `thm_discrete` also carries Assumptions 2.2, 2.3 and
  2.4 (integrability at the origin, Lipschitz, full rank of G), which the abstract does not name
  ("Under a monotonicity condition"); the notes of B:intro:equiv and B:eq:intro-equiv ("under the
  monotonicity assumption of Section 2") likewise record only Convention 3.1. B:intro:opening's
  note records no hypothesis and not the 𝒮_π reading of "numerical approximations", which the
  B:abstract note gives (audit b1 finding 6 resolved for the abstract only) (Findings 2, 3).
  Witness: `sec4_hypotheses`, non-degenerate. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_discrete ed839d34f480cba104a4aad1f4e3d993 by=claude-auditor source=B:thm:discrete@b12cd0dad26f0bbd9f1721c8cebd272d9803ce62c28eb0ab6994be7ca6e05f7a source=B:abstract@781a90f0fef4d1e4abdcb146a60bae57dc14a9ed07565c825ce0c541c82c60be source=B:intro:opening@c386c9738dfc27f101dd6f8196fee34d2ed6691e9d9e49aa4e066756e201ec59 source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce source=B:eq:intro-equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:sec9:candlaw-gap@ab699ebecd430e3a51c4eca995b2368db8cbf1c30f7ee2691078673619ddc31f -->

* `APosteriori.PaperSpec.thm_eff` (`B:abstract`; also `B:thm:discrete`, `B:intro:equiv`,
  `B:intro:contributions`). Reading at `8d96ee2b`. B:abstract (master 28–29): "Efficiency requires
  neither monotonicity nor a mesh restriction". B:thm:discrete (body.tex 537–547, item (i)): with
  the representatives of Convention 3.1 and under Assumption 2.3, whenever the scheme has a
  solution Θπ, Eπ ≤ C_eff Dπ on any grid, C_eff ≲ (1 + T)²(1 + L)² depending only on L and T.
  B:intro:equiv (61): "its efficiency half holds on arbitrary grids"; B:intro:contributions (110):
  "Its efficiency bound requires only Lipschitz continuity". The proposition: C_eff(L, T) and K with
  C_eff ≤ K(1 + T)²(1 + L)² for L, T ≥ 0, fixed first; on the enlarged basis, any n, m, d and
  N ≥ 1 with T/N > 0, joint Borel measurability, Assumption 2.3 with L and `LipInteriorAt` with L
  at every node i < N: for every exact solution Θπ with X₀ = ξ₀ and every Θ ∈ 𝒮_π,
  Eπ(Θ) ≤ C_eff(L, T) Dπ(Θ, Θπ). No Assumption 2.2, G, Assumption 2.5 or mesh condition.
  Representation choices: ≲ as an absolute K; Convention 3.1 as its Lipschitz half, the only one
  item (i) uses; "whenever a solution exists" as every exact solution. Against B:abstract: no
  monotonicity and no mesh restriction, as printed; the clause still needs the Lipschitz bounds
  (dt-a.e. and at the nodes) and an exact solution on the grid, which the abstract leaves to
  Theorem 4.1(i); the B:abstract note names the node representatives but not these (the
  B:intro:contributions note does) (Findings 2). Witness: `sec4_hypotheses`, a non-degenerate
  model with an exact solution. Audit b1 finding 1 (Convention 3.1 unnamed in the prose) is now
  recorded in the notes of B:abstract, B:intro:equiv and B:intro:contributions; b1 finding 2
  (dangling `corrects`) is resolved: no clause of claims.json carries `corrects`. Unchanged since
  `0f005307`. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-auditor source=B:thm:discrete@b12cd0dad26f0bbd9f1721c8cebd272d9803ce62c28eb0ab6994be7ca6e05f7a source=B:abstract@781a90f0fef4d1e4abdcb146a60bae57dc14a9ed07565c825ce0c541c82c60be source=B:intro:equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 source=B:intro:contributions@9a66315b32cb396ed744ab9e7e8ebfd11344bd5fbc65167d33faf25c230670ce -->

* `APosteriori.PaperSpec.app_wp_scalar_fixed` (`B:app:wp`, new). Reading at `8d96ee2b`. B:app:wp
  (appendices.tex 446–448): for β₁ > 0, under the condition, the map leaves [0, K_P] invariant,
  "the map lying below the identity above its fixed point √(β₂/β₁) ≤ K_P". The proposition: for
  β₁ > 0, β₂ ≥ 0, σ ≥ 0 and τ > 0, (i) φ(√(β₂/β₁)) = √(β₂/β₁); (ii) φ(x) ≤ x for every real
  x ≥ √(β₂/β₁); (iii) if σ > 0, then for x ≥ 0, φ(x) = x ⇔ x = √(β₂/β₁). Representation choices:
  "lying below the identity above" is read as ≤ on the closed ray [√(β₂/β₁), ∞). With (iii) this
  gives the strict reading too: for σ > 0 and x > √(β₂/β₁), φ(x) < x. "Its fixed point"
  presupposes uniqueness. That needs σ_k > 0, since at σ_k = 0 φ is the identity, and (iii)
  states it for σ > 0; (i) and (ii) still hold at σ = 0. The clause is unconditional where the
  sentence sits under "that condition", so it is stronger. Not stated: "√(β₂/β₁) ≤ K_P". This is
  immediate from K_P = max{‖G‖, √(β₂/β₁)} and needs no clause (Findings 3). The arithmetic
  checks: φ(x) = x ⇔ τσ(β₂ − β₁x²) = 0, and φ(x) ≤ x ⇔ τσ(β₂ − β₁x²) ≤ 0 on x ≥ 0. Witness
  `app_wp_scalar_fixed_hypotheses`: β₁ = β₂ = σ = 1, τ = 1/10. It is not degenerate and has σ > 0,
  so it exercises (iii). The docstring matches the term. New at this round: round-1 reading r1
  Finding 1, scope review F2 and the open sub-point of audit b3 Finding 1 asked for this
  statement. Resolved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_fixed ed839d34f480cba114e2c75d9aba0f19 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_scalar_map` (`B:app:wp`, now the correction of
  `app_wp_scalar_map_strict_printed`). Reading at `8d96ee2b`. In round 1 this clause was read as
  an original; it is read here as a correction. B:app:wp (appendices.tex 444–448): the sentence
  above, then "For β₁ > 0, under that condition it also leaves [0, K_P] invariant", with
  K_P = max{‖G‖, √(β₂/β₁)} for β₁ > 0 (440–442). The proposition: for β₁, β₂, σ ≥ 0 and τ > 0,
  (i) φ is `MonotoneOn` `Set.Ici 0` ⇔ β₁β₂τ²σ² ≤ 1; and (ii) for every K ≥ 0 with
  β₁β₂τ²σ² ≤ 1 and β₂ ≤ β₁K², φ maps [0, K] into [0, K]. Is it the paper's intent at the printed
  strength? Yes. The iff keeps the printed condition "≤ 1" and reads "increasing" as
  non-decreasing, the only reading under which "≤ 1" is right, and the one the invariance argument
  needs: φ(x) ≤ φ(K) ≤ K. The alternative correction (strict, with "< 1") would be weaker than the
  printed condition and unused by the argument. The invariance is stronger than printed. It
  holds for every K ≥ 0 with β₂ ≤ β₁K², and the printed instance is K = K_P with β₁ > 0, since
  K_P ≥ √(β₂/β₁) gives β₂ ≤ β₁K_P². This is a one-line instantiation the reader has to make: K_P
  and G appear only in the docstring. At β₁ = 0 the hypothesis forces β₂ = 0 (φ the identity), so
  nothing is claimed at β₁ = 0 < β₂, where the passage claims no invariance either. Beyond the
  printed text it assumes nothing: β₁, β₂ ≥ 0, σ ≥ 0 and τ > 0 are the setting's, and the printed
  mesh condition implies β₁β₂τ²σ_k² ≤ 1. Representation choices: "leaves invariant" as
  `Set.MapsTo`; τ, σ and K general. Witness `app_wp_scalar_map_hypotheses`: β₁ = β₂ = σ = 1,
  τ = 1/10, K = 1 (product 1/100, β₂ ≤ β₁·1²). This is not degenerate (σ > 0, the condition
  strict, K at the fixed point and equal to K_P for ‖G‖ = 1). The docstring matches the term. The
  `corrects` field names the refuted clause exactly. Changed: the term is unchanged; its role is
  now that of a correction. Round-1 finding resolved: the wording note on "increasing" is
  superseded by the refuted/corrected pair, and its sub-point (the fixed-point sentence stated by
  no clause) is now `app_wp_scalar_fixed`. Audit b3 Finding 1 is resolved: no dangling
  `corrects`, the reading is recorded, and the fixed point is stated. Verdict: faithful with
  representation choices (a correction at the printed strength, stronger in K).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_map ed839d34f480cba1a02f4417108ce698 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.app_wp_scalar_map_strict_printed` (`B:app:wp`, refuted clause). Reading
  at `8d96ee2b`. B:app:wp (appendices.tex 444–446): "The scalar iteration
  x ↦ (x + β₂τσ_k)/(1 + β₁τσ_k x) is increasing on [0, ∞) precisely when β₁β₂τ²σ_k² ≤ 1". The
  sentence covers every singular value σ_k ≥ 0 of G (413–426), τ = T/N, and the constants of
  Assumption 2.5 (β₁, β₂ ≥ 0, α + β₁ > 0, β₁ + β₂ > 0, rank provisos). It carries no mesh
  condition; the condition τ‖G‖√(β₁β₂) ≤ 1 of 437–438, equality included, belongs to the bound.
  The proposition: for all real β₁, β₂ ≥ 0, σ ≥ 0 and τ > 0, φ(x) = (x + β₂τσ)/(1 + β₁τσx) is
  `StrictMonoOn` on `Set.Ici 0` ⇔ β₁β₂τ²σ² ≤ 1. Representation choices: "increasing" read as
  strictly increasing. σ_k and τ are free reals: every σ ≥ 0 is the singular value of G = (σ)
  with n = m = 1, and every τ > 0 is T/N with N = 1. β₁ and β₂ range over all nonnegative reals,
  a superset of Assumption 2.5's constants. Strength: at every extra instance (β₁ + β₂ = 0, say)
  the iff is true, because φ is then the identity or strictly increasing and the product is 0.
  So the proposition fails exactly where the sentence, read strictly, fails, and in effect it is
  no stronger than the sentence. Fairness: φ'(x) = (1 − β₁β₂τ²σ²)/(1 + β₁τσx)². φ is strictly
  increasing when the product is < 1 and strictly decreasing when it is > 1. At = 1 (which forces
  β₁, β₂, σ > 0) φ is the constant √(β₂/β₁). The printed "precisely when ≤ 1" is therefore true
  for "non-decreasing" and false for "strictly increasing", and only at that one boundary. The
  strict reading is the literal one. It also matches the paper's vocabulary: "nondecreasing"
  (appendices.tex 954) is the only other monotonicity word in the manuscript, and it is used for
  the weak notion. So it is a fair reading, not a strawman. It is not the only reading, and the
  scope note says so. Refutation `not_app_wp_scalar_map_strict_printed`
  (Acceptance/AppARiccati.lean 68–73): at β₁ = β₂ = σ = τ = 1 it takes the ⇐ direction (1 ≤ 1),
  applies it to 0 < 1 and gets φ(0) = 1 < 1 = φ(1), which is absurd. That refutes exactly this
  proposition. The instance is admitted by the printed setting: n = m = 1, G = (1) (σ₁ = ‖G‖ = 1,
  c_G = 1), β₁ = β₂ = 1 with any α ≥ 0 (square case, Assumption 2.5's constants hold), T = N = 1.
  It even meets the printed mesh condition τ‖G‖√(β₁β₂) ≤ 1, with equality. The defect is one of
  wording. The continuation argument works below τ_wp ≤ 1/(‖G‖√(β₁β₂)), where the product is
  < 1 for every σ_k, and the invariance step uses only monotonicity. Witness: none (refuted
  clause). The docstring quotes 445–446 exactly and matches the term. Changed: the clause is new.
  In round 1 the strict reading was recorded only as a wording note on `app_wp_scalar_map`. Scope
  review F2 and audit b3 Finding 1 ("Also unrecorded: the 'increasing' ↔ MonotoneOn reading")
  asked for it to be recorded or refuted. Resolved: it is refuted beside the corrected reading,
  and ACCEPTANCE.md now reports B:app:wp as "refuted as printed; corrected statement proved",
  which is right for the strict reading named in the clause. Verdict: faithful (a fair reading of
  the printed sentence; the refutation is sound at an instance the printed setting admits).
  <!-- spec-review: APosteriori.PaperSpec.app_wp_scalar_map_strict_printed ed839d34f480cba1ff178376178b1f83 by=claude-auditor source=B:app:wp@6c7b0e4b81499aa198a83fc51feda1aac3a637abcaafbcc8d1c6b7661ddb7f69 -->

* `APosteriori.PaperSpec.prop_pert` (`B:abstract` only; newly attached). Reading at `8d96ee2b`.
  B:abstract (aposteriori_master.tex 29–30): "while reliability follows from a discrete stability
  estimate for coefficient perturbations". It sits in a setting of full-tuple law dependence and
  σ-finite intensity (20–22), "Under a monotonicity condition and on sufficiently fine grids"
  (25). The sentence asserts that such an estimate exists, and that reliability is derived from
  it. The proposition is Proposition 3.5. Functions τ_s and C_s of
  (L, T, ‖G‖, c_G, α, β₁, β₂, rank case) are fixed before the model. The hypotheses are the
  enlarged basis (σ-finite ν, countably generated E), n, m ≥ 1, T > 0, joint Borel measurability,
  Assumptions 2.2–2.5 (rank G = min(m, n)), Convention 3.1 on the grid and T/N < τ_s. The
  conclusion: τ_s > 0, and for the exact solution Θπ with X₀ = ξ₀, all perturbation data
  (χ, (γ, η), φ, ζ) and every Θ' ∈ 𝒮_π solving the perturbed scheme along its own laws,
  ‖Θπ − Θ'‖²_{𝒮_π} ≤ C_s(E|δX₀|² + E|ζ|² + 𝒫). Against the abstract: "discrete stability
  estimate" is the 𝒮_π bound; "for coefficient perturbations" is the additive defects of b, σ,
  h, f and g (and of the initial datum); the full-tuple law dependence and σ-finite ν are the
  `Coeffs` and `SigmaFinite ν` of the clause. The hypotheses the abstract leaves to the
  proposition are the countably generated mark space, Convention 3.1, Assumptions 2.2–2.4,
  n, m ≥ 1 and T > 0. The B:abstract scope note records the first two and Assumptions 2.2–2.4,
  and says 'Under a monotonicity condition' names Assumption 2.5 only. "Reliability follows from"
  is a statement about the proof (Theorem 4.1(ii) through Proposition 3.5, body.tex 690–704). It
  is exposition, and the note files it so. Representation choices: as read in round 1 (r2), with
  (γᵢ, ηᵢ) per forward coordinate as one element of ℝᵈ ⊕₂ L²(ν), and δ as the symmetric `Dpi`.
  Witness `sec4_hypotheses`: the benchmark at the reported parameters, with N ≥ N₀ arbitrary
  (so T/N < τ_s on fine grids). The model is not degenerate, but the perturbation is: Θ' = Θπ
  with zero data, where (3.5) reads 0 ≤ 0. This is audit b2 Finding 3, disclosed in the
  B:prop:pert note and unchanged. Changed: the clause is newly attached to B:abstract. Scope
  review F5(a) ("also asserts the estimate") is resolved. The clause name at B:abstract is
  "main", copied from B:prop:pert, which does not say what it holds there (Findings 5). Verdict:
  faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.prop_pert ed839d34f480cba14c3c357584d16cb7 by=claude-auditor source=B:abstract@781a90f0fef4d1e4abdcb146a60bae57dc14a9ed07565c825ce0c541c82c60be -->

* `APosteriori.PaperSpec.rem_exact_effectivity_completed` (`B:rem:exact-effectivity`). Reading at
  `8d96ee2b`. B:rem:exact-effectivity (body.tex 950–965): on the scalar state-law affine benchmark
  (m = n = d = 1, G = 1), perturbing only Z and U by square-integrable ℱ_{tᵢ}-measurable
  integrands with X, Y, M unchanged, Dπ = A and Eπ = (1 + β₁²)A, A = ΣᵢτE(|Ẑᵢ − Zᵢ|² +
  ‖Ûᵢ − Uᵢ‖²_{L²(ν)}); line 961 extends it to a mark-dependent profile; lines 962–963: "For
  covariance-completed increments it applies within the feature span on which the increment
  isometries hold", the isometries being those of §6.1.5 (conditional centring, orthogonality to
  ΔWᵢ, the full-measure compensated-Poisson isometry, 1149–1151). The proposition
  (PaperSpec/Sec8Completed.lean 58–70): for any probability space, any mark space and measure ν,
  any subspace V ⊆ L²(ν) with the L²(ν) norm, N ≥ 1, grid drivers on ℝ ⊕₂ V (increments defined on
  the square-integrable node-measurable ℝ ⊕₂ V-valued integrands, isometric up to τ, orthogonal to
  the past, measurable at the next node), any ā, c̄, Ḡ, β₁, β₂, σ₀, h₀ ∈ V, ξ₀, an exact solution Θπ
  (IsScheme, FollowsScalarBench, X₀ = ξ₀ a.s.) and a candidate Θ with the states and martingale of
  Θπ and any adapted square-integrable integrands in ℝ ⊕₂ V: Dπ(Θ, Θπ) = ΣᵢτE‖Ẑᵢ − Ẑπᵢ‖² and
  scalarBenchEpi = (1 + β₁²) times it, the norm of ℝ ⊕₂ V being |δz|² + ‖δu‖²_{L²(ν)}.
  Representation choices: the completed increments enter only through their isometries on V (the
  driver family on ℝ ⊕₂ V), unconditional and polarised, which the conditional properties of
  §6.1.5 imply (with E[ΔWᵢ² | ℱ_{tᵢ}] = τ); the exact solution and its martingale are those of the
  scheme over these drivers (U ∈ V; M orthogonal to the V-increments); the benchmark and Eπ written
  out for ℝ ⊕₂ V (FollowsScalarBench, scalarBenchEpi, equal to Follows (benchCoeffs …) and
  HVecCand.Epi (benchCoeffs …) at V = L²(ν) by HVecTuple.follows_benchCoeffs_one_iff and
  HVecCand.Epi_benchCoeffs_one); no sign or Riccati hypothesis (the identity is algebraic: broader).
  Broader than printed in V (any subspace, not only V_J), in the drivers and in the parameters; the
  printed case is V = V_J with the completed increments. That those increments form such a driver
  family is presupposed by the sentence ("on which the increment isometries hold"); its one-cell
  conditional form is sec8_infmark_completion, and the assembly into a driver family on ℝ ⊕₂ V_J
  (continuous linear extension to all node-measurable V_J-valued integrands, all cells, the node
  σ-algebras) is stated by no clause; the scope note concedes it. Witness
  `rem_exact_effectivity_completed_hypotheses`: a Lévy driver of intensity ν_∞ (Λ = 1) restricted
  to ℝ ⊕₂ V₄, N = 1, τ = 1, the zero tuple solving the benchmark with ā = 0, c̄ = Ḡ = 1/5,
  β₁ = β₂ = 1, σ₀ = 0, h₀ = 0, ξ₀ = 0, and a candidate shifted by q₀ with A = 1 > 0. The hypotheses
  hold together with a nonzero perturbation, but the drivers are isometric on all of L²(ν_∞) (the
  "isometries only on V" case is not exercised) and the benchmark is the zero one. Earlier finding
  (audit b4 Finding 3, scope review F1: rem_exact_effectivity_driver needs drivers on all of
  ℝ ⊕₂ L²(ν), so the printed application cannot be derived): resolved by the second remedy that
  finding named (increments on a subspace V ∋ h₀, perturbations in V); the first (a proof that the
  completed increments are such drivers) is not provided. Verdict: faithful with representation
  choices.
  <!-- spec-review: APosteriori.PaperSpec.rem_exact_effectivity_completed ed839d34f480cba11e03682544496045 by=claude-auditor source=B:rem:exact-effectivity@d02b39a21543af716db8f934daece687a9cc5951e4add9ff310afce2884b77da -->

* `APosteriori.PaperSpec.sec6_continuous_wellposed` (`B:sec:contres`; docstring rewritten). Reading
  at `8d96ee2b`. B:sec:contres (body.tex 709–712): "Under Assumptions 2.2–2.5 the continuous
  system (1.1) admits a unique solution Θ ∈ 𝒮 [CWP, Theorems 3.3 and 3.5]. The continuous-time
  error below is measured against this solution." The basis of §2.1 (126–136) carries "a
  d-dimensional Brownian motion" and prints no range for d. Body.tex 445–446 ("For d ≥ 1, ΔMᵢ = …
  is a nonzero admissible increment") treats d = 0 as in range. The companion paper prints
  "dimensions n, m, d ≥ 1" (its 02-model-assumptions.tex line 3), and its Theorems 3.3 and 3.5
  (`MVFBSDEJ.PaperSpec.thm_uniq`, `thm_cwp`) assume `0 < d`. The proposition: on the enlarged
  basis, for n, m ≥ 1, T > 0 and d ≥ 1, joint Borel measurability, Assumptions 2.2, 2.3 and 2.5,
  and rank G = min(m, n), some (X, Y, Z, U) is a `ContinuousSolution` (a solution of (1.1) in 𝒮).
  Any two such have X and Y indistinguishable on [0, T], and Z and U differences of zero energy.
  Representation choices: 𝒮 through `SolutionSEnl`, and uniqueness modulo 𝒮's identifications.
  n, m ≥ 1 are implicit in Assumption 2.4 (s_min(G) > 0 needs min(m, n) ≥ 1). Narrower than
  printed: d ≥ 1 is assumed. For d = 0 (a pure-jump system, in the paper's range) the existence
  and uniqueness of the comparator are not stated, while `thm_cont`, `prop_discerr` and
  `rem_cont_rate` admit d = 0 and there rest on an assumed solution. The narrowing is to the range
  the cited theorems cover, so the clause is what the citation supports. The printed sentence
  claims more. Witness `sec4_hypotheses` (d = 1 benchmark): not degenerate. The new docstring
  matches the term. It names d ≥ 1 and its source ("the range of Theorems 3.3 and 3.5 of the
  companion paper that the sentence cites"), and that account is accurate. How the record now
  stands. The term is unchanged (`0 < d` at Sec2.lean 71). The narrowing is disclosed in the
  docstring, in the B:sec:contres note and in the B:sec2:prp-enlargement note, which records the
  manuscript issue asking which range of d is meant. The round-1 docstring point (r2 Findings 8)
  and the recording half of audit b3 Finding 3 are resolved. The substance is not: the clause
  remains narrower until the manuscript prints d ≥ 1 or the clause drops `0 < d`. ACCEPTANCE.md
  (line 81) reports B:sec:contres as "formal: accepted". That rests on the round-1 marker
  (review/rereads.md 8599, hash `ed839d34…`), whose recorded verdict is NARROWER; the docstring
  rewrite left the hash unchanged. The report therefore counts as accepted a clause narrower
  than the printed sentence (Findings 1). Verdict: NARROWER (d = 0 excluded; disclosed; pending
  the manuscript issue).
  <!-- spec-review: APosteriori.PaperSpec.sec6_continuous_wellposed ed839d34f480cba13c2db498323fe325 by=claude-auditor source=B:sec:contres@a17ba58c752dbcaaee1000ffeb6f55c0649ba9c5bace616d50ec9bfaa7630af5 -->

* `APosteriori.PaperSpec.sec8_contmark_isometry` (`B:ssec:infmark` only). Reading at `8d96ee2b`.
  B:ssec:infmark (body.tex 1145–1146, 1153–1154): the small-jump channel (0, η] "contributes the
  closed-form covariance Σ(η) = O(η) on V_J", and the completion replaces the non-Gaussian sub-η
  increments "by Gaussian increments with matching covariance on V_J", i.e. the sub-η increment
  of an integrand u ∈ V_J has the second moment τ⟨u, Σ(η)u⟩ that the Gaussian one has. The
  proposition (Sec8ContMark.lean 93–98): for any σ-finite ν on ℝ, any Lévy driver of intensity ν,
  T ≥ 0, every step i of the uniform grid τ = T/N and every g ∈ L²(ν), the compensated integral of
  g over the cell (iτ, (i+1)τ] has E[(∫g dÑᵢ)²] = τ∫g² dν. At ν = ν_∞ and
  g = (Σⱼcⱼqⱼ)·1_{(0,η]} it gives τ cᵀΣ(η)c, the matching second moment on V_J (the quadratic form;
  the entrywise covariance needs, in addition, the linearity of the profile integral in g, a
  library fact no clause states). Representation choices: the sub-η increment of a deterministic
  integrand as the compensated profile integral of its restriction to (0, η]; unconditional
  moments ("matching covariance" is a statement about the Gaussian's covariance τΣ(η), which is
  unconditional; the conditional version given ℱ_{tᵢ} needs the independence of the cell's
  Poisson increments from the past, which the scope note concedes no clause states here). Broader
  than the use (any σ-finite ν, any g). Witness `sec8_contmark_isometry_hypotheses`: only T = 1 ≥ 0
  and χ ∈ L²(de) on [0, 1], at the continuous-mark measure; it exhibits neither a Lévy driver nor
  the infinite-activity instance (existence of a Lévy driver of intensity ν_∞ is shown in other
  witnesses, e.g. `rem_exact_effectivity_completed_hypotheses`, so the clause is not vacuous
  there). Earlier finding (r4 Finding 2(a), audit b5 Finding 3: the covariance τΣ(η) of the sub-η
  increments stated by no clause): resolved for the unconditional second moments on V_J; the
  conditional form remains conceded. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_contmark_isometry ed839d34f480cba1189dcb86f1865530 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 -->

* `APosteriori.PaperSpec.sec8_infmark_truncated_scoring` (`B:sec9:inftrap` only). Reading at
  `8d96ee2b`. B:sec9:inftrap (body.tex 1606 col 15 – 1607 col 21): "Truncation-only scoring
  inflates it by a factor of 1.11 at η = 0.05", "it" being the off-profile ratio Dπ/Eπ of the
  cutoff construction "when the drive is covariance-completed and scoring uses the full measure"
  (1604–1605), its population value Λ/(Λ − Σ(η)₂₂) being §6.1.5's (1159–1165). The proposition
  (Sec8InfMarkScoring.lean 52–96): for Λ > 0, 0 ≤ η < 1, T ≥ 0, N ≥ 1, grid drivers D on
  ℝ ⊕₂ L²(ν_∞) and Dη on ℝ ⊕₂ L²(ν_∞|(η,∞)) of step T/N inside a filtration, exact discrete
  solutions Θπ, Θπη of the scalar linear benchmark over ν_∞ and over its restriction (same ā, c̄,
  Ḡ, β₁, β₂, σ₀, ξ₀; floors h₀, h₀η unrelated), and candidates with the exact states and martingales
  and jump integrands Uᵢ + aᵢv, v = Σwₖqₖ ∈ V₄: with S = ΣᵢτEaᵢ², Dπ = Λ|w|²S, the matched
  estimator is (1 + β₁²)Λ|w|²S, the truncated one (1 + β₁²)wᵀ(ΛI − Σ(η))wS, and for w = eⱼ,
  Dπ/Eπ_trunc = Λ/(Λ − Σ(η)ⱼⱼ)·Dπ/Eπ_matched. With sec9_inftrap_factor (j = 2, η = 0.05, the
  factor 1/(0.95 − sin(π/5)/(4π)) ≈ 1.1071, within 0.005 of 1.11) this is the sentence's
  population content. Representation choices: truncation-only scoring as the same integrand-only
  perturbation of the exact solution of the benchmark over ν_η, scored by Eπ over the truncated
  increments (h₀η free: broader, immaterial since Eπ of an integrand-only perturbation depends only
  on the perturbation); the matched reference a driver isometric on all of L²(ν_∞), whose Eπ of a
  V₄ perturbation equals that of the covariance-completed drive (rem_exact_effectivity_completed);
  every j rather than j = 2; Λ general; the ratio in ℝ with 0/0 = 0 when S = 0; the printed 1.11,
  a measured inflation, read through its population value (scope note). Witness
  `sec8_infmark_truncated_scoring_hypotheses`: Λ = 1, η = 10⁻³, T = 1, a Lévy driver and its
  truncated increments, h₀ = χ_∞/2 and its restriction, σ₀ = 1/2, direction q₂, aᵢ = 1, S = 1 > 0;
  not degenerate. Earlier finding (r5 Finding 2: the clause of B:sec9:inftrap stated an energy
  ratio, not the inflation of Dπ/Eπ): resolved by attaching this clause; r5 item 5 (scope-note
  wording "truncated Gram entry") resolved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_truncated_scoring ed839d34f480cba19b9cdb485bc867a0 by=claude-auditor source=B:sec9:inftrap@7e77ef00f336d63f51ce45ebb4a600df11b5b9e7c314fbe81bfc6163bb1a993a -->

* `APosteriori.PaperSpec.sec8_split_statistics` (`B:sec:deepsolver`). Reading at `8d96ee2b`.
  B:sec:deepsolver (body.tex 1239–1242): "an independent pilot batch A estimates the required
  mean-field statistics: E[X] in the linear and nonlinear-mean benchmarks and both E[X] and E[Y] in
  the inventory model. These statistics define a frozen pilot-law input ϱ^A": the formal content
  is that these coefficients see the law only through those means (body.tex 892–906, 1326–1334,
  1400–1407). The proposition (Sec8Split.lean 143–172): for benchCoeffs (every ν, G, ā, c̄, Ḡ, β₁,
  β₂, σ₀, h₀) and nonlinMeanCoeffs (every finite ν, every λ), b, σ, h, f agree at every t and θ
  under two tuple laws with equal state mean, and g agrees under two terminal laws with equal
  barycentre; for inventoryCoeffs (every ν and parameter) the same with equal state and value
  means. Checked against the printed coefficients: linear b = āG⁺G E X − β₁GᵀY,
  f = β₂GX + c̄G E X, g = GX + ḠG E X; nonlinear-mean b = 0.2m − y, f = x + 0.2m + λtanh(m/0.5),
  g = x + 0.2m; inventory b = −κx − ām − R⁻¹y, f = −κy − ā E[Y] + Q(x − m) + Q̄m,
  g = Q_T(x − m) + Q̄_T m. Representation choices: "define ϱ^A" as "any law flow with the pilot
  means gives the same plug-in coefficients" (so Eπ^plug(ϱ^A) is determined by the statistics, by
  congruence); broader than printed (general G, any finite ν for the nonlinear-mean model, which
  prints unit-rate Poisson noise and λ ∈ {0, 1}). Witness `sec8_split_statistics_hypotheses`:
  distinct tuple laws with equal means and distinct terminal laws with equal barycentre exist; not
  degenerate. Earlier finding (audit b6 Finding 4, r5 Finding 1: pinned by no clause): resolved.
  Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec8_split_statistics ed839d34f480cba119ae7d134e3c2de2 by=claude-auditor source=B:sec:deepsolver@02d2270429ec99af933ba5e17b7d66d33432bdcba75f4feeff05482c1b187dda -->

* `APosteriori.PaperSpec.sec9_matched_M_only` (`B:ssec:matched`). Reading at `8d96ee2b`.
  B:ssec:matched (body.tex 1645–1646): on the continuous-mark benchmark, "M only to the
  cumulative backward defect": an M-only perturbation contributes to none of r₀ˣ, r_Tʸ, maxᵢE|Cˣᵢ|²
  and only to maxᵢE|Cʸᵢ|² (the four terms of (3.8)); the exact M vanishes there (body.tex
  944–946). The proposition (Sec9Matched.lean 147–166): for any Lévy driver on the enlarged basis,
  n, m > 0, T > 0, N ≥ 1, coefficients C, an exact Θπ (IsScheme, Follows C) with X₀ = ξ₀ a.s. and
  M ≡ 0 a.s., and a candidate Θ with X, Y, Z equal to those of Θπ and any admissible M̂:
  ΣE|X̂₀ − ξ₀|² = 0, ΣE|Ŷ_N − g(X̂_N, Law X̂_N)|² = 0, maxᵢΣE|Cˣᵢ|² = 0 and
  maxᵢΣE|Cʸᵢ|² = ΣE|M̂_N|². Representation choices: general driver, coefficients and dimensions
  (the continuous-mark benchmark is an instance); the candidate's X, Y, Z equal to the exact ones as
  functions; "contributes" read as the residual terms themselves, the backward one equal to the
  terminal martingale energy. Witness `sec9_matched_M_only_hypotheses`: the scalar benchmark at
  ν = δ₀ with a standard Gaussian ξ₀, an exact solution with M ≡ 0, and a candidate with the
  M-mode martingale of positive terminal energy; not degenerate. Change: the initial residual is
  now measured against ξ₀, as in Definition 3.7 (audit b7 had it against X^π₀, equal but not the
  printed object): resolved. Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.sec9_matched_M_only ed839d34f480cba1d50019adf217dbb5 by=claude-auditor source=B:ssec:matched@220710852cc5b46ad16f11d9914bf828d3911ef6cbe085fd1d8a08bf81250a25 -->

* `APosteriori.PaperSpec.tab_certcard_scalar` (`B:macros:apocert`, `B:rem:direct-benchmark-mono`,
  `B:subsec:benchmark-protocol`; restated with the conjunct 0 < β ∧ 0 < 1/5). Reading at
  `8d96ee2b`.
  - B:macros:apocert (results-macros.tex 3–8) supplies coupling 0.2, betaOne 1, betaStrong 2 and
    betaWeak 0.3, all matched by 1/5 and β ∈ {1, 2, 3/10}. It also supplies smallness 0.12 and
    G = 1, which are printed nowhere (grep: no use outside results-macros.tex).
  - B:rem:direct-benchmark-mono (appendices.tex 1011–1057) supplies the matrix
    M = [[β₂ + c̄, −|ā|√c_G/2], [−|ā|√c_G/2, β₁]]. M is positive definite precisely when
    (β₂ + c̄)β₁ > ā²c_G/4, "which holds for every reported setting" (1020–1021). Assumption 2.5
    then holds with β̂ᵢ = min{βᵢ, λ_min} and α = 1, provided β₂ ≥ 0 and Ḡ ≥ 0 (1031–1039).
    "Every reported setting has β₂ > 0 and Ḡ > 0" (1039). The β-settings sit at
    c_G = ν(E) = 1 (1052–1053).
  - B:subsec:benchmark-protocol (body.tex 903, 908–922) supplies ā = c̄ = Ḡ = 0.2 in the scalar
    sweeps, which lie in the β₁ > 0 branch. The settings are (i) β = 1, (ii) β = 2 and 0.3, and
    (iv) σ₀ = 0, each satisfying Assumption 2.5 via the 2×2 matrix at its own c_G, with α = 1.
    G = 1 for the scalar benchmark is printed at body.tex 951.

  The proposition: over every filtered probability space and σ-finite ν on a countably generated
  E, for T > 0, σ₀ ∈ ℝ^{1×1}, h₀ ∈ L²(ν; ℝ) and β ∈ {1, 2, 3/10}, with λ = β + (1 − √2)/10:
  0 < λ; `benchLambdaMin 1 (1/5) (1/5) β β = λ`; `Assumption25 ℱ P T 1 1 λ λ (benchCoeffs ν 1
  (1/5) (1/5) (1/5) β β σ₀ h₀)` (G = 1, α = 1, β̂₁ = β̂₂ = λ; argument orders checked against
  `benchLambdaMin`, `benchCoeffs` and `Assumption25`); and 0 < β ∧ 0 < 1/5. λ is indeed
  λ_min(M): trace 2β + 0.2, discriminant 0.08. Representation choices: the scalar sweeps as
  n = m = d = 1 with G = 1, so c_G = 1. β̂ᵢ = min{β, λ_min} is written as λ; the two are equal
  since (1 − √2)/10 < 0. "M positive definite / the determinant condition" is stated as
  λ_min > 0, which is equivalent through the first conjunct of `rem_direct_benchmark_mono`. T, ν,
  σ₀ (covering σ₀ = 0) and h₀ are quantified, and the filtration is arbitrary, so the paper's
  T = 1 single-mark instances are special cases. The new conjunct is the literal arithmetic of the
  printed values: β₂ = β is the seventh argument of `benchCoeffs` and Ḡ = 1/5 the fifth, and
  neither is tied to a field of the coefficient record. Broader only in the data. Witness
  `tab_certcard_scalar_hypotheses`: T = 1 > 0 and β = 1 ∈ {1, 2, 3/10}. These are all the
  non-instance hypotheses, and the witness is not degenerate. The docstring quotes 1021 and 1039
  and matches the term. Round-1 finding (r3 Finding 2a; scope review F3(a); audit b8 #2 for the
  scalar half) resolved: line 1039 is now stated for the scalar sweeps. Left behind: the scope
  note of B:rem:direct-benchmark-mono still says that for the scalar sweeps the sentence is
  "stated by no clause" (Findings 2). Verdict: faithful with representation choices.
  <!-- spec-review: APosteriori.PaperSpec.tab_certcard_scalar ed839d34f480cba133cb38b53eab430e by=claude-auditor source=B:rem:direct-benchmark-mono@9d935ef40eb67bd67acad4ddb7afcac01939479447b119b0ba1b04daa56de1e0 source=B:subsec:benchmark-protocol@bcd76bfdc805dd69d77fc434aa7711d0b10fe988a9d3cf5ee479edfdcc625865 source=B:macros:apocert@4e198c7b67f2e6d86afa3cbf61dbdd2233eee940a450cd5bc0934787a72e5cf3 -->

* `APosteriori.PaperSpec.thm_eff` (`B:eq:intro-equiv` only; newly attached). Reading at
  `8d96ee2b`. B:eq:intro-equiv (body.tex 55–61): Theorem 4.1 shows that Eπ and Dπ are equivalent
  on sufficiently fine grids under the monotonicity assumption, c Eπ ≤ Dπ ≤ C Eπ (1.4), "while its
  efficiency half holds on arbitrary grids". Θπ is the exact Euler solution (28–31, presupposed).
  The candidate is square integrable, adapted and has an admissible orthogonal martingale (37–38).
  The proposition: C_eff(L, T) and K with C_eff ≤ K(1 + T)²(1 + L)² for L, T ≥ 0, fixed first.
  Then on the enlarged basis, for every n, m, d and every N ≥ 1 with T/N > 0, under joint Borel
  measurability, Assumption 2.3 with L and `LipInteriorAt` with L at every node i < N: for every
  exact solution Θπ with X₀ = ξ₀ and every Θ ∈ 𝒮_π (`HVecCand`, whose M is an admissible
  martingale), Eπ ≤ C_eff(L, T)·Dπ. Against the sentence: the efficiency half c Eπ ≤ Dπ holds on
  every uniform grid, with no mesh condition and no monotonicity (stronger than the sentence,
  which is silent on monotonicity for this half). Representation choices: the half is stated as
  Eπ ≤ C_eff Dπ, as Theorem 4.1 prints with c := C_eff⁻¹. The clause does not assert C_eff > 0,
  but a positive c follows: c = 1/max(C_eff, 1), since Dπ ≥ 0. "The exact solution" is read as
  every exact solution: the clause is silent on a grid without one, and the scope note records
  that its existence comes from `app_wp_tau_wp` and its uniqueness from `thm_wp`. Convention 3.1
  appears as its Lipschitz half at the nodes. The hypotheses the sentence leaves to Theorem 4.1(i)
  are Assumption 2.3 (dt-a.e. and at the nodes), joint Borel measurability (standing, §2.2) and
  the exact solution. The note records the Lipschitz bounds and the exact solution, but unlike the
  note of B:intro:equiv for the same lines it does not name Convention 3.1 (Findings 4). Witness
  `sec4_hypotheses`: a non-degenerate model with an exact solution for N ≥ N₀. Changed: newly
  attached. Scope review F6 (the entry carried half the clauses of its duplicate B:intro:equiv)
  and F4 (the presupposed exact solution) are resolved. The r2 Findings 2 point (the note named
  no Lipschitz/integrability hypotheses) is resolved for this entry. Verdict: faithful with
  representation choices.
  <!-- spec-review: APosteriori.PaperSpec.thm_eff ed839d34f480cba1dd8dba546b0e697b by=claude-auditor source=B:eq:intro-equiv@3f0649e72afad5cb65e0a9465c093cf189b75e3ebda2d427d8bd0549c03ee927 -->

* `APosteriori.PaperSpec.sec2_prp_every_d` (`B:sec2:prp-enlargement`; open: stated, not
  proved). Reading at `8d96ee2b`. B:sec2:prp-enlargement (body.tex 129–135, with 126–128): the
  basis carries a d-dimensional Brownian motion W and a Poisson random measure N independent of
  W, of intensity dt ν(de) over a σ-finite, countably generated mark space, and is filtered by the
  usual augmentation of the filtration of W, N and an independent ℱ₀. L²(ν; ℝᵐ) is separable, and
  "The resulting filtration retains the Brownian–Poisson predictable representation property
  [Applebaum, §5.3], [HeWangYan, Theorem 13.49]". §2.1 prints no range for d. Body.tex 445–446
  ("For d ≥ 1, …") treats d = 0 as in range. The proposition (PaperSpec/Sec2.lean 62–76) ranges
  over every Ω and 𝒢₀, every countably generated E with σ-finite ν, every d ∈ ℕ, every
  probability P and every Lévy driver D (a d-dimensional W and a Poisson random measure N of
  intensity ν with σ(W) independent of σ(N)), with 𝒢₀ independent of σ(W, N), every T > 0, and
  every real M that is an enlJoint 𝒢₀ D martingale with M_t ∈ L² for all t. It states that some
  (Z, U) represents M on [0, T] (RepresentsMart: Z, U predictable, zero off [0, T], of finite
  energy, and for each t ∈ [0, T] a.s. M_t = M₀ + Σⱼ∫₀ᵗZʲdWʲ + ∫₀ᵗ∫_E U dÑ), and that any two
  representing pairs differ by pairs of zero energy. It is `MVFBSDEJ.PaperSpec.sec2_prp`
  (Sec2Basics.lean 118–130) with the hypothesis `0 < d` removed and nothing else changed. The
  separability conjunct, which does not depend on d, stays in `sec2_prp_enlargement`. At d = 0
  the Brownian motion is a family over Fin 0, its natural filtration is trivial, and the
  multidimensional Itô integral is the empty sum (LevyStochCalc Brownian/MultidimIto.lean 61–73).
  Z ranges over the one-point type of maps into Fin 0 → ℝ, so its uniqueness conjunct is
  vacuous. Nothing in `RepresentsMart`, `enlJoint` or `isBrownianFiltration_enlJoint` presupposes
  d ≥ 1. The proposition is then the Poisson predictable representation property of the
  independently enlarged, augmented filtration, which is the printed sentence without its
  Brownian part: neither vacuous nor trivially false. Representation choices (those of
  `sec2_prp`, read faithful in round 1): real martingales (ℝᵐ coordinatewise), indexed by ℝ with
  L² at every time (no loss: a martingale on [0, T] extends constantly); uniqueness read as part
  of the property; enlJoint as the augmented right-continuous version of t ↦ ℱ_t^{W,N} ⊔ 𝒢₀.
  Witness: none (open); the witness of the d ≥ 1 clause does not exercise d = 0. Earlier
  findings: b1 Findings 4 (NARROWER, the property only for d ≥ 1; faithful version: drop
  `0 < d`) is resolved in statement, since this is that version. It is open, so the d = 0 half of
  the sentence is unproved, and the claim reads "formal: open" (ACCEPTANCE.md 68), as it should.
  The scope2 reference correction ("in §3 (lines 445–446)") is in the scope note. Verdict:
  faithful with representation choices. It is the printed sentence for every d, d = 0 included;
  if the manuscript settles d ≥ 1, it is broader than printed at d = 0 only.
  <!-- spec-review: APosteriori.PaperSpec.sec2_prp_every_d ed839d34f480cba15e39e8688088b5c1 by=claude-auditor source=B:sec2:prp-enlargement@8d82c2178a06c558f8458567885e4f592e14bdf329d3aeca1b65171c5135c0c4 -->

* `APosteriori.PaperSpec.sec6_continuous_wellposed_every_d` (`B:sec:contres`; open: stated,
  not proved). Reading at `8d96ee2b`. B:sec:contres (body.tex 709–712): "Under
  Assumptions 2.2–2.5 the continuous system (1.1) admits a unique solution Θ ∈ 𝒮 [CWP, Theorems
  3.3 and 3.5]. The continuous-time error below is measured against this solution." The second
  sentence fixes the comparator of §5, a definition. The basis of §2.1 prints no range for d. The
  proposition (PaperSpec/Sec2.lean 117–141) is `sec6_continuous_wellposed` (86–111) with the
  hypothesis `0 < d` (line 93) removed, verbatim otherwise. On the enlarged basis, it takes
  n, m ≥ 1, T > 0, every d, coefficients C : Coeffs ν n m d that are jointly Borel (2.3), and
  Assumptions 2.2 (ξ₀ ℱ₀-measurable and square integrable, origin values in L²(0, T)), 2.3 (with
  L), 2.4 (rank G = min(m, n)) and 2.5 (with α, β₁, β₂). It states that there is a solution in 𝒮
  (`ContinuousSolution`: `SolutionSEnl` with an existential jump representative γ), and that any
  two solutions have X and Y indistinguishable on [0, T] and Z, U differences of zero energy. At
  d = 0, σ takes values in ℝ^{n×0} = {0} and Z in ℝ^{m×0}. The Brownian integrals of the forward
  and backward equations are empty sums, and the Z terms of Assumptions 2.3 and 2.5 vanish.
  Nothing in `JointBorel`, `Assumption22`, `Assumption23`, `Assumption25`, `SolutionS` or
  `PaperWeakSolution` presupposes d ≥ 1 (no `NeZero d`, no coordinate `0 : Fin d`; only the
  companion's `Thm31`, `Thm33`, `Thm35` assume `0 < d`). So the proposition is existence and
  uniqueness for the pure-jump MV-FBSDEJ, which is not vacuous. Representation choices are those
  of the d ≥ 1 clause: 𝒮 with sup_t E|·|²; uniqueness modulo the identifications of 𝒮; n, m ≥ 1,
  implicit in Assumption 2.4. The cited theorems assume d ≥ 1, so the citation does not support
  d = 0. That is a matter for the manuscript (the open issue on the range of d), not a defect of
  the statement. Witness: none (open). Earlier findings: q1 Findings 1, r2 Findings 1 and b3
  Findings 3 (NARROWER, d ≥ 1; faithful version: drop `0 < d`; the claim should not read
  "accepted") are resolved in statement and in status (ACCEPTANCE.md 81, "formal: open"). The
  d = 0 case is unproved. Verdict: faithful with representation choices. It is the printed
  sentence for every d, d = 0 included; if the manuscript settles d ≥ 1, it is broader than
  printed at d = 0 only.
  <!-- spec-review: APosteriori.PaperSpec.sec6_continuous_wellposed_every_d ed839d34f480cba124d016625765a748 by=claude-auditor source=B:sec:contres@a17ba58c752dbcaaee1000ffeb6f55c0649ba9c5bace616d50ec9bfaa7630af5 -->

* `APosteriori.PaperSpec.sec8_infmark_completion` (`B:ssec:infmark`, `B:sec9:second-moments`;
  the correction of `sec8_infmark_completion_printed` in both; accept
  `APosteriori.Acceptance.sec8_infmark_completion`, witness
  `APosteriori.Acceptance.sec8_infmark_completion_hypotheses`). Reading at `8d96ee2b`. The
  passages are as in the entry above; B:ssec:infmark also reads 1153–1156 (the completion
  matches the covariance on V_J, and every jump-coefficient field, candidate U-field and scored
  jump integrand lies in V_J, so the direct jump contributions keep their second moments). The
  proposition (PaperSpec/Sec8InfMark.lean 74–95): for any probability space, τ, Λ > 0,
  0 < η < 1, measurable square-integrable L : Fin 4 → Ω → ℝ and W : Ω → ℝ, a measurable
  G : Ω → ℝ⁴ of law N(0, τΣ(η)), and any sub-σ-algebra m with E[Lⱼ | m] = 0,
  E[LⱼLₖ | m] = τΓ(η)ⱼₖ (Γ(η) the Gram of the qⱼ on (η, ∞)), E[WLⱼ | m] = 0 and G independent of
  m ⊔ ⨆ⱼσ(Lⱼ) ⊔ σ(W) jointly: for all m-measurable a, b with integrable energy, the three
  identities above, the right side of the isometry over the full ν_∞ (Σ(η) + Γ(η) = ΛI). As the
  correction, the conclusion is the printed one at full strength: all three properties, for
  node-measurable integrands in V_J, for every η ∈ (0, 1), with respect to the full Lévy measure.
  Beyond the text it assumes that G is independent of the node σ-algebra jointly with the cell's
  simulated large-jump increments and ΔW. That covers the initial datum and, when m holds the
  simulation's earlier draws, the earlier cells. Fresh draws have this independence, and the
  refutation shows it cannot be dropped. It also assumes G centred, the reading of an increment.
  The printed independence across cells is not used; it is carried by the independence from m
  when m holds the earlier draws. Representation choices: one cell; the large-jump increments
  and ΔW enter only through their conditional moments (broader: any L, W with those moments),
  which the paper's driver has (proved at the paper's objects in the witness); one scalar W per
  application, each coordinate of ΔWᵢ in turn; Λ and τ general (Λ = 1 printed; harmless for a
  proved statement). Beside B:sec9:second-moments it states more than "the required second
  moments" (centring as well), which implies the sentence. The scope note of
  `B:rem:exact-effectivity` (claims.json 527) cites it "under the joint independence it assumes",
  which is accurate. Witness (Acceptance/Sec8InfMark.lean 56–91): Λ = 1, η = 10⁻³, N = 20,
  τ = 1/20, a Lévy driver of intensity ν_∞ with 𝒢₀ = σ(ξ), ξ ~ N(0, 1) (as the benchmark's X₀),
  cell (t₁, t₂], L the compensated large-jump feature integrals (also shown a.s. equal to the
  integral against the cell's marks minus its compensator), W = ΔW₁¹, m = ℱ_{t₁}, and G an
  independent product coordinate; Σ(η)₀₀ = 1/1000 and Γ(η)₀₀ = 999/1000. Not degenerate; it has
  a single G and no earlier draws in m. The docstring matches the term and quotes the `8d96ee2b`
  sentence. Two small looseness points: it does not say that L is square integrable and
  measurable, and its "Beyond the printed independences (across cells, …)" reads as if the term
  kept the across-cell independence, which it does not state. Earlier findings: q2 Findings 2 (no
  refuted clause and no `corrects` in B:sec9:second-moments) is resolved; the refuted printed
  clause is now a clause of that claim, this one `corrects` it there, and the scope note says so.
  r4 Findings 1 and b5 Findings 1 and 4 remain resolved; b7 found no defect. Verdict: faithful
  with representation choices, as the correction in both claims. The unprinted joint independence
  is disclosed in the docstring and both scope notes, and the refuted printed clause stands beside
  it.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completion ed839d34f480cba143e3bfa58cbda809 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 source=B:sec9:second-moments@11e8bf5a8cb94bb2fa68d4aa678235eaf33ca3d0ecf91277ea4fce7d62113c7e -->

* `APosteriori.PaperSpec.sec8_infmark_completion_printed` (`B:ssec:infmark`; refuted clause,
  refutation `APosteriori.Acceptance.not_sec8_infmark_completion_printed`). Reading at
  `8d96ee2b`. B:ssec:infmark (body.tex 1110–1167; the sentence is 1145–1151, read with the
  basis of §2.1, 126–135, Definition 3.3, 380–389, the protocol, 891–899, and Table 4, 1228):
  ν(de) = Λe⁻² de on (0, 1] with Λ = \infLambdaVal = 1; the marks e > η are simulated; the
  channel (0, η] has covariance Σ(η) on V_J = span{q₀, …, q₃}. "Each cell carries this
  contribution through a Gaussian increment with covariance τΣ(η); these increments are
  independent across cells, of ΔW and of the simulated marks e > η. For integrands in V_J, the
  completed increments are conditionally centred, orthogonal to ΔWᵢ, and satisfy the
  compensated-Poisson isometry with respect to the full Lévy measure, for every η."
  "Conditionally" is Eᵢ = E[· | ℱ_{tᵢ}] (Definition 3.3, whose identities are for
  square-integrable ℱ_{tᵢ}-measurable integrands). ℱ is the usual augmentation of the filtration
  of W, N and an initial ℱ₀ independent of them that "carries any auxiliary randomness used to
  construct the candidate" (132–134). Nothing printed relates the Gaussian increments to ℱ₀ or
  to ℱ_{tᵢ}. The study is the scalar benchmark (d = 1, Remark 6.1, line 951) at T = 1 (899),
  N ∈ {20, 40, 80} (1228, \infGridsVal) and η = 10⁻³ (\infEpsVal). Only B:ssec:infmark names
  this declaration now; B:sec9:second-moments names `sec9_infmark_second_moments_printed` in its
  place. The proposition (PaperSpec/Sec8InfMark.lean 126–152): for every Ω, initial σ-algebra
  𝒢₀, probability P and Lévy driver D = (W, N) with d = 1 and mark measure nuInf 1 (ν_∞ at
  Λ = 1, on ℝ, carried by (0, 1]), with 𝒢₀ independent of ⨆ₜ D.filtration t; for
  N ∈ {20, 40, 80}, τ = 1/N (so T = 1) and every η ∈ (0, 1); for every measurable family
  G₀, …, G_{N−1} : Ω → ℝ⁴ of law N(0, τΣ(η)) (Σ(η) the Gram of the qⱼ on (0, η]), mutually
  independent (iIndepFun) and jointly independent of the driver's σ-algebra; for every cell i,
  with Lⱼ the compensated integral ∫_{(tᵢ,tᵢ₊₁]×(η,1]} qⱼ dÑ (gridJump of the constant profile
  1_{(η,∞)} qⱼ), W = ΔWᵢ (gridDW, coordinate 0) and m = ℱ_{tᵢ} (enlJoint 𝒢₀ D at tᵢ = i/N);
  and for every ℱ_{tᵢ}-measurable a, b : Fin 4 → Ω → ℝ with ω ↦ ∫(Σⱼ aⱼqⱼ)² dν_∞ integrable
  (likewise b): writing Sⱼ = Lⱼ + (Gᵢ)ⱼ, E[Σ aⱼSⱼ | m] = 0, E[W·Σ aⱼSⱼ | m] = 0 and
  E[(Σ aⱼSⱼ)(Σ bₖSₖ) | m] = τ∫(Σ aⱼqⱼ)(Σ bₖqₖ) dν_∞. Against the print: the driver, the basis
  (enlJoint is the usual augmentation of D.filtration ⊔ 𝒢₀, Enlarged/Filtration.lean 70–83), its
  ℱ₀, the node σ-algebra, the simulated marks and ΔWᵢ are the paper's; Λ, d, T and N take the
  printed values and η is general, as printed. The Gaussian law has the printed covariance and
  mean 0 (the reading of an increment; it only restricts). Mutual independence across cells only
  restricts. Independence of the whole family from the whole driver, its unsimulated marks e ≤ η
  included, implies the printed independence from ΔW and from the simulated marks, so it only
  restricts. Nothing relates the Gᵢ to 𝒢₀, as nothing is printed. The conclusion is the three
  printed properties, conditional on ℱ_{tᵢ} as in Definition 3.3, for node-measurable integrands
  in V_J of finite energy (a restriction), with the full ν_∞ on the right. Read as asserting the
  three properties for every Gaussian family with the printed law and independences on the
  paper's basis, the sentence implies the proposition: it is no stronger than the sentence, over
  the paper's objects, at the printed values. Representation choices: E = ℝ with ν_∞ carried by
  (0, 1]; the completed increment of Σ aⱼqⱼ as Σ aⱼ(Lⱼ + (Gᵢ)ⱼ); integrands in V_J as coefficient
  vectors on q₀, …, q₃; d = 1 from the scalar benchmark (W plays no part in the refutation); the
  Gᵢ are not required to be ℱ-adapted, which the paper does not print either (on a basis
  generated by W, N and ℱ₀, a Gaussian independent of (W, N) can be adapted only by drawing on
  ℱ₀-randomness); and the reading of the sentence as an inference from its printed
  independences. Read instead as describing the experiment's fresh draws, independent of
  everything before the cell, the sentence is true, and that is the correction
  `sec8_infmark_completion`. Refutation (Acceptance/Sec8InfMarkPrinted.lean 42–144): on
  Ω₁ × (ℝ⁴)²⁰ under P₁ ⊗ N(0, τΣ(η))^{⊗20}, with D the driver of `LevyDriver.exists` (d = 1,
  nuInf 1) read off the first factor, Gₖ the k-th coordinate of the second and 𝒢₀ = σ(G₀), it
  discharges every hypothesis (laws, iIndepFun, joint independence of the Gₖ from the driver, 𝒢₀
  independent of the driver) at N = 20, η = 1/1000, cell 0, a = b = e₀ (the integrand q₀), L and
  W by rfl. From the first conjunct, E[L₀ | ℱ₀] = 0 (`condExp_gridJump`) and the
  ℱ₀-measurability of (G₀)₀ (`le_enlJoint_zero`), it gets (G₀)₀ = 0 a.s., against
  E(G₀)₀² = τΣ(η)₀₀ = τη = 1/20000 (`markGram_zero_zero_Ioc`). This refutes exactly this
  proposition (type ¬ sec8_infmark_completion_printed.{0, 0}) at a model of the printed setting at
  the printed values: the paper's driver; an ℱ₀ independent of W and N that carries auxiliary
  randomness, as §2.1 allows; Gaussian increments with every printed property. The failure is
  genuine: L₀ + (G₀)₀ is integrable, so no conditional-expectation junk value is involved. The
  Gᵢ with i ≥ 1 lie outside ℱ; taking 𝒢₀ = σ(G₀, …, G₁₉) instead would make every Gᵢ adapted,
  with the same failure at cell 0, so nothing turns on adaptedness. Witness: none for a refuted
  clause; the refutation exhibits the hypotheses holding together, non-degenerately
  (Σ(η)₀₀ = η > 0, an infinite-activity driver). The B:ssec:infmark scope note describes the
  proposition and the refuting instance correctly, apart from a wording point (Findings 2).
  Earlier findings: round 3 Findings 1 (Λ, d and the grid general, while §6.1.5 prints Λ = 1 on
  the scalar benchmark at T = 1 and N ∈ {20, 40, 80}) is resolved. Those values are now fixed,
  η stays general as printed, and the docstring says so ("`Λ = 1`, `d = 1`, `T = 1` and
  `N ∈ {20, 40, 80}` are the printed values, and `η` is general, as the sentence writes it").
  Round 3 Findings 2 concerned this declaration beside B:sec9:second-moments. It is no longer
  filed there; the new clause of the next entry replaces it, and the finding is resolved.
  Round 3 Findings 3 (this docstring's sentence about Λ) is resolved. q2 Findings 1 and b5
  Findings 1 remain resolved: the clause is over the paper's objects, and the printed sentence
  stands refuted beside its correction. Verdict: faithful with representation choices. As a
  refuted clause it is a fair reading, no stronger than the sentence, over the paper's objects
  at the printed values, and it is refuted at a model of the printed setting.
  <!-- spec-review: APosteriori.PaperSpec.sec8_infmark_completion_printed ed839d34f480cba11c8b15fdd59ace29 by=claude-auditor source=B:ssec:infmark@2b5317b58e80a47a33d18926bfedb99db38e8249c266e26515834f5063124c55 -->

* `APosteriori.PaperSpec.sec9_infmark_second_moments_printed` (`B:sec9:second-moments`; refuted
  clause, refutation `APosteriori.Acceptance.not_sec9_infmark_second_moments_printed`; corrected
  there by `sec8_infmark_completion`). Reading at `8d96ee2b`. B:sec9:second-moments (body.tex
  1610–1613, third paragraph of §7.1.6): "The compensated-Poisson L²_ν isometry makes the direct
  jump contributions to Eπ and Dπ depend only on the driver's second moments over the feature
  span. Both the covariance-completed cutoff increments and the exactly sampled NIG increments
  have the required second moments." The cutoff increments are those of §6.1.5 (1145–1157). The
  channel (0, η] has covariance Σ(η) = O(η) on V_J = span{q₀, …, q₃}. "Each cell carries this
  contribution through a Gaussian increment with covariance τΣ(η); these increments are
  independent across cells, of ΔW and of the simulated marks e > η." For integrands in V_J the
  completed increments "are conditionally centred, orthogonal to ΔWᵢ, and satisfy the
  compensated-Poisson isometry with respect to the full Lévy measure, for every η". The
  completion has "matching covariance on V_J". Since every jump-coefficient field, candidate
  U-field and scored jump integrand lies in V_J, "the direct jump contributions to the estimator
  retain their second moments". Context read:
  - ℱ is the usual augmentation of the filtration of W, N and an independent ℱ₀ that "carries
    any auxiliary randomness used to construct the candidate" (132–134).
  - Eᵢ = E[· | ℱ_{tᵢ}], and the identities of Definition 3.3 (380–389) are for square-integrable
    ℱ_{tᵢ}-measurable integrands.
  - §6.1.4 computes "the compensated-Poisson second moments required for scoring" (1097–1099)
    and displays the isometry in expectation (1102–1105). The integrands it scores
    (off-profile errors, candidate U-fields) are random and node-measurable.
  - Printed values: Λ = \infLambdaVal = 1, η = \infEpsVal = 10⁻³ (figs/aposteriori_infmark.tex
    9–10), N ∈ {\infGridsVal} = {20, 40, 80} (line 1228), T = 1 (899, 996), d = 1 on the scalar
    benchmark (951).

  So "the required second moments" are those through which the isometry fixes the direct jump
  terms: for node-measurable integrands Σ aⱼqⱼ, Σ bₖqₖ in V_J,
  E[(Σ aⱼSⱼ)(Σ bₖSₖ) | ℱ_{tᵢ}] = τ⟨Σ aⱼqⱼ, Σ bₖqₖ⟩_{L²(ν)}, or the same in expectation for
  all such integrands.

  The proposition (PaperSpec/Sec8InfMark.lean 155–192) has hypotheses (171–188) identical to
  those of `sec8_infmark_completion_printed` (128–145), checked by diff. For every Ω, initial
  σ-algebra 𝒢₀ ≤ mΩ, probability P and Lévy driver D = (W, N) with d = 1 and mark measure
  `nuInf 1` (ν_∞ at Λ = 1, on ℝ, carried by (0, 1]), with 𝒢₀ independent of ⨆ₜ D.filtration t:
  - N ∈ {20, 40, 80}, τ = 1/N (so T = 1), and every η ∈ (0, 1);
  - every measurable family G : Fin N → Ω → ℝ⁴, each Gᵢ of law N(0, τΣ(η)) with
    Σ(η) = `markGram (nuInf 1) (Ioc 0 η) 4`, mutually independent (`iIndepFun`), and with
    ⨆ᵢ σ(Gᵢ) independent of ⨆ₜ D.filtration t;
  - every cell i, with Lⱼ = `gridJump` of the constant profile 1_{(η,∞)}qⱼ (the compensated
    integral ∫_{(tᵢ,tᵢ₊₁]×(η,1]} qⱼ dÑ), and a binder W with W = `gridDW … i 0` (ΔWᵢ);
  - every ℱ_{tᵢ}-strongly-measurable a, b : Fin 4 → Ω → ℝ (ℱ = `enlJoint 𝒢₀ D`, at tᵢ = i/N)
    with ω ↦ ∫(Σ aⱼqⱼ)² dν_∞ integrable, and likewise for b.

  Conclusion: E[(Σⱼ aⱼ(Lⱼ + (Gᵢ)ⱼ))(Σₖ bₖ(Lₖ + (Gᵢ)ₖ)) | ℱ_{tᵢ}] = τ∫(Σ aⱼqⱼ)(Σ bₖqₖ) dν_∞
  a.e. This is the third conjunct of `sec8_infmark_completion_printed` (150–153), the same up to
  indentation. Neither the centring nor the orthogonality to ΔWᵢ is in it.

  Against the print, every hypothesis only restricts. The Gaussian law is centred, mutual
  independence is stronger than independence across cells, and independence from the whole
  driver (unsimulated marks e ≤ η included) implies the printed independence from ΔW and from the
  simulated marks. The integrands must have finite energy. Nothing relates the Gᵢ to 𝒢₀ or to
  ℱ_{tᵢ}, and nothing is printed that does. The driver, the basis (`enlJoint` is the usual
  augmentation of D.filtration ⊔ 𝒢₀), the node σ-algebra, the simulated large-jump increments
  and the right side with the full ν_∞ are the paper's. Λ, d, T and N take the printed values,
  and η is general as printed. So under any reading of "the required second moments" that
  includes the conditional isometry, the sentence implies the proposition: it is no stronger
  than the sentence, over the paper's objects at the printed values. Mathlib's junk value plays
  no part. If the printed isometry holds, read in the extended sense, then E[(Σ aⱼSⱼ)²] =
  τE‖Σ aⱼqⱼ‖² < ∞, every product in the conclusion is integrable, and the Lean conditional
  expectation is the genuine one.

  The equivalence named in the docstring and the scope note ("or equivalently the isometry in
  expectation for node-measurable integrands") is correct as an equivalence of the two families
  over all node-measurable integrands of finite energy:
  - (⇒) take expectations;
  - (⇐) apply the identity in expectation to 1_B a and b for B ∈ ℱ_{tᵢ}. These are still
    node-measurable and of finite energy, and ⟨Σ aⱼqⱼ, Σ bₖqₖ⟩ is ℱ_{tᵢ}-measurable, so the
    identity characterizes the conditional expectation. Integrability of the products comes
    from the diagonal case and Cauchy–Schwarz, and polarization reduces the bilinear form to the
    diagonal.

  For a single fixed pair (a, b) the two are not equivalent, and the texts say "integrands", in
  the plural. At the refuting instance the failure also shows in expectation: for a = 1_{|g|>c}
  with c > 0 and g = (G₀)₀, E[(a(L₀ + g))²] − τΛE[a] = E[a(g² − τη)] > 0.

  Reach: one reading is not reached, the covariance of the completed increments for
  deterministic integrands ("matching covariance on V_J", 1153–1154, or the display of 1102–1105
  read for deterministic g). The printed independences give E[SⱼSₖ] = τ(Γ(η) + Σ(η))ⱼₖ = τΛδⱼₖ,
  at the refuting instance too, since E[LⱼGₖ] = E[Lⱼ]E[Gₖ] = 0. The phrase "under any reading …
  that includes it" is accurate about this, but neither text names the reading it leaves out.
  That reading is the less natural one: the scored integrands are random and node-measurable
  (1097–1099, 1153–1156), and §6.1.5 itself says "conditionally".

  Representation choices:
  - E = ℝ with ν_∞ carried by (0, 1];
  - integrands in V_J as coefficient vectors on q₀, …, q₃;
  - the completed increment of Σ aⱼqⱼ as Σ aⱼ(Lⱼ + (Gᵢ)ⱼ);
  - "conditionally" as given the paper's ℱ_{tᵢ} (Definition 3.3), the Gaussian draws being
    randomness outside W and N, which on this basis only ℱ₀ can carry (132–134);
  - the Gaussian increment centred;
  - "the required second moments" as the conditional isometry, or equivalently the isometry in
    expectation for node-measurable integrands;
  - the sentence read as an inference from the independences §6.1.5 prints. Read instead as
    describing fresh draws independent of everything before the cell, it is true, and that is
    `sec8_infmark_completion`.

  The binder W is unused in the conclusion. ∀ W, W = gridDW … → φ, with W not free in φ, is
  equivalent to φ: instantiate W := gridDW … and discharge the equation by rfl, as the refutation
  does (line 164). It neither weakens nor strengthens the proposition and does not touch the
  refutation's reach. It is a vestige of the dropped orthogonality conjunct, cosmetic only.

  Refutation (Acceptance/Sec8InfMarkPrinted.lean 146–239, type
  ¬ sec9_infmark_second_moments_printed.{0, 0}, as in AcceptanceChallenge.lean 65). The instance
  is `exists_printed_instance` (42–82):
  - D is the driver of `LevyDriver.exists` (d = 1, `nuInf 1`), read off the first factor of
    Ω₁ × (ℝ⁴)²⁰ under P₁ ⊗ N(0, τΣ(η))^{⊗20}, with τ = 1/20 and η = 1/1000;
  - Gₖ is the k-th coordinate of the second factor, and 𝒢₀ = σ(G₀);
  - it proves measurability, the laws, `iIndepFun`, the joint independence of the Gₖ from the
    driver and the independence of σ(G₀) from the driver.

  It applies the hypothesis at N = 20, η = 10⁻³, cell 0, with L and W by rfl and a = b = e₀ (the
  integrand q₀), so the right side is a constant. The steps:
  - E[L₀² | ℱ₀] is constant (`condExp_gridJump_largeJumpFeature_mul`, the value τΓ(η)₀₀);
  - E[L₀ | ℱ₀] = 0 (`condExp_gridJump`);
  - g = (G₀)₀ is ℱ₀-measurable (`le_enlJoint_zero`) and is pulled out of E[2gL₀ | ℱ₀] and
    E[g² | ℱ₀];
  - hence g² is a.s. a constant. That is impossible: g has law N(0, τη) with τη = 1/20000 > 0
    (`markGram_zero_zero_Ioc`), which charges no set of at most two points
    (`gaussianReal_absolutelyContinuous`).

  Every function involved is square integrable, so no junk value is used. This refutes exactly
  this proposition, at a model of the printed setting at the printed values: Λ = 1, d = 1,
  T = 1, N = 20 and η = 10⁻³. The model has the paper's driver and an ℱ₀ independent of W and N
  that carries auxiliary randomness, as §2.1 allows. Its Gaussian increments have every printed
  property (and more). The failure is of the isometry itself: at the instance
  E[(L₀ + g)² | ℱ₀] = τΓ(η)₀₀ + g², whose mean is τΛ but which is not constant.

  Docstrings checked against the current term:
  - The declaration's docstring (156–169) quotes 1612–1613 and 1610–1611 correctly. It takes the
    hypotheses by reference to `sec8_infmark_completion_printed`, which match verbatim, displays
    only the isometry, and calls it "the conditional isometry of
    `sec8_infmark_completion_printed`" (its third conjunct, verbatim). It does not mention the
    W binder, which is harmless.
  - The "Main definitions" entry of the module docstring of PaperSpec/Sec8InfMark.lean (37–38)
    reads "its second-moment part, the conditional isometry (§7.1.6)". It matches.
  - The module docstring of Acceptance/Sec8InfMarkPrinted.lean (8–30) gives the instance, the
    conditional mean (G₀)₀ of second moment τΣ(η)₀₀ = τη, and the conditional second moment
    τΓ(η)₀₀ + (G₀)₀², not a.s. constant. Its "Main statements" entry reads "its second-moment
    part, the conditional isometry, is false". It matches.
  - The docstring of `not_sec9_infmark_second_moments_printed` (146–152) matches its proof.
  - The module docstring of PaperSpec/Sec9SecondMoments.lean (12–22) is consistent with these.
  - So are the clause name in claims.json and the B:sec9:second-moments scope note ("the
    conditional isometry alone … or equivalently the isometry in expectation for node-measurable
    integrands"; "the conditional second moment of the completed increment of q₀ is
    τΓ(η)₀₀ + (G₀)₀², not constant").
  - The section numbers §6.1.4, §6.1.5 and §7.1.6 are those of `8d96ee2b`, and no line of either
    file exceeds 100 characters.
  - The Acceptance module's title names only §6.1.5, although this statement concerns §7.1.6.
    This is cosmetic.

  Witness: none for a refuted clause. The refutation shows the hypotheses holding together,
  non-degenerately: an infinite-activity driver, with Σ(η)₀₀ = η > 0.

  Earlier findings:
  - Round 4 Findings 1 is resolved. The term no longer has the orthogonality conjunct.
    - The docstring now says "the conditional isometry … implied by the sentence under any
      reading of 'required second moments' that includes it, or equivalently the isometry in
      expectation for node-measurable integrands".
    - The scope note restores "conditional" and adds the same equivalence.
    - The Acceptance module's "its second-moment part, the conditional isometry, is false" now
      describes the term.
    - This is exactly the fix round 4 proposed, and the proof's use of the isometry conjunct
      alone is now its whole content.
  - Round 4 Findings 2 is resolved. The B:ssec:infmark scope note now reads "with the printed
    independences (of ΔW and of the simulated marks) and none from the node σ-algebra" and "with
    d = 1 of the scalar benchmark (line 951)".
  - Round 4 Findings 3 (line length) is resolved.
  - Round 3 Findings 2 remains resolved.
  - No audit report b<k>_out.md names this declaration, which postdates them. b7 Findings 2
    concerns `sec9_nig_second_moments`, which is not on this list.

  Verdict: faithful with representation choices. As a refuted clause it is a fair reading of
  "the required second moments" as the conditional isometry (equivalently, the isometry in
  expectation for node-measurable integrands). It is no stronger than the sentence under the
  readings its docstring and scope note name, over the paper's objects at the printed values, and
  it is refuted at a model of the printed setting.
  <!-- spec-review: APosteriori.PaperSpec.sec9_infmark_second_moments_printed ed839d34f480cba123ccb0797d6fe210 by=claude-auditor source=B:sec9:second-moments@11e8bf5a8cb94bb2fa68d4aa678235eaf33ca3d0ecf91277ea4fce7d62113c7e -->
