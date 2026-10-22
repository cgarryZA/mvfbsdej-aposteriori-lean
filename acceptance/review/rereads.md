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
  <!-- def-review: APosteriori.TrainBatch 20bde4b5641d2b320000000000000000 by=claude-auditor source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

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
  <!-- def-review: APosteriori.TrainBatch.estimator 3e960ac35210e4e305c01fea95192647 by=claude-auditor source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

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
  <!-- def-review: APosteriori.TrainBatch.resY 1275ab6da93c29cd925ccd0771570010 by=claude-auditor source=B:sec3:zero-M-scoring@660e3465f0552322f4cd2e360f1306b4103e7ba02c6ca5842262c324e404dc93 -->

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
  <!-- spec-review: MVFBSDEJ.PaperSpec.ass_G ed839d34f480cba1be3399b151b019fa by=claude-auditor source=B:app:rank-closure@71c1b2a9e946ed308b62ee1c469298c6a7e3e9d6635e2effab5b051fcf4ed736 source=B:ass:G@8bd91d0b8d3411cd0d2bbfe7cd89552e32224723565d47817c30ddb36476595f source=B:tab:rankgeom@6dd5e6b730f1165b5603f3187542349f3d7b0e35e2811d7ba383d330fcfa47dc -->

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
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba18109451ad06b2889 by=claude-auditor source=B:app:inv-admiss@46da45298d5cfef544df9c96169fc65100e9c066a48a64067932c469b97cd338 source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec2_additive_branch ed839d34f480cba131d882bae3402686 by=claude-auditor source=B:sec2:rsz-reduction@cef5d6c7489ad834c23fdfac4233c2272566cc42026a7173adfe2f0855a438a4 -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec2_nojump_pairing ed839d34f480cba14c48e38f8d5b9deb by=claude-auditor source=B:sec2:rsz-reduction@cef5d6c7489ad834c23fdfac4233c2272566cc42026a7173adfe2f0855a438a4 -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec2_progressive ed839d34f480cba1c9dc5757782364d2 by=claude-auditor source=B:sec2:progressive@269eddd002dd42fb8892b20f4a6d477903cbce2cc5333ef621d27dbe83e6b4ab -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec3_kw_unique ed839d34f480cba160f306a87f854aa6 by=claude-auditor source=B:sec3:kw-unique@b4fb1d264091b0224c45fd7377ab72efc6cbd427c1f83841a676a8dcd007d0ff -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec8_nonlinmean_admiss ed839d34f480cba1cada2fdbbe75d62d by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@66ce64edbfc54884e2a8ffa46dfce44f4f9a41e051b4c49b571cb3f49572c274 source=B:ssec:nonlinear-mean@85755c9d3e1c895042e26cb8dbca2e3ae72ad0ba0fcbdf465489e203105cb447 -->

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
  <!-- spec-review: MVFBSDEJ.PaperSpec.ass_G ed839d34f480cba1be3399b151b019fa by=claude-auditor source=B:app:rank-closure@9e06f0b3d8e2cdbd22471d9f18412dcf7471b3e72f215bb46b0e936c11227071 source=B:ass:G@fdd3fe11597097350f864c921145411be460c2a036e7dbeeac1e25e83bf8812d source=B:tab:rankgeom@6dd5e6b730f1165b5603f3187542349f3d7b0e35e2811d7ba383d330fcfa47dc -->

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
  <!-- spec-review: APosteriori.PaperSpec.app_inventory_admissible ed839d34f480cba18109451ad06b2889 by=claude-auditor source=B:app:inv-admiss@46da45298d5cfef544df9c96169fc65100e9c066a48a64067932c469b97cd338 source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d source=B:ssec:lqinv@bc92cd2e53bdf80be3e7b43c40faebd6ac6ee5b0f7f160ed1d8b870266dc0972 -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec2_progressive ed839d34f480cba1c9dc5757782364d2 by=claude-auditor source=B:sec2:progressive@c204cfd938a87eb987dd73fed52341d41c6eacbdf4b234f645f6bd2fe1819b6b -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec8_fulllaw_admiss ed839d34f480cba143aa72516e5341f5 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec8_nonlinmean_admiss ed839d34f480cba1cada2fdbbe75d62d by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d source=B:ssec:nonlinear-mean@85755c9d3e1c895042e26cb8dbca2e3ae72ad0ba0fcbdf465489e203105cb447 -->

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
  <!-- spec-review: APosteriori.PaperSpec.sec8_sine_admiss ed839d34f480cba14d9671c84d8f88c9 by=claude-auditor source=B:ass:offdiag@ff181531edcfd09bc315215d958cf3a93ef4bc07be06e1b59403aa93a89ad2cf source=B:conv:nodewise@81d0eedd90c5591bad4534dd17dfbedcad704dda482e19b04360a688b12bef2d -->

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
  <!-- spec-review: APosteriori.PaperSpec.rem_nodewise_choices_scheme ed839d34f480cba1bfce293e67f0cfd9 by=claude-auditor source=B:rem:nodewise@119dd0b96c0b445359a20c874850e3798eb634f52070c022c9f55330ca12bef1 -->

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
