### B:ass:offdiag, B:conv:nodewise, B:rem:fulllaw-dissipation, B:ssec:fulllaw-setup: Dissertation.Aposteriori.correctedFullTupleCoeffs
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash dfc569d331a187f6ff347fb6d231e2a2 (pl-fp-v1:823999a16200e1bc2d26f0a2c0371116bf482db43cf7e697789a608303a01652)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:42Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for def:Dissertation.Aposteriori.correctedFullTupleCoeffs

Paper notion: the coefficients of the full-tuple-law variant (§8.1.2, B:ssec:fulllaw-setup,
body.tex:1282-1310), scalar n=m=d=1, G=1, single jump mark (nu(E)=1), T=1:
  b(t, theta, mu)    = m(mu) - beta1 y,
  sigma(t, theta, mu) = sigma0 - beta1 z,
  h(t, theta, mu)(e)  = h0 - beta1 u(e),
  f(t, theta, mu)    = beta2 x,
  g(x, rho)          = x,
for theta = (x, y, z, u) in H = R x R x R^{1x1} x L^2(nu; R), mu in P2(H), where m(mu) is the
linear full-tuple statistic m = lX E X + lY E Y + lZ E Z + lU E int_E U dnu (applied to the law
mu: m(mu) = lX int x dmu + lY int y dmu + lZ int z dmu + lU int (int_E u dnu) dmu), with
beta1 = beta2 = 1, sigma0 = h0 = 0.5, (lX,lY,lZ,lU) = (0.15,0.10,0.08,0.06). The statistic
enters the forward drift ONLY; f and g carry no mean-field term; coefficients are
time-independent (so the nodewise convention holds at every t).
A faithful Lean definition must be exactly these maps (possibly parameterised by
beta1, beta2, sigma0, h0, lambdas, with the paper's values as the instance), with the law
argument being the law of the FULL tuple on H (not only of X), the U-channel statistic being
the nu-integral of u (the mark integral) averaged under mu, and h a function of the mark
(constant h0 minus beta1 u(e)). Signs: drift -beta1 y, diffusion -beta1 z, jump -beta1 u,
generator +beta2 x. Junk values: for mu not in P2 the means may be Bochner junk (0) -- harmless
since the paper's coefficients are only evaluated on P2 laws. The word "corrected" in the Lean
name is not a paper notion; if the Lean definition deviates from the printed coefficients
(different statistic, extra terms, different signs/factors), it does not mean the paper's notion
unless a refutation/correction of the printed benchmark is recorded and named.
Comparison (verdict recorded 2026-10-19T03:35:59Z):
Comparison for def:Dissertation.Aposteriori.correctedFullTupleCoeffs
(Lean: Dissertation/Aposteriori/BenchmarkFullTuple.lean:155-165)

Lean: Coeffs nu 1 1 1 with
  b _ theta mu := correctedFullTupleStat nu lX lY lZ lU (tupleMean mu) - beta1 . theta.2.1
  sigma _ theta _ := sigma0 - beta1 . theta.2.2.1
  h _ theta _ := h0 - beta1 . theta.2.2.2
  f _ theta _ := beta2 . theta.1
  g x _ := x
on TupleH nu 1 1 1 = R^1 x R^1 x R^{1x1} x L^2(nu; R^1), law argument mu : P2(TupleH) (full tuple
law), nu any finite measure ([IsFiniteMeasure nu]); parameters beta1 beta2 lX lY lZ lU : R,
sigma0 : R^{1x1}, h0 : L^2(nu; R^1).
Against the reading:
* b = m(mu) - beta1 y: tupleMean mu = Bochner mean of mu.law on H (genuine, since P2 laws have
  finite second moment, hence finite first moment); correctedFullTupleStat is the continuous
  linear map theta |-> lX x + lY y + lZ z_{11} + lU int_E u dnu (unit 7), so
  Stat(mean mu) = lX m_X + lY m_Y + lZ m_Z + lU int_E m_U dnu = lX E X + lY E Y + lZ E Z
  + lU E int_E U dnu along mu = Law(Theta) (CLMs commute with the Bochner integral). This is the
  paper's statistic m_t, entering the forward drift only. Sign -beta1 y. OK.
* sigma = sigma0 - beta1 z, h = h0 - beta1 u (h0 an L^2(nu) element; the paper's constant
  h0 = 0.5 is the instance Lp.const 0.5, a constant-in-mark profile), f = beta2 x, g(x,rho) = x
  (no mean-field term in f, g). All time-independent. OK.
* Law argument is the law of the full tuple on H (P2(TupleH)), not of X only. OK.
* Junk: none on P2 inputs; finiteness of nu makes the mark integral well defined (unit 8).
Representation choices (harmless): sigma0, h0, lambdas, betas and the finite measure nu are
parameters (the paper's instance is beta1=beta2=1, sigma0=0.5, h0 = const 0.5, nu(E)=1,
lambdas (0.15,0.10,0.08,0.06)); scalars are EuclideanSpace R (Fin 1) and R^{1x1} is
EuclideanSpace R (Fin 1 x Fin 1); the law statistic is written as a linear map applied to the
mean (equal to the paper's expectation form by linearity). "corrected" in the name has no
mathematical content: the definition is the printed benchmark.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) Parameters beta1, beta2, lambdas, sigma0 in R^{1x1}, h0 in L^2(nu) and an arbitrary finite
nu instead of the printed numbers (beta=1, sigma0=h0=0.5, nu(E)=1, lambdas (0.15,0.10,0.08,0.06));
the paper's coefficients are the instance h0 = Lp.const 0.5 etc. (2) The law statistic m(mu) is
correctedFullTupleStat applied to tupleMean mu (the Bochner mean of the full-tuple law), equal to
lX E X + lY E Y + lZ E Z + lU E int U dnu by linearity/continuity. (3) Scalars as R^1 and
R^{1x1} Euclidean spaces. None changes the meaning; "corrected" in the name is only a label.
Disagreements with the author's review (shown 2026-10-19T03:43:34Z): No disagreement on meaning. Small additions: (1) the review does not say that the law statistic is
the point functional applied to tupleMean mu (the Bochner mean of the full-tuple law), which equals
lX E X + lY E Y + lZ E Z + lU E int_E U dnu only by linearity/continuity -- worth stating; (2) the
printed constants sigma0 = h0 = 0.5 correspond to sigma0 = [[0.5]] and h0 = Lp.const 0.5 (a
constant-in-mark profile), which the review leaves implicit; (3) the word "corrected" in the name
has no counterpart in the manuscript (no recorded correction of the printed benchmark) and could
mislead a reader into thinking the printed coefficients were refuted.
