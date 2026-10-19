### B:ass:offdiag, B:conv:nodewise, B:rem:fulllaw-dissipation, B:ssec:fulllaw-setup: Dissertation.Aposteriori.correctedFullTupleStat
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash c9cbdee4adef106ffbb5222a4be3b21c (pl-fp-v1:e1ee104511dba0e13c625f976eb30962b63625ce65e0105e25b8268f523b909b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:47Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:57Z):
Reading for def:Dissertation.Aposteriori.correctedFullTupleStat

Paper notion: the linear statistic of the full solution tuple (§8.1.2, body.tex:1283-1288)
  m_t = lX E X_t + lY E Y_t + lZ E Z_t + lU E int_E U_t dnu,
  (lX,lY,lZ,lU) = (0.15, 0.10, 0.08, 0.06),
as a function of the full-tuple law mu in P2(H), H = R x R x R^{1x1} x L^2(nu;R):
  m(mu) = lX int x dmu + lY int y dmu + lZ int z_{11} dmu + lU int (int_E u(e) nu(de)) dmu(theta).
A faithful Lean definition must be this linear functional of mu (or the same expression in
terms of the means of the four coordinates). Requirements: each coordinate mean is the mean
under mu of the corresponding projection; the U term is the mean of the nu-integral of the
L^2(nu) element u (for nu finite, nu(E)=1 here, this is well defined and continuous on L^2(nu));
the Z term uses the single entry of the 1x1 matrix. Junk: Bochner integrals return 0 for
non-integrable inputs -- harmless on P2(H) laws when nu is finite. Not faithful: using only
the state mean, weights other than the lambdas (when instantiated), a U-term that is not the
mark integral (e.g. evaluating u at one point or using the L^2 norm), or using nu(E) twice.
If the Lean name says "corrected", the definition should still be the paper's printed statistic
unless a recorded correction says otherwise.
Comparison (verdict recorded 2026-10-19T03:36:21Z):
Comparison for def:Dissertation.Aposteriori.correctedFullTupleStat
(Lean: Dissertation/Aposteriori/BenchmarkFullTuple.lean:139-148)

Lean: the continuous linear map TupleH nu 1 1 1 ->L[R] R^1,
  theta = (x, (y, (z, u))) |-> lX x + lY y + lZ (matOneEquiv z) + lU (markIntegral nu u),
(TupleH = HX x HY x HZY x HUY = HX x (HY x (HZY x HUY)); the projections fst, fst.snd,
fst.snd.snd, snd.snd.snd pick x, y, z, u correctly; correctedFullTupleStat_apply confirms).
Against the reading:
* The paper's statistic is a functional of the full-tuple law, m(mu) = lX int x dmu + lY int y dmu
  + lZ int z dmu + lU int (int_E u dnu) dmu. The Lean defines the point functional; it is used
  (correctedFullTupleCoeffs) as Stat(tupleMean mu), which equals m(mu) because Stat is continuous
  linear and so commutes with the Bochner mean (P2 laws are integrable). Equivalent. OK.
* Z term: matOneEquiv sends a 1x1 matrix to its entry (unit 9). U term: markIntegral = the
  nu-integral of the L^2(nu) element (unit 8), well defined since nu is finite. Weights are the
  parameters lX..lU (instance (0.15,0.10,0.08,0.06)); nu(E) is not inserted a second time
  (the factors nu(E) of the 4x4 matrix arise for constant-in-mark u, as the paper says). OK.
Representation choice (harmless): the statistic is defined on points of H and composed with the
mean of the law, rather than written as an integral against the law; linearity makes the two
identical. Values in R^1 = EuclideanSpace R (Fin 1).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) The statistic is the point functional theta |-> lX x + lY y + lZ z + lU int_E u dnu (a
continuous linear map on H); the paper's law statistic m(mu) is obtained as its value at the
mean of mu (tupleMean), equal to the paper's lX E X + ... + lU E int U dnu by linearity and
continuity of the Bochner integral. (2) Weights are parameters with the printed values as the
instance; scalars live in EuclideanSpace R (Fin 1). Neither changes the meaning.
Disagreements with the author's review (shown 2026-10-19T03:43:42Z): none
