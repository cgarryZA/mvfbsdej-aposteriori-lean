### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HBackwardData.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 770adb1c773f44b50000000000000000 (pl-fp-v1:d28f063e706c94550a1134b78e906402dca76dc2653caf15b28b5cb93ce297fc)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:40Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:26Z):
Reading of def:Dissertation.CoupledFBSDEJ.HBackwardData.mk.

Paper context (body.tex §3, l.323-490; Definition 3.2; Lemma 3.3; §3.4 Definitions 3.9-3.10):
uniform grid t_i = i tau, tau = T/N; filtration F_{t_i} (enlarged Brownian-Poisson basis);
increments Delta W_i in R^d, Delta N~_i(de) = N~((t_i,t_{i+1}],de); for an F_{t_i}-measurable
integrand pair (Z,U) in R^{m x d} x L2(nu;R^m) the stochastic increment
Z Delta W_i + int_E U Delta N~_i in R^m.
Exact discrete scheme, i = 0..N-1:
  Delta X_i = b_i tau + sigma_i Delta W_i + int_E h_i Delta N~_i,          X_0 = xi_0,
  Delta Y_i = -f_i tau + Z_i Delta W_i + int_E U_i Delta N~_i + Delta M_i,  Y_N = g(X_N, Law X_N),
coefficients at the nodes psi_i = psi(t_i, X_i, Y_i, Z_i, U_i, mu_i), mu_i = Law(X_i,Y_i,Z_i,U_i),
h_i in L2(nu;R^n). Tuple Theta = (X,Y,Z,U,M): X_i in R^n, Y_i in R^m, M_i in R^m for i <= N;
Z_i in R^{m x d}, U_i in L2(nu;R^m) for i < N; all F_{t_i}-adapted and square-integrable;
M admissible with M_0 = 0 (Def. 3.2: E_i[Delta M_i]=0, E_i[Delta M_i Delta W_i^T]=0,
E_i[Delta M_i (int a Delta N~_i)^T]=0 for all F_{t_i}-measurable L2 integrands a).
Candidate (Def. 3.9) need not satisfy the scheme; its coefficients are evaluated along it at
its own law; residuals C^X, C^Y, r_0^X, r_T^Y.
Equalities of random variables are a.s. (or in L2).

Paper notion: none separately; the constructor of the backward-data record (Y, Z, U or
combined integrand, M, f, g). Faithful iff the record (HBackwardData) is: the constructor
takes exactly the fields with the paper's types and imposes nothing else.
Comparison (verdict recorded 2026-10-19T03:39:33Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HBackwardData.mk (HGridHalves.lean:150-153).
Lean: the constructor of HBackwardData, taking exactly the record's fields (Y, Z, M, f, g and
the L², adaptedness, M_0 = 0, martingale and orthogonality conditions). Against my reading:
imposes exactly what the record does (see the HBackwardData unit), nothing else.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (1) One scalar backward coordinate per record; the vector (Y,Z,U,M) is the family over
c : Fin m in HVecTuple. (2) Z is the combined integrand in H; at the Lévy drivers
(Z_{c·}, U_c) ∈ ℝᵈ ⊕₂ L²(ν), isometric to the paper's Frobenius/L²(ν) channels through
integrandCoordEquiv. (3) The 𝒮_π invariants (L², adaptedness, M_0 = 0, admissibility) are
fields. (4) Admissibility is stated as E[ΔM | ℱ_i] = 0 plus L²-orthogonality of ΔM to every
step increment I_i U of an ℱ_i-measurable L² integrand; at the genuine grid drivers this is
equivalent to Definition 3.2's conditional identities. (5) Adaptedness as strong measurability
for the augmented node σ-algebras. None changes the meaning at the genuine drivers.
Disagreements with the author's review (shown 2026-10-19T03:42:31Z): No disagreement on the content. One point the review leaves implicit: admissibility is stated as
E[ΔM_i | ℱ_i] = 0 plus unconditional L²-orthogonality of ΔM_i to every increment I_i U, not as
Definition 3.3's conditional identities E_i[ΔM ΔWᵀ] = 0, E_i[ΔM (∫aΔÑ)ᵀ] = 0. The two agree
when I_i(1_A U) = 1_A I_i U for A ∈ ℱ_i, which holds at the genuine Lévy drivers
(levyL2GridDriversEnl) but is not a field of an abstract HGridDrivers; so the record means the
paper's M-admissibility relative to the genuine drivers. With that, faithful with representation
choices (scalar coordinate, combined integrand in H, invariants bundled).
