### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HBackwardData.Zv
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 4bbeff889005f5bb4989f30779f36b2b (pl-fp-v1:4366299d75e1e8a050bee21c9af9f7f83de10d93a5a7d96953d8bfc6bbf34a64)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:40Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:25Z):
Reading of def:Dissertation.CoupledFBSDEJ.HBackwardData.Zv.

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

Paper notion (name suggests the jump integrand, the "vector"/L2(nu)-valued integrand, or the
combined Brownian-jump integrand): the jump integrand U = (U_i)_{i<N},
U_i in L2(nu;R^m), F_{t_i}-measurable, square integrable, entering as int_E U_i Delta N~_i;
or the pair (Z_i,U_i) in the integrand Hilbert space R^{m x d} x L2(nu;R^m) with
||(Z,U)||^2 = |Z|_F^2 + ||U||^2. Faithful field: per grid index a random element of that
space (with norms isometric to the paper's: Euclidean pointwise norm in L2(nu;R^m), l2 product
with Z). Defined for i < N.
Comparison (verdict recorded 2026-10-19T03:39:32Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HBackwardData.Zv (HGridHalves.lean:189-193).
Lean: Zv B i = toLpMeas (ℱ_i) (memLp_Z i) (adapted_Z i) : lpMeas H ℝ (ℱ_i) 2 μ, the L²-class
of the integrand Z_i as a square-integrable ℱ_i-measurable integrand (the input of the step
increment I_i). Against my reading: the combined integrand (Z_{c·}, U_c) of coordinate c at
step i, as an element of L²(Ω, F_{t_i}; ℝᵈ ⊕₂ L²(ν)): matches the alternative of my reading.
The class is the genuine one (no junk: membership is from the record's fields).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — The field is the combined Brownian-jump integrand of one coordinate, in H (at the Lévy drivers
ℝᵈ ⊕₂ L²(ν) with the L² product norm): (row c of Z, coordinate c of U) for a backward
coordinate, (row a of σ, coordinate a of h) for a forward one. The paper's matrix and
L²(ν;ℝᵐ)-valued channels are recovered isometrically by integrandCoordEquiv over the
coordinates, the Frobenius and L²(ν) energies being the first and second components.
No change of meaning.
Disagreements with the author's review (shown 2026-10-19T03:42:31Z): No disagreement. The review describes the field correctly; I classify it as "faithful with
representation choices" because it is one scalar coordinate (or the combined Brownian-jump
integrand of one coordinate) of the paper's vector object, recovered as the family over the
coordinates.
