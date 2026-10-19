### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HBackwardData.Z
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 3525679aca8388cdd102f2ea04e38570 (pl-fp-v1:a08a8a7a94aaf8cd7f9c31b45e77edd976662d21681515e2177d6d4a8b7d6c9d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:40Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:25Z):
Reading of def:Dissertation.CoupledFBSDEJ.HBackwardData.Z.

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

Paper notion: the Brownian integrand Z = (Z_i)_{i<N}, Z_i in R^{m x d} with Frobenius norm,
F_{t_i}-measurable, square integrable; enters as Z_i Delta W_i. Faithful field: per grid
index an R^{m x d}-valued random variable (or an isometric coordinate form, e.g. m rows in
Euclidean R^d with l2 product), with the Frobenius norm being the one charged by Dpi.
Defined for i < N; values at i >= N unused.
Comparison (verdict recorded 2026-10-19T03:39:32Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HBackwardData.Z (HGridHalves.lean:156-157).
Lean: Z : Fin N → Ω → H, the integrand of one backward coordinate; at the Lévy drivers
H = ℝᵈ ⊕₂ L²(ν) and Z_i = (row c of the paper's Z_i, coordinate c of U_i). Against my
reading: per grid index i < N a random element of an isometric coordinate form of the
paper's integrand space: the family over c, through integrandCoordEquiv (zuAt), is
(Z_i, U_i) ∈ ℝ^{m×d} ⊕₂ L²(ν;ℝᵐ) with |Z|_F² + ‖U‖² = Σ_c ‖Z^c‖² (norm_zuAt_sub_sq). So this
"Z" carries both the Brownian and the jump integrand of coordinate c; the energies split by
the product components (eZ, eU). Verdict: faithful with representation choices.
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
