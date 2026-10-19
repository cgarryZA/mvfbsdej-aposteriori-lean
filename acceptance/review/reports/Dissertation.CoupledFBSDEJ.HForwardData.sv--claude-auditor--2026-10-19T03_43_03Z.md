### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HForwardData.sv
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9500a6933a2b84538a4a015745b6b8bf (pl-fp-v1:78677e56f26b7c902f51481b259571a2ac9ecf9eb3eb7300b6a393e0fb61a462)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:03Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:42Z):
Reading of def:Dissertation.CoupledFBSDEJ.HForwardData.sv.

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

Paper notion (name suggests the jump coefficient or the combined forward integrand): the
jump-coefficient values h_i = h(t_i, Theta_i, ., mu_i) in L2(nu;R^n), i < N, entering as
int_E h_i Delta N~_i; or the pair (sigma_i, h_i) in R^{n x d} x L2(nu;R^n) with the l2
product norm. Faithful field: per grid index a random element of that space with norms
isometric to the paper's (Euclidean pointwise norm on R^n in L2(nu;R^n); Frobenius on
sigma). Data only.
Comparison (verdict recorded 2026-10-19T03:40:00Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HForwardData.sv (HGridHalves.lean:184-187).
Lean: sv F i = toLpMeas (ℱ_i) (memLp_s i) (adapted_s i), the L²-class of s_i as a
square-integrable ℱ_i-measurable integrand (the input of I_i). Against my reading: the
combined forward integrand (σ_{i,a·}, h_{i,a}) as an element of L²(Ω, F_{t_i}; ℝᵈ ⊕₂ L²(ν));
genuine class, no junk. Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — The field is the combined Brownian-jump integrand of one coordinate, in H (at the Lévy drivers
ℝᵈ ⊕₂ L²(ν) with the L² product norm): (row c of Z, coordinate c of U) for a backward
coordinate, (row a of σ, coordinate a of h) for a forward one. The paper's matrix and
L²(ν;ℝᵐ)-valued channels are recovered isometrically by integrandCoordEquiv over the
coordinates, the Frobenius and L²(ν) energies being the first and second components.
No change of meaning.
Disagreements with the author's review (shown 2026-10-19T03:42:46Z): No disagreement on the content. The review describes the forward coordinate half and the Euler
step correctly. Two remarks: the initial condition X_0 = ξ₀ is not part of HForwardData.IsScheme
(the Section 4 propositions impose it separately, which is correct); and I classify these units
"faithful with representation choices" (scalar coordinate; σ and h carried together as the
combined forward integrand s ∈ H).
