### B:abstract, B:app:wp, B:cor:uniq, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-equiv, B:intro:equiv, B:prop:discerr, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 82075c87768a18b90000000000000000 (pl-fp-v1:55cfbfe60795d815bf3eeb931353fb4c3cd1764c7fdd07f3d4e2c90ab2847615)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:40Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:09Z):
Reading of def:Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme.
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

Paper notion: the backward Euler equation (B:eq:dbwd) for the backward data:
for every i < N, almost surely,
  Y_{i+1} - Y_i = -f_i tau + Z_i Delta W_i + int_E U_i Delta N~_i + (M_{i+1} - M_i),
and the terminal condition Y_N = g (= g(X_N, Law X_N)) a.s.
Faithful Lean predicate: exactly these equalities (a.s. or as L2-classes), using the drivers'
genuine step size tau and increment map (Z,U) -> Z Delta W_i + int U Delta N~_i at step i;
for all i < N (not a subset of steps), and the terminal condition at N. Whether M_0 = 0 /
admissibility / adaptedness are part of it or carried separately must be checked against
how propositions use it (if IsScheme is meant to say "solves (3.2)" on the solution space
S_pi, the missing membership conditions must be supplied elsewhere). Sign conventions:
-f_i tau on the right-hand side; +Delta M_i.
Comparison (verdict recorded 2026-10-19T03:39:01Z):
Lean context read (Dissertation/CoupledFBSDEJ/HGridHalves.lean:133-247, HGridTuple.lean:62-74,
HGridVector.lean:61-93, Aposteriori/HVecFollows.lean:123-151, Aposteriori/HVecNodeState.lean,
OneStep/L2IncrementStep.lean, and the uses in PaperSpec/B/Sec4.lean). The vector tuple is a
family of scalar coordinate halves over common drivers D : HGridDrivers μ N H; at the Lévy
drivers H = ℝᵈ ⊕₂ L²(ν) (LevyL2Integrand) and the integrand of backward coordinate c is
(row c of Z, coordinate c of U), of forward coordinate a is (row a of σ, coordinate a of h),
identified isometrically by integrandCoordEquiv (nodeState/zuAt). The Section 4 propositions
use D = levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ (hτ : 0 < T/N) N and add, beside IsScheme,
Follows C T and X_0 = ξ₀ a.e. as separate hypotheses.

Comparison for def:Dissertation.CoupledFBSDEJ.HBackwardData.IsScheme (HGridHalves.lean:242-247).
Lean: backward : ∀ i : Fin N, Y_{i+1} =ᵐ Y_i − τ f_i + incrFun_i(Zv_i) + (M_{i+1} − M_i);
terminal : Y_N =ᵐ g.
Against my reading: exactly the backward Euler step ΔY_i = −f_i τ + Z_iΔW_i + ∫U_iΔÑ_i + ΔM_i
(signs match) for every i < N, a.s., with the drivers' τ and step increment (incrFun is an
ℱ_{i+1}-measurable representative a.e. equal to I_i(Zv_i), harmless), and the terminal
condition Y_N = g a.s. (with Follows, g = g(X_N, Law X_N)). M_0 = 0 and admissibility are
fields of HBackwardData, as my reading allowed. Coordinatewise (one backward coordinate).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Stated for one scalar backward coordinate (the vector relation is the family over c in
HVecTuple.IsScheme); the stochastic increment enters through an ℱ_{i+1}-measurable
representative of I_i(Zv_i), equal a.e. to Z_{c·}ΔW_i + ∫U_cΔÑ_i at the Lévy drivers;
equalities a.e. The terminal value g is linked to g(X_N, Law X_N) by Follows. No change of
meaning.
Disagreements with the author's review (shown 2026-10-19T03:42:30Z): No disagreement: the review's reading Y_{i+1} = Y_i − τ f_i + I_i Z_i + ΔM_i, Y_N = g a.s. is the
Lean (the increment entering through its ℱ_{i+1}-measurable representative incrFun, a.e. equal
to I_i Zv_i). Classified "faithful with representation choices" for the scalar-coordinate form.
