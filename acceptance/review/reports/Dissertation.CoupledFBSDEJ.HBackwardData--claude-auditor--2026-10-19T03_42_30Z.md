### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HBackwardData
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7c4cbbc20569f9c20000000000000000 (pl-fp-v1:2ca1baeaf741ce34fa5b75407ed37cd776a0282d5b33f2cee4628855f9003de4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:42:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:30:09Z):
Reading of def:Dissertation.CoupledFBSDEJ.HBackwardData.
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

Paper notion: the backward part of a discrete tuple and its scheme data: the value process
(Y_i)_{i<=N} in R^m, Brownian integrand (Z_i)_{i<N} in R^{m x d}, jump integrand
(U_i)_{i<N} in L2(nu;R^m), orthogonal martingale (M_i)_{i<=N} in R^m, the driver values
f_i (in R^m, i<N) and the terminal value g (in R^m, i.e. g(X_N,Law X_N)).
Faithful Lean structure: a record whose fields have exactly these types as random
variables (functions Omega -> space, indexed by grid index), with Z,U possibly combined into
one integrand field in the integrand Hilbert space (via an isometric coordinate
identification). A bare data record carries no invariants (adaptedness, integrability,
admissibility, the scheme equation belong to separate predicates); it is faithful as a
container iff each field's type is the paper's (correct target spaces with the paper's
norms) and nothing paper-relevant is missing that the propositions cannot otherwise supply.
Index ranges: fields over all naturals with junk beyond N are harmless if only i<=N (i<N for
Z,U,f) is used.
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

Comparison for def:Dissertation.CoupledFBSDEJ.HBackwardData (HGridHalves.lean:150-180).
Lean fields: Y : Fin (N+1) → Ω → ℝ; Z : Fin N → Ω → H; M : Fin (N+1) → Ω → ℝ;
f : Fin N → Ω → ℝ; g : Ω → ℝ; MemLp 2 of all; Y_i, M_i strongly measurable for ℱ_i, Z_i, f_i
for ℱ_i (i < N), g for ℱ_N; M_0 = 0 a.e.; E[M_{i+1} − M_i | ℱ_i] = 0; and
⟪I_i U, M_{i+1} − M_i⟫_{L²} = 0 for every square-integrable ℱ_i-measurable integrand U.
Against my reading:
- Types/index ranges: Y, M on i ≤ N, Z, f on i < N, terminal g: match. Values are those of ONE
  backward coordinate (scalar), and Z is the combined integrand in H (at the Lévy drivers the
  pair (Z_{c·}, U_c) in ℝᵈ ⊕₂ L²(ν), isometric to the paper's channels by integrandCoordEquiv):
  the vector backward data (Y,Z,U,M) ∈ ℝᵐ × ℝ^{m×d} × L²(ν;ℝᵐ) × ℝᵐ is the family over
  c : Fin m (HVecTuple.bwd), as in my reading's allowed coordinate form.
- Invariants of 𝒮_π are built in rather than carried separately: square integrability,
  adaptedness, M_0 = 0, and admissibility. Admissibility: the paper's E_i[ΔM_i] = 0 is M_mart;
  E_i[ΔM_i ΔW_iᵀ] = 0 and E_i[ΔM_i (∫ a ΔÑ_i)ᵀ] = 0 for all F_{t_i}-measurable a are, at the
  genuine drivers (where I_i(1_A U) = 1_A I_i U), equivalent to the unconditional orthogonality
  M_orth to every increment I_i U (test U = 1_A·(e_j,0), 1_A·(0,a_l); conversely by
  conditioning), coordinatewise for each c. Faithful at the genuine drivers.
- f, g are data (driver and terminal values), linked to the coefficients by Follows: as in my
  reading.
Representation choices: scalar coordinate halves; combined Brownian–jump integrand in H; the
𝒮_π invariants bundled; adaptedness as strong measurability for the (augmented) node
σ-algebras; admissibility in its unconditional-orthogonality form (equivalent at the Lévy
drivers). Its meaning is relative to D, faithful when D is the genuine grid drivers.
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
Disagreements with the author's review (shown 2026-10-19T03:42:20Z): No disagreement on the content. One point the review leaves implicit: admissibility is stated as
E[ΔM_i | ℱ_i] = 0 plus unconditional L²-orthogonality of ΔM_i to every increment I_i U, not as
Definition 3.3's conditional identities E_i[ΔM ΔWᵀ] = 0, E_i[ΔM (∫aΔÑ)ᵀ] = 0. The two agree
when I_i(1_A U) = 1_A I_i U for A ∈ ℱ_i, which holds at the genuine Lévy drivers
(levyL2GridDriversEnl) but is not a field of an abstract HGridDrivers; so the record means the
paper's M-admissibility relative to the genuine drivers. With that, faithful with representation
choices (scalar coordinate, combined integrand in H, invariants bundled).
