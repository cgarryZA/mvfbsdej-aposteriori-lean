### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Dpi, B:def:Epi, B:def:incr-adm, B:discussion, B:eq:Dpi, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:fig:inventory-components, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:lem:kw, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec3:kw-unique, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec9:second-moments, B:sec:deepsolver, B:sec:scheme, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HGridDrivers
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 7c9504389d37cf6f0000000000000000 (pl-fp-v1:b5980635f13aa04b1ec9385961558b3bb8eac924ba44e61650088a9fc0c016fa)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:43:10Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:13Z):
Reading of def:Dissertation.CoupledFBSDEJ.HGridDrivers.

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

Paper notion: the discrete driving noise of the scheme on the uniform grid: step tau = T/N;
the node filtration (F_{t_i})_{i<=N} (increasing sub-sigma-algebras of the enlarged
basis); and at each step i the increment map sending an F_{t_i}-measurable square-integrable
integrand (Z,U) in R^{m x d} x L2(nu;R^m) (Hilbert product) to Z Delta W_i +
int_E U Delta N~_i in L2(Omega, F_{t_{i+1}}; R^m), satisfying Definition 3.2's conditional
identities (centred, isometry with factor tau, Brownian-jump orthogonality), and linear.
Faithful Lean structure: a record of (tau, filtration indexed by grid nodes, per-step
increment map on the integrand space). As a bare record it may carry no invariants; then
faithfulness of propositions requires that they instantiate it with the genuine Levy grid
drivers (levyL2GridDriversEnl) or impose Definition 3.2's identities as hypotheses (the
paper's Definition 3.2 is stated as properties of the genuine increments; an abstract
record satisfying them is a broader setting, harmless only if the genuine drivers are an
instance). Check: tau > 0, filtration monotone, increment F_{t_{i+1}}-measurable.
Comparison (verdict recorded 2026-10-19T03:40:30Z):
Comparison for def:Dissertation.CoupledFBSDEJ.HGridDrivers (HGridTuple.lean:62-74), with
L2IncrementStep (OneStep/L2IncrementStep.lean).
Lean: ℱ : Fin (N+1) → MeasurableSpace Ω, ℱ i ≤ mΩ, Monotone ℱ; τ : ℝ, 0 < τ;
step i : L2IncrementStep μ H (ℱ i) (ℱ (i+1)) τ, i.e. a continuous linear map I from
lpMeas H (ℱ i) 2 μ to L²(μ) with ‖I U‖² = τ ‖U‖², ⟪A, I U⟫ = 0 for every L² ℱ_i-measurable real
A, and I U ∈ L²(ℱ_{i+1}).
Against my reading: the record has the expected parts (step, node filtration, per-step
increment map, linear, F_{t_{i+1}}-measurable, centred and orthogonal to the past, isometric
with factor τ). As my reading anticipated, it is an abstract interface: the step need not be a
Brownian/compensated-Poisson increment, and its properties are unconditional only. They do
not imply the conditional identities of Definition 3.2 for an abstract step (missing
I(1_A U) = 1_A I(U) for A ∈ F_{t_i}: e.g. mapping an orthonormal basis of the ℱ_i-integrands
to √τ times independent N(0,1) variables independent of ℱ_i satisfies all three fields).
So the Lean notion is broader than the paper's driving increments, which are a specific
instance: levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ (hτ : 0 < T/N) N, the Lévy grid drivers over the
enlarged filtration with τ = T/N. The Section 4 propositions (PaperSpec/B/Sec4.lean) do
instantiate with exactly that, so the breadth is harmless where it is used; a proposition
quantifying over arbitrary HGridDrivers would need separate scrutiny.
Verdict: broader.
Witness: —
Verdict: broader — HGridDrivers is an abstract interface (node σ-algebras, τ > 0, an L²-increment step with the
unconditional isometry ‖IU‖² = τ‖U‖², orthogonality to the past and next-node measurability).
It admits steps that are not Brownian/compensated-Poisson increments and need not satisfy the
conditional identities of Definition 3.2. The paper's drivers are the instance
levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ (hτ : 0 < T/N) N (Lévy driver D, F_0 = 𝒢₀ independent of D,
nodes iτ of the usual augmentation enlJoint, step = genuine cell increment), which is the
instantiation used by the Section 4 propositions.
Disagreements with the author's review (shown 2026-10-19T03:43:03Z): Disagreement in classification. The review calls HGridDrivers "the uniform grid with its
filtration and its one-step integrals", implicitly identifying it with the paper's object. It is
an abstract interface: the step is any L2IncrementStep (continuous linear, ‖IU‖² = τ‖U‖²,
orthogonal to L²(ℱ_i), ℱ_{i+1}-measurable), which admits non-Brownian/Poisson steps and does not
imply Definition 3.3's conditional identities (no module property I(1_A U) = 1_A I U). It is
therefore broader than the paper's driving increments; the paper's object is the instance
levyL2GridDriversEnl 𝒢₀ D h𝒢₀ hind₀ (hτ : 0 < T/N) N, which is what the Section 4 propositions
use. The review should record that the meaning of every structure over D (HBackwardData's
admissibility in particular) is the paper's only at that instance.
