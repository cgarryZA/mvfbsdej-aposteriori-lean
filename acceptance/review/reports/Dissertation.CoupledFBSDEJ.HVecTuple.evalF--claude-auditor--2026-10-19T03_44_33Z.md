### B:abstract, B:app:wp, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.evalF
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 4513e8fea32b2586a6d07a039a85f2e2 (pl-fp-v1:49e2d3daa158e5cfbd3a3665b51d7f7f5cdfde9237eb335120e6cbeb1c1497a5)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:44:33Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:31:16Z):
Context common to the HVecTuple units (my reading, before seeing any Lean).

Paper notions (body.tex §2.1-2.3, §3, Def. 3.5 B:def:Epi, appendix C B:prop:lawbridge):
* Uniform grid pi = {t_i := i*tau}_{i=0}^N, tau = T/N.
* A grid tuple Theta = (X, Y, Z, U, M): X_i in R^n and Y_i in R^m, M_i in R^m for i <= N;
  Z_i in R^{m x d} and U_i in L^2(nu; R^m) for i < N; each F_{t_i}-measurable and square
  integrable (S_pi spaces).  The state space of the interior coefficients is the Hilbert
  product H := R^n x R^m x R^{m x d} x L^2(nu; R^m) (Euclidean norms, Frobenius on matrices,
  L^2(nu) norm on the jump integrand).
* The node state is Theta_i = (X_i, Y_i, Z_i, U_i) in H (M is NOT part of the coefficient
  input and NOT part of the law), with its own full-tuple law mu_i := Law(X_i,Y_i,Z_i,U_i)
  in P_2(H) under P.  Interior laws exist only for i < N (appendix C: "the interior-tuple law
  mu_i is likewise defined only for i < N; at the terminal node the sole law argument is
  Law(X_N) in g").
* Coefficients evaluated along a tuple at node i (Def 3.5 and display after (3.2)):
     psi_i := psi(t_i, X_i, Y_i, Z_i, U_i, mu_i), psi in {b, sigma, f},
     h_i(e) := h(t_i, X_i, Y_i, Z_i, U_i, e, mu_i)  (an L^2(nu;R^n)-valued element),
  i.e. the fixed pointwise Borel representative evaluated at the node t_i (Convention 3.1),
  at the tuple's OWN law (candidate's law for the candidate, exact law for the exact tuple).
* Terminal datum along a tuple: g(X_N, Law(X_N)), law of the STATE X_N only, in P_2(R^n).
* Forward step of the tuple's own coefficients:  b_i tau + sigma_i DeltaW_i +
  int_E h_i DeltaNtilde_i  (used in C^X of (3.8) and the auxiliary tuple (5.?)).

A faithful Lean family must therefore: use t_i = i*T/N (not a different node), take the law of
the 4-tuple (X_i,Y_i,Z_i,U_i) on H (not of X_i alone, not including M), under the base
probability P, use the tuple's own law (diagonal input, Def. 2.1), use Law(X_N) on R^n for g,
and use the deterministic Borel coefficient maps given by the model.  Representation choices
that are harmless: packaging (Z,U) together as one Hilbert component (zu), EuclideanSpace /
Matrix-with-Frobenius-norm / Lp types for the components, indexing by Nat or Fin with values
at out-of-range indices that are never read by the propositions.

Specific to this unit:
HVecTuple.evalF.  By its name, the backward driver f evaluated along a grid tuple at node i:
  evalF i = f(t_i, X_i, Y_i, Z_i, U_i, mu_i)  in R^m,  mu_i = Law(X_i,Y_i,Z_i,U_i) in P_2(H),
as a random variable (function of omega), for i < N.  This is \ap f_i in C^Y of (3.9) when the
tuple is the candidate, and f_i of (3.2) when it is the exact solution.  Faithful iff: the time
argument is the grid node t_i = i*T/N; the point argument is the node state (X_i,Y_i,Z_i,U_i)
at the same omega; the law argument is the full-tuple law of the same node under P (the
tuple's own law, not a fixed/external law, not Law(X_i) unless the state-law specialisation is
explicitly intended); the map f is the model's deterministic coefficient
f : [0,T] x H x P_2(H) -> R^m.  Values at i >= N are irrelevant if never used.
Comparison (verdict recorded 2026-10-19T03:43:40Z):
Lean (Aposteriori/HVecFollows.lean:135):
  evalF Θ C T i c ω = C.f (gridPt T N i) (Θ.nodeState i ω) (lawP2 μ (Θ.nodeState i)) c,
  i : Fin N, c : Fin m.
Item-by-item against my reading:
* time: gridPt T N i = i * (T/N) (Aposteriori/Grid.lean:36) = t_i.  Matches.  In every
  proposition the drivers have step T/N (levyL2GridDriversEnl ... hτ : 0 < T/N gives
  gridNode (T/N) i = i*(T/N), or the abstract-driver statements assume D.τ = T/N), so the
  coefficient node and the driver cell agree.
* point: nodeState i ω = (X_i, Y_i, Z_i, U_i)(ω) at the same index and the same ω (castSucc for
  X, Y), M excluded.  Matches.
* law: lawP2 μ (nodeState i) = μ.map (nodeState i) because nodeState i is MemLp
  (HVecNodeState.memLp_nodeState), so the Dirac junk branch of lawP2 is never taken.  This is
  the full-tuple law of the tuple's own node state under the probability μ (the paper's
  diagonal input, Def 2.1).  Matches.
* coefficient: C.f : ℝ → TupleH → P2 TupleH → ℝ^m is the model's driver (Coeffs.f).  Matches.
* index range i < N only.  Matches (interior laws exist only for i < N, appendix C).
Representation choices: the c-th coordinate of f instead of the vector (the vector model is
stored coordinatewise; Follows equates each coordinate); TupleH carries the max of the channel
norms, which does not affect the point or the law (the measure P.map Θ does not depend on the
norm); T is a parameter of the definition, tied to the drivers' step in the propositions.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. Coordinatewise output: evalF returns the coordinate c of f(t_i, Θ_i, Law Θ_i) ∈ ℝ^m; the vector
   tuple is stored as m scalar backward halves and Follows equates each coordinate, so the vector
   identity f_i = f(t_i, Θ_i, μ_i) is exactly the conjunction over c.
2. lawP2 is total with a Dirac junk value off L²; nodeState i is always MemLp (memLp_nodeState),
   so the value is the genuine law μ.map Θ_i.
3. TupleH is a Lean product with the max norm; neither the point Θ_i nor its law depends on the
   norm.
4. The horizon T is an explicit argument; the propositions use drivers of step T/N
   (levyL2GridDriversEnl with hτ : 0 < T/N, or the hypothesis D.τ = T/N), so t_i is the left end
   of the driver cell.
Disagreements with the author's review (shown 2026-10-19T03:43:50Z): none
