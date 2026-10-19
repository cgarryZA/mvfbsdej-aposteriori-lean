### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.zuAt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a0a7a0d581d9df5628429fb75e6dc5f0 (pl-fp-v1:7360541e829975c4ab28b1534cf94a929e4e56a5f40cb81376edba00e9f47b0c)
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
HVecTuple.zuAt.  By its name, the martingale-integrand pair at node i:
zuAt i = (Z_i, U_i) : Omega -> R^{m x d} x L^2(nu; R^m), for i < N.  Faithful iff: Z_i is an
m x d real matrix with the Frobenius norm (|Z|_F), U_i an element of L^2(nu; R^m) (the
Bochner/Lp space of nu-square-integrable R^m-valued functions on the mark space, with
nu-a.e. classes), at the same index i; the pair carries the product norm whose square is
|Z|_F^2 + ||U||^2_{L^2(nu)} (needed for the channel energies of Dpi and the W_2 coupling).
Only i < N is used.  If U is represented by a function E -> R^m rather than an L^2 class, the
propositions must impose square-integrability and the a.e. identification must not matter.
Comparison (verdict recorded 2026-10-19T03:43:41Z):
Lean (HVecNodeState.lean:87): zuAt i ω = (integrandCoordEquiv ν (Fin m) (Fin d)).symm
  (toLp 2 fun c => (Θ.bwd c).Z i ω) : WithLp 2 (EuclideanSpace ℝ (Fin m × Fin d) ×
  Lp (EuclideanSpace ℝ (Fin m)) 2 ν),  i : Fin N.
* integrandCoordEquiv (TupleCoords.lean:214) is the linear isometry (z,u) ↦ (z_{k·}, u_k)_k built
  from rowsEquiv (rows of an array) and lpPiEquiv (coordinates e ↦ u(e)_k of L²(ν;ℝ^m)); its inverse
  assembles Z_i with rows Z_{c·,i} and U_i with coordinates U_{c,i}.  So zuAt i = (Z_i, U_i).
* Z_i ∈ ℝ^{m×d} with the Frobenius norm (EuclideanSpace on index pairs); U_i an L²(ν;ℝ^m) class
  (a.e. identification, as in the paper's Hilbert space).  WithLp 2 gives the product norm with
  square |Z|²_F + ‖U‖² (norm_zuAt_sub_sq).  Only i < N.  Matches.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. (Z_i, U_i) is reassembled from the per-backward-coordinate integrands (Z_{c·,i}, U_{c,i}) by
   the inverse of the linear isometry integrandCoordEquiv; nothing is lost.
2. ℝ^{m×d} is EuclideanSpace ℝ (Fin m × Fin d), whose norm is the Frobenius norm.
Disagreements with the author's review (shown 2026-10-19T03:43:51Z): none
