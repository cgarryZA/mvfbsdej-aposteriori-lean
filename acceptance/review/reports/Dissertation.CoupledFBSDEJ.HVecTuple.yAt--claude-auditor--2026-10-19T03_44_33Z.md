### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.yAt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 38a6aa6843ed8bbbbaafee8b00696404 (pl-fp-v1:8ce67af369e8f479bc44d609b2801b8acabc993715ce17f17efa77ead24a1d04)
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
HVecTuple.yAt.  By its name, the backward value component of the grid tuple at node i:
yAt i = Y_i : Omega -> R^m, i = 0..N.  Faithful iff it returns exactly the Y component at the
index i (no shift), with values in R^m with the Euclidean norm, for every node 0 <= i <= N
(including Y_N, used in r_T^Y and in Dpi).
Comparison (verdict recorded 2026-10-19T03:43:41Z):
Lean (HVecNodeState.lean:83): yAt k ω = toLp 2 (fun c => (Θ.bwd c).Y k ω) : EuclideanSpace ℝ (Fin m),
k : Fin (N+1).
* exactly Y_k ∈ ℝ^m at node k, every node 0..N, Euclidean norm.  Matches.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:43:50Z): none
