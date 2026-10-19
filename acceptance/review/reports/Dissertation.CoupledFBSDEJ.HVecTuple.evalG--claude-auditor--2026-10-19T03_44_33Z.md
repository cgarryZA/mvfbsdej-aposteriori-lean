### B:abstract, B:app:wp, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.evalG
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 5089895a4a82d11d9ef6bc86cdebae16 (pl-fp-v1:fe7de5aacfecfba1f6902740435fb1d218c6162e07e82cd38d2ab68f0a116b10)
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
HVecTuple.evalG.  By its name, the terminal datum evaluated along a tuple:
  evalG = g(X_N, Law(X_N)) in R^m (random variable),
with Law(X_N) in P_2(R^n) the law under P of the state component at the LAST node N only
(not the full tuple law; Z_N, U_N do not exist).  This is the g-term of r_T^Y in (3.7) for the
candidate and the terminal condition of (3.2) for the exact solution.  Faithful iff it evaluates
the model's g : R^n x P_2(R^n) -> R^m at (X_N(omega), Law(X_N)) with N the number of steps of
the grid (the terminal node t_N = T).  If instead it is a generic "evaluate g at node i" it
must be used only at i = N.
Comparison (verdict recorded 2026-10-19T03:43:41Z):
Lean (HVecFollows.lean:139): evalG Θ C c ω = C.g (Θ.xAt (Fin.last N) ω) (lawP2 μ (Θ.xAt (Fin.last N))) c.
* point: X_N(ω) ∈ ℝ^n (xAt at the last node).  Matches.
* law: lawP2 μ (X_N) = μ.map X_N on EuclideanSpace ℝ (Fin n) (X_N is MemLp, memLp_xAt), the law of
  the STATE at the terminal node only, not of the full tuple.  Matches (§3, (3.2), Def 3.9).
* coefficient: Coeffs.g : ℝ^n → P2 ℝ^n → ℝ^m.  Matches.
* N = number of steps (Fin.last N is node N, t_N = T).  Matches.
Representation choices: coordinate c of g; junk branch of lawP2 unreachable.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. Coordinatewise output (coordinate c of g(X_N, Law X_N) ∈ ℝ^m); Follows equates every
   coordinate, so the vector identity is the conjunction over c.
2. lawP2 junk (Dirac at 0 off L²) is unreachable: X_N is MemLp (HVecTuple.memLp_xAt), so the law is
   μ.map X_N.
Disagreements with the author's review (shown 2026-10-19T03:43:50Z): none
