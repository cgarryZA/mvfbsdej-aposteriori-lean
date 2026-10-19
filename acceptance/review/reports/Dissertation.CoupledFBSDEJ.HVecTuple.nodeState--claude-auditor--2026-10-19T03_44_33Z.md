### B:abstract, B:app:wp, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.nodeState
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d22a7a1d0d27c7cd7cc8952d2d30280c (pl-fp-v1:ba8be3ae2ad836a71b7cb18fef9edbf135480d94119645812d84a4b5a23ee445)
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
HVecTuple.nodeState.  By its name, the node state Theta_i = (X_i, Y_i, Z_i, U_i) in
H = R^n x R^m x R^{m x d} x L^2(nu; R^m) at node i, as a random variable omega -> H; the
argument at which the interior coefficients are evaluated and whose law mu_i = Law(Theta_i)
is the coefficient law input.  Faithful iff: it is exactly the 4-tuple of the components at the
SAME index i and the same omega (no shift i vs i+1, no M component), with the product norm
of H being the Euclidean/Frobenius/L^2(nu) norms (or any norm whose W_2 matches the paper's
Lemma 2.3 synchronous-coupling bound W_2(mu,mu')^2 <= E[|dX|^2+|dY|^2+|dZ|_F^2+||dU||^2];
an L^2 product norm sum of squares is the paper's, a sup/L^1 product norm would change W_2).
Defined for i < N; values at i >= N (where Z, U do not exist) must not be used by propositions.
Comparison (verdict recorded 2026-10-19T03:43:41Z):
Lean (HVecNodeState.lean:93): nodeState i ω = (xAt i.castSucc ω, yAt i.castSucc ω,
(zuAt i ω).fst, (zuAt i ω).snd) : TupleH ν n m d = ℝ^n × ℝ^m × ℝ^{m×d} × L²(ν;ℝ^m).
* same index i for all four channels (castSucc is the same node), same ω, M excluded.  Matches.
* defined for i : Fin N only (Z, U exist only for i < N).  Matches.
* the channels: X_i, Y_i ∈ Euclidean spaces, Z_i ∈ EuclideanSpace on Fin m × Fin d (Frobenius),
  U_i ∈ Lp (EuclideanSpace ℝ (Fin m)) 2 ν.  Matches.
* the norm of TupleH: TupleH is the Lean product (WellPosedness/Assumptions.lean:196), whose
  norm is the max of the four channel norms, not the paper's Hilbert norm (my reading flagged
  this: "a sup/L^1 product norm would change W_2").  For nodeState itself only the point matters,
  and its law does not depend on the norm.  The repository keeps both W2's: w2P on TupleH (max
  norm) and w2H (Hilbert norm, via TupleL2), and proves Lemma 2.6 at the node for the Hilbert
  W2 (w2H_nodeState_sq_le) with channelSq = the paper's |δX|²+|δY|²+|δZ|²_F+‖δU‖².  Whether the
  assumptions using w2P are faithful is a matter for those units, not for nodeState.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. TupleH is a Lean product type, normed by the max of the channel norms rather than the paper's
   Hilbert norm; the point Θ_i and its law do not depend on the norm (the paper's squared Hilbert
   norm is channelSq, and the Hilbert-norm W2 is w2H).
2. (Z_i, U_i) is reassembled from the per-coordinate integrands by the linear isometry
   integrandCoordEquiv⁻¹; ℝ^{m×d} is EuclideanSpace on index pairs (Frobenius norm).
Disagreements with the author's review (shown 2026-10-19T03:43:50Z): Minor omission rather than a disagreement: the review says nodeState i ∈ H, but the Lean type
TupleH is a product normed by the max of the channel norms, not by the paper's Hilbert norm. For
nodeState this does no harm, because the point and its law do not depend on the norm. The review
should still record it, since W2 distances computed on TupleH (w2P) differ from the paper's
Hilbert-norm W2 (w2H) by up to a factor 2.
