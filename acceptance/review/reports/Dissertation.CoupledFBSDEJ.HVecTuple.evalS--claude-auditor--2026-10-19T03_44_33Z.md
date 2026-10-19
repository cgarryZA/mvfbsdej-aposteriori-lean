### B:abstract, B:app:wp, B:cor:uniq, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.evalS
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 24c716c97fbdc7cb1df6c0cbcd005f36 (pl-fp-v1:c117454e7025ef06c1e3f624f79cefe858e402ab90e142c041e88ef99c57155d)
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
HVecTuple.evalS.  "S" is not a symbol of the paper; by analogy with evalF / evalG it is the
evaluation along the tuple of a coefficient (or coefficient package) at node i.  Plausible
readings and what each must be:
 (a) sigma (diffusion):  sigma_i = sigma(t_i, X_i, Y_i, Z_i, U_i, mu_i) in R^{n x d};
 (b) the forward "state" coefficients (b_i, sigma_i, h_i) jointly, with
     h_i = h(t_i, X_i, Y_i, Z_i, U_i, . , mu_i) in L^2(nu; R^n);
 (c) a generic coefficient-evaluation helper psi(t_i, Theta_i, mu_i) used for b, sigma, h, f.
In every case faithful iff: time t_i = i*T/N, point = node state (X_i,Y_i,Z_i,U_i)(omega),
law = mu_i = Law(X_i,Y_i,Z_i,U_i) on H under P (the tuple's own law), the model's
deterministic Borel coefficient maps, and for i < N.  The jump coefficient must be read as an
L^2(nu;R^n) element (h(t,theta,mu)(e) = h(t,theta,e,mu)), not pointwise in e without
the L^2(nu) structure.
Comparison (verdict recorded 2026-10-19T03:43:41Z):
Lean (HVecFollows.lean:127): evalS Θ C T i a ω =
  integrandCoordEquiv ν (Fin n) (Fin d) (toLp 2 (C.σ t_i Θ_i μ_i, C.h t_i Θ_i μ_i)) a
  ∈ ℝ^d ⊕₂ L²(ν),  with t_i = gridPt T N i, Θ_i = nodeState i ω, μ_i = lawP2 μ (nodeState i).
My reading listed three possible meanings; it is (b): the forward stochastic coefficients
(σ, h) jointly, read per forward coordinate a as the pair (row a of σ, coordinate a of h).
* integrandCoordEquiv (TupleCoords.lean:214) is (rowsEquiv, lpPiEquiv) followed by the zip:
  (z,u) ↦ (z_{k·}, u_k)_k, with lpCoord k u = e ↦ u(e)_k; a linear isometry for the L² product
  norms.  So coordinate a is (σ_{a·}(t_i,Θ_i,μ_i), h_a(t_i,Θ_i,·,μ_i)).
* the per-coordinate forward increment I_i(σ_{a·}, h_a) of the Lévy step is
  ∑_j σ_{aj} ΔW^j_i + ∫ h_a dÑ_i (levyCellMap), i.e. coordinate a of σ_i ΔW_i + ∫ h_i dÑ_i.
  Matches (3.1)/(3.8).
* time t_i, node state, own full-tuple law, the model's σ (values in ℝ^{n×d} with the Frobenius
  norm, EuclideanSpace on index pairs) and h (values in L²(ν;ℝ^n)): all as in my reading; h is
  read as an L²(ν) element.  The law junk branch is unreachable (nodeState MemLp).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. The pair (σ_i, h_i) ∈ ℝ^{n×d} ⊕₂ L²(ν;ℝ^n) is stored per forward coordinate a as
   (σ_{a·}, h_a) ∈ ℝ^d ⊕₂ L²(ν) through the linear isometry integrandCoordEquiv; the
   per-coordinate cell increment ∑_j σ_{aj}ΔW^j + ∫ h_a dÑ is coordinate a of σΔW + ∫ h dÑ, so
   nothing is lost.
2. ℝ^{n×d} is EuclideanSpace on Fin n × Fin d (its norm is the Frobenius norm).
3. lawP2 junk branch unreachable (nodeState MemLp); TupleH's max norm does not affect point or law.
4. T explicit; tied to the drivers' step T/N in the propositions.
Disagreements with the author's review (shown 2026-10-19T03:43:50Z): none
