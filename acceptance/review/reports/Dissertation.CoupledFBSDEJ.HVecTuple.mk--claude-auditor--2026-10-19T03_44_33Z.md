### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.mk
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash a2627fe727b224f20000000000000000 (pl-fp-v1:32f1d989241e1afa461cce3f2a4d8c42afa54b5d9fe99cd9771aa1783527bbf4)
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
HVecTuple.mk.  The constructor of the structure HVecTuple.  The paper object it stands for is a
grid tuple Theta = (X, Y, Z, U[, M]) (S_pi, §3 "Discrete solution space"), or its node-state
part.  A faithful constructor/structure must carry exactly the data of such a tuple: X_i
in R^n and Y_i in R^m for i <= N, Z_i in R^{m x d} and U_i in L^2(nu; R^m) for i < N (possibly
packaged as one component (Z_i, U_i) in R^{m x d} x L^2(nu;R^m)), each a random variable on
Omega.  Adaptedness and square integrability (F_{t_i}-measurable, max_i E|X_i|^2 < inf, etc.)
may be imposed either as structure fields or as hypotheses of the propositions that use the
tuple; if the structure carries NO such constraint, the propositions must impose them (that is
a representation choice, not by itself an error).  Fields must not carry spurious constraints
that exclude tuples the paper admits (e.g. requiring continuity, boundedness, or a
finite-dimensional U).  Extra fields that are derived (nodeState, evaluations) must be
definitional consequences, not free data that can be chosen inconsistently with X, Y, Z, U.
Comparison (verdict recorded 2026-10-19T03:43:41Z):
Lean: HVecTuple.mk (fwd : Fin n → HForwardData D) (bwd : Fin m → HBackwardData D)
(HGridVector.lean:61).  HForwardData = (X, b, s) with MemLp/adaptedness; HBackwardData
(HGridHalves.lean:153) = (Y : Fin (N+1)→Ω→ℝ, Z : Fin N→Ω→H, M : Fin (N+1)→Ω→ℝ, f : Fin N→Ω→ℝ,
g : Ω→ℝ) with MemLp 2, StronglyMeasurable[D.ℱ ·], M_zero (M_0 = 0 a.e.), M_mart
(E[M_{i+1}-M_i | ℱ_i] = 0) and M_orth (⟪I_i U, M_{i+1}-M_i⟫ = 0 for every U ∈ L²(ℱ_i; H)).
Against my reading (data of a grid tuple (X, Y, Z, U, M) of S_π):
* X_i ∈ ℝ^n, Y_i ∈ ℝ^m, M_i ∈ ℝ^m for i ≤ N; Z_i, U_i for i < N: present, coordinatewise; the
  integrand of backward coordinate c is Z_{c,i} ∈ H = ℝ^d ⊕₂ L²(ν), i.e. (row c of Z_i, coordinate
  c of U_i) (zuAt reassembles (Z_i, U_i)).  Matches.
* adaptedness / square integrability: imposed as fields (as allowed by my reading).  Matches S_π.
* admissibility of M (Def 3.3): M_0 = 0, E_i[ΔM_i] = 0 and orthogonality to every increment I_i U
  with U ℱ_i-measurable.  For the Lévy step I_i is local (I_i(1_B U) = 1_B I_i U for B ∈ ℱ_i), so
  the unconditional orthogonality for all U is equivalent to E_i[ΔM ΔW^j] = 0 and
  E_i[ΔM ∫ a dÑ_i] = 0 for every F_{t_i}-measurable a; the repository proves this equivalence
  (Aposteriori/Def33.lean, isAdmissible_iff / isAdmissible_of_hGridTuple).  Matches.
* spurious constraints: none that exclude a paper tuple; U is any L²(ν) class.
* extra fields b, s (forward) and f, g (backward): free coefficient-value slots, not paper data;
  in every PaperSpec/B proposition an HVecTuple is accompanied by Follows C T (slots = evalB,
  evalS, evalF, evalG) or Solves, so they are the paper's derived coefficient values.  Their
  MemLp/adaptedness requirements hold for the evaluations under (2.3) and the Lipschitz bounds
  (follows_following).  The concern in my reading (derived data stored as free data) is real
  at the level of the bare structure, but harmless for the propositions.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. Coordinatewise storage: n forward halves and m backward halves of scalar processes; the
   integrand of backward coordinate c is the pair (Z_{c·,i}, U_{c,i}) ∈ ℝ^d ⊕₂ L²(ν), which is the
   paper's (Z_i, U_i) ∈ ℝ^{m×d} ⊕₂ L²(ν;ℝ^m) under the isometry integrandCoordEquiv.
2. The coefficient values along the tuple (b, s on the forward halves; f, g on the backward
   halves) are stored as free fields; every proposition using HVecTuple pins them by Follows or
   Solves, and the evaluations satisfy the slots' integrability/adaptedness requirements.
3. Admissibility of M is encoded as M_0 = 0, the conditional martingale property and
   unconditional orthogonality to every increment I_i U with U ℱ_i-measurable; for the Lévy
   step (local in ℱ_i) this is equivalent to the conditional identities of Def 3.3
   (Def33.lean, isAdmissible_iff).
4. Adaptedness is exact strong measurability for D.ℱ i; square integrability is MemLp 2.
Disagreements with the author's review (shown 2026-10-19T03:43:50Z): No disagreement with the meaning stated, but the author's review is incomplete on two points that
the faithfulness depends on:
1. The forward halves (fwd a) carry free fields b, s and the backward halves free fields f, g for
   the coefficient values along the tuple. These are not data of the paper's grid tuple, and a
   bare HVecTuple can hold values inconsistent with its state. The structure is faithful only
   because every PaperSpec/B proposition that uses an HVecTuple also imposes Follows C T (or
   Solves), which pins these fields to evalB/evalS/evalF/evalG. The review should record this.
2. Admissibility of M is encoded as M_0 = 0 a.e., E[ΔM_i | ℱ_i] = 0, and unconditional
   orthogonality ⟪I_i U, ΔM_i⟫ = 0 for every ℱ_i-measurable U. This is equivalent to the
   conditional identities of Def 3.3 only because the Lévy step is local
   (Aposteriori/Def33.lean, isAdmissible_iff). For an abstract driver the equivalence can fail,
   and the review should say so.
