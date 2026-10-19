### B:abstract, B:app:wp, B:cor:uniq, B:def:Dc, B:def:Epi, B:discussion, B:eq:dbwd, B:eq:dfwd, B:eq:intro-epi, B:eq:intro-equiv, B:eq:pbwd, B:eq:pfwd, B:intro:equiv, B:lem:contstep, B:lem:freezing-error, B:prop:benchreg, B:prop:discerr, B:prop:lawbridge, B:prop:pert, B:prop:wp-exist, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:lawplugin, B:rem:zfeedback, B:sec4:eff-any-solution, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:lsmc-identities, B:sec8:riccati-ref, B:sec:deepsolver, B:ssec:contmark, B:ssec:fulllaw-setup, B:ssec:infmark, B:ssec:lqinv, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:ssec:sine, B:thm:cont, B:thm:discrete, B:thm:eff, B:thm:rel, B:thm:wp: Dissertation.CoupledFBSDEJ.HVecTuple.fwd
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 08eefc0298356cb571f0283f0258d5ba (pl-fp-v1:7898f7defc0374d224fb662d7a67977f9cf661b98703eacf37323337d78ad53c)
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
HVecTuple.fwd.  By its name, the forward Euler increment of the tuple's own coefficients at
node i:
  fwd i = b_i tau + sigma_i DeltaW_i + int_E h_i DeltaNtilde_i   (in R^n, random variable),
with b_i, sigma_i, h_i evaluated along the tuple at (t_i, Theta_i, mu_i) as in the common
context; DeltaW_i = W_{t_{i+1}} - W_{t_i}; int_E h_i DeltaNtilde_i the compensated-Poisson
cell integral over (t_i, t_{i+1}] of the F_{t_i}-measurable L^2(nu)-valued integrand h_i
(an L^2 limit for sigma-finite nu).  This is the summand of C^X in (3.8) and Delta \au X_i in
(5.4).  Alternatively, "fwd" may be the forward-coefficient package (b, sigma, h) evaluated
along the tuple, or the forward component X itself; then it must equal those paper objects.
Faithful iff: tau = T/N, the same node t_i for the coefficient and for the increments, the
tuple's own full law, the increments on the cell (t_i, t_{i+1}], and the stochastic integral of
the L^2(nu) integrand is the paper's compensated-Poisson integral (centred, with
E_i|int a dNtilde_i|^2 = tau ||a||^2_{L^2(nu)}).
Comparison (verdict recorded 2026-10-19T03:43:41Z):
Lean (CoupledFBSDEJ/HGridVector.lean:64): field fwd : Fin n → HForwardData D of the structure
HVecTuple; HForwardData (HGridHalves.lean:135) = (X : Fin (N+1) → Ω → ℝ, b : Fin N → Ω → ℝ,
s : Fin N → Ω → H) with MemLp 2 and StronglyMeasurable[D.ℱ i] (X at node i, b and s at node i<N).
My reading considered (i) the forward Euler increment, (ii) the forward-coefficient package, or
(iii) the forward component X.  It is (iii) plus (ii) as free data: the a-th forward coordinate
X_a (adapted, square integrable, i ≤ N) together with slots b_{a,i}, s_{a,i} for the coefficient
values along the tuple.
* X: matches S_π(ℝ^n) coordinatewise (F_{t_i}-adapted, max_i E|X_i|² < ∞).  With H = ℝ^d ⊕₂ L²(ν)
  and the Lévy drivers, D.ℱ i = enlJoint(iτ) = F_{t_i}.
* b, s: NOT paper data; they are free values, so a bare HVecTuple can carry coefficient values
  inconsistent with X (the concern I flagged).  Checked every proposition of PaperSpec/B that
  uses HVecTuple (Sec3, Sec4, Sec6, Sec8*, Sec9*, AppA, AppC, Setting): each pairs it with
  Follows C T (b = evalB, s = evalS, f = evalF, g = evalG) or Solves (the perturbed version), so
  the slots are pinned to the paper's coefficients.  Candidates use HVecCand, which has no slots.
  The slots' MemLp/adaptedness requirements are met by the evaluations under (2.3) and the
  Lipschitz bounds (HVecFollows: adapted_evalB..memLp_evalG, follows_following), so no paper
  tuple is excluded.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. Coordinatewise storage: X ∈ ℝ^n is stored as n scalar processes X_a (xAt reassembles the vector).
2. Each forward coordinate carries free slots b_{a,i} ∈ ℝ and s_{a,i} ∈ ℝ^d ⊕₂ L²(ν) for the drift
   and the forward integrand (σ_{a·}, h_a) along the tuple.  They are not paper data; every
   proposition that uses HVecTuple constrains them by Follows (or Solves), so they equal the
   coefficients evaluated along the node state and its law.
3. Adaptedness is exact strong measurability for the node σ-algebras D.ℱ i (= F_{t_i} for the
   Lévy drivers) and square integrability is MemLp 2; on the augmented filtration this is the
   paper's S_π condition.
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
