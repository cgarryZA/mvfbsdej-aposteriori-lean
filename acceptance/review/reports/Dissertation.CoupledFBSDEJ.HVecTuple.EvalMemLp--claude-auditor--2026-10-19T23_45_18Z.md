### B:lem:freezing-error: Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp
Pins: manuscript B None; project 821bb01d6fd70ce69b59a3399cd3fd5ad77ae962; hash 60763655de362e6f0000000000000000 (pl-fp-v1:af9043ea246844860271108b6b23f633a81a37a0c2a84be2e8b500acbe393d94)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T23:45:18Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T23:35:32Z):
Reading for def:Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp, locked before any Lean.
(The passage is Lemma B.1; the paper names no notion with this name. I record the notions of the
passage and of the standing setting/companion section 3 that a square-integrability condition on
an H-valued tuple can stand for, and what a faithful definition of each must be.)

Candidate notions in the passage.
 (a) Diagonal input class (Definition 2.1 here; companion Definition 2.? def:diag):
     Theta in L^2(Omega, F_t; H), H = R^n x R^m x R^{m x d} x L^2(nu;R^m) with
     ||theta||_H^2 = |x|^2 + |y|^2 + |z|_F^2 + ||u||_{L^2(nu)}^2. Used in Lemma B.1's proof for
     Theta_s, Theta_s^- and the sampled Thetac_i (both input pairs lie in D_s).
     Faithful definition: each component (strongly / a.e.-strongly) measurable, with respect to
     the stated sigma-algebra (F_t for the diagonal class; a definition that only asks
     F-measurability is the plain L^2(Omega;H) class and needs F_t-measurability added
     separately), and E||Theta||_H^2 < infinity, i.e. E|X|^2, E|Y|^2, E|Z|_F^2,
     E||U||^2_{L^2(nu)} all finite. If U is represented pointwise as Omega -> E -> R^m, square
     integrability is E int_E |U(omega,e)|^2 nu(de) < infinity together with a measurability that
     makes omega -> U(omega,.) a strongly measurable L^2(nu)-valued map (e.g. joint
     F (x) E-measurability; or a.e.-strong measurability into Lp(nu)); a per-omega membership
     U(omega,.) in L^2(nu) without measurability, or MemLp of a function into a non-L^2 space
     (e.g. sup norm on E -> R^m functions) would not be the paper's notion.
 (b) Time evaluation of a solution-class process (S here; companion H / H_weak, section 3): for a
     tuple process, "Theta_t in L^2(Omega;H)" for every t (X, Y cadlag adapted with
     sup_t E|.|^2 < infinity gives it for every t; Z, U only for a.e. t, via Fubini, as in the
     companion's uniqueness proof).
 Edge cases a faithful definition must respect: L^2 (p = 2) not another p (unless the
 definition is generic in p and instantiated at 2 where used); a.e.-strong measurability is
 the right measurability (Mathlib MemLp); the norm on the Z component (Frobenius vs any
 equivalent finite-dimensional norm) does not change membership; for U the L^2(nu) norm is
 essential (not equivalent to other norms in infinite dimension).

def:...EvalMemLp.mk is the constructor of that predicate/structure: faithful iff its fields
are exactly the component conditions above (it adds no condition and drops none); its meaning
is that of EvalMemLp.
Comparison (verdict recorded 2026-10-19T23:44:30Z):
Comparison: Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp (Aposteriori/HVecFollows.lean:158-164)
against my locked reading.

Lean: for a vector grid tuple Theta over drivers with integrands in R^d (+)_2 L^2(nu), coefficients
C and horizon T, EvalMemLp is the conjunction over every step i in Fin N (i = 0..N-1) of
 * b: for every forward coordinate a, MemLp 2 of omega -> b(t_i, Theta_i(omega), Law Theta_i)_a;
 * s: for every forward coordinate a, MemLp 2 of omega -> (row a of sigma(t_i, Theta_i, Law Theta_i),
   coordinate a of h(t_i, Theta_i, Law Theta_i)) in R^d (+)_2 L^2(nu);
 * f: for every backward coordinate c, MemLp 2 of omega -> f(t_i, Theta_i, Law Theta_i)_c.
Here t_i = gridPt T N i, Theta_i = nodeState i = (X_i, Y_i, Z_i, U_i) in H, and Law Theta_i = lawP2
of the full node tuple.

Against my reading. My locked reading did not anticipate this notion. Told not to infer from the
name, I recorded the integrability notions of the passage that apply to an H-valued TUPLE: the
diagonal-input class L^2(Omega,F_t;H) and the time evaluation of a solution-class process. The
Lean definition is neither. It is the square integrability of the COEFFICIENT VALUES along the
node states. So the item-by-item match with my reading fails. That is a fault of my reading, not
of the Lean: the definition is not a tuple-integrability notion under another name, and what it
says is plain from its fields. I record this openly rather than revise the locked reading.

The paper notion it stands for. In Lemma B.1 it is used (i) as an argument of auxSampled and
(ii) as an asserted conclusion "exists hI : (sampledCand).toTuple.EvalMemLp C T". It therefore
stands for the requirement, implicit in the passage, that the sampled coefficients
bc_i = b(t_i, Thetac_i, muc_i), sigmac_i, hc_i, fc_i are square-integrable random variables.
(7.1) builds the auxiliary tuple from these values: hc_i must lie in L^2(Omega; L^2(nu)) for
int hc_i DeltaNtilde_i to be defined, and Thetabar must lie in S_pi to serve as Theta' in
Proposition 3.6, whose per-step data are "F_{t_i}-measurable, square-integrable" (section 3.2).
Against that notion:
 * L^2, p = 2: OK.
 * All steps i = 0..N-1 (the nodes where (7.1) uses coefficients); the terminal g is not included,
   since (7.1) does not use g: OK.
 * Coordinatewise MemLp of every coordinate is equivalent to MemLp of the vector, because the
   dimension is finite and L^2(nu;R^n) = (+)_a L^2(nu) isometrically (integrandCoordEquiv).
   The Frobenius norm of sigma is the sum of the squared row norms: OK.
 * MemLp includes a.e.-strong measurability for the ambient sigma-algebra. F_{t_i}-adaptedness is
   not part of the definition. It is supplied separately from the joint Borel measurability
   (adapted_evalB/S/F), and the definition's name and docstring claim only square integrability:
   OK.
 * The laws are those of the full node tuple, as in the paper's psi_i = psi(t_i, Theta_i, mu_i):
   OK.
 * Junk: lawP2 is the true law when the node state is in L^2. Node states of HVecTuple are always
   L^2 (memLp_nodeState), so there is no junk.

VERDICT: faithful with representation choices. The definition says exactly that the coefficient
values along the node states, at their own laws, are square integrable at every step. My locked
reading pointed to a different (tuple) notion; see above.
Witness: —
Verdict: faithful with representation choices — Representation choices, each harmless:
1. Square integrability is stated coordinatewise: b_a, f_c, and (row a of sigma, coordinate a of h)
   in R^d (+)_2 L^2(nu). In finite dimension, with L^2(nu;R^n) = (+)_a L^2(nu) isometric, this is
   equivalent to b in L^2(Omega;R^n), sigma in L^2(Omega;R^{n x d}) (Frobenius),
   h in L^2(Omega;L^2(nu;R^n)) and f in L^2(Omega;R^m).
2. Measurability is MemLp's ambient a.e.-strong measurability. Adaptedness to F_{t_i} is not part
   of the notion and is derived separately from the joint Borel measurability.
3. Only the interior coefficients at steps i < N are covered, not g. That is the scope of the
   per-step data in (7.1) and (3.5).
Caveat for the reader: my locked reading anticipated a tuple-integrability notion (the
diagonal-input class), not this coefficient-integrability notion. The comparison was therefore
made against the notion the definition demonstrably represents in Lemma B.1: square integrability
of the sampled coefficients that (7.1) presupposes.
Disagreements with the author's review (shown 2026-10-19T23:45:11Z): none. The author's reading agrees with mine after show: square integrability of the coefficient
values along the node states, at every node i < N and every coordinate, which is what makes (7.1)
a candidate. One note for the record: "at every node" means the steps i in Fin N, i < N; the
terminal node and g are not included, correctly so for (7.1). Measurability in the definition is
MemLp's ambient measurability, and F_{t_i}-adaptedness comes separately from JointBorel. (My own
locked reading had anticipated a tuple-integrability notion instead; see my decision file.)
