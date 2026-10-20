### B:lem:freezing-error: Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk
Pins: manuscript B None; project 821bb01d6fd70ce69b59a3399cd3fd5ad77ae962; hash 36d12fabd1dc1b470000000000000000 (pl-fp-v1:58d6c11b35b901d20fadd6f685174d65e2e69cf460a15b6d132f9a5552a6efe9)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T23:45:21Z; same model family as the author: yes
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
Comparison (verdict recorded 2026-10-19T23:44:45Z):
Comparison: Dissertation.CoupledFBSDEJ.HVecTuple.EvalMemLp.mk, the structure constructor.

Lean: given (forall i a, MemLp (evalB C T i a) 2 mu), (forall i a, MemLp (evalS C T i a) 2 mu) and
(forall i c, MemLp (evalF C T i c) 2 mu), it produces Theta.EvalMemLp C T. Its arguments are
exactly the three fields of the structure. It adds no condition and drops none, and EvalMemLp
has no other constructor. My locked reading required precisely this: "faithful iff its fields
are exactly the component conditions ... its meaning is that of EvalMemLp."

As recorded for EvalMemLp, my locked reading anticipated a tuple-integrability notion. The
structure, and hence this constructor, is instead the square integrability of the coefficient
values b, (sigma row, h coordinate), f along the node states at their laws, at every step i < N.
That is the notion Lemma B.1's auxiliary tuple (7.1) presupposes. Against it the constructor is
faithful, with the representation choices of EvalMemLp: coordinatewise MemLp, equivalent to the
vector or L^2(nu;R^n) form; ambient measurability, with adaptedness separate; no g.

VERDICT: faithful with representation choices (those of EvalMemLp; the constructor itself
introduces none).
Witness: —
Verdict: faithful with representation choices — The constructor's arguments are exactly the three fields of EvalMemLp, so it carries that
structure's representation choices and adds none of its own:
1. coordinatewise MemLp 2 of b_a, of (row a of sigma, coordinate a of h) in R^d (+)_2 L^2(nu), and
   of f_c, which is equivalent to the vector-valued L^2 conditions;
2. MemLp's ambient a.e.-strong measurability, with F_{t_i}-adaptedness derived separately;
3. interior coefficients at steps i < N only, as needed by (7.1).
As for EvalMemLp, my locked reading anticipated a tuple-integrability notion. The comparison is
against the coefficient-integrability notion the definition demonstrably represents.
Disagreements with the author's review (shown 2026-10-19T23:45:18Z): none
