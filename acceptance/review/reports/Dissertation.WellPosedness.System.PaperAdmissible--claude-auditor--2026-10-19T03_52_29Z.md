### B:abstract, B:discussion, B:eq:mvfbsdej, B:lem:freezing-error, B:lem:regvanish, B:prop:benchreg, B:prop:discerr, B:rem:benchreg-inf, B:rem:cont-rate, B:rem:finiteinf, B:rem:nodewise, B:rem:zfeedback, B:sec8:fine-reference, B:sec:contres, B:ssec:lqinv, B:thm:cont: Dissertation.WellPosedness.System.PaperAdmissible
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 6be52fa0d3961fab0000000000000000 (pl-fp-v1:8b5b404dde66cea59aa1793b4f082f1804bf693a17a204f24fadd42e0e048f8d)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:29Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:35:31Z):
# Reading (locked): def WellPosedness.System.PaperAdmissible

Paper notion (companion paper A's terminology, used by B through "Theta in S"): the admissible class
of solution tuples (X,Y,Z,U) in which solutions are sought -- in paper B this is the class S of
§2.3: X in S^2(0,T;R^n), Y in S^2(0,T;R^m) (cadlag adapted, sup_t E|V_t|^2 < inf), Z in
H^2_W(0,T;R^{m x d}) (predictable, E int |Z|_F^2 dt < inf), U in H^2_N(0,T;L^2(nu;R^m))
(predictable, E int ||U||_{L^2(nu)}^2 dt < inf), on the enlarged standing filtration.
(Alternative meaning: "admissible" coefficients/data -- Assumptions 2.2-2.5 -- but the name in the
System namespace next to PaperWeakTuple/PaperWeakSolution suggests the tuple class.)
Faithful Lean definition: a predicate on a tuple consisting of exactly these regularity
(cadlag/adapted/predictable) and integrability conditions. Notes: S^2 here is sup_t E|.|^2 < inf, NOT
E sup_t |.|^2 < inf (the latter is stronger; for solutions of (1.1) they are equivalent by
BDG/Doob, but as a definition the stronger one narrows the class). "Predictable" can be replaced by
progressively measurable/adapted-measurable with a predictable version for dt x dP classes, but in
the jump integral against Nt the integrand must be predictable (or the integral must be defined via
the predictable projection). Left limits must exist (cadlag) for Theta^-.
Comparison (verdict recorded 2026-10-19T03:50:19Z):
# Comparison: def WellPosedness.System.PaperAdmissible (PaperWeakSolution.lean:116-159)

Lean fields: b_meas/b_prog/b_sq, sigma_meas/sigma_prog/sigma_sq, f_meas/f_prog/f_sq (the drift,
diffusion, driver processes b(s,Theta_s,mu_s) etc. cut to [0,T]: jointly measurable, progressively
measurable, finite energy E int_0^T |.|^2); gamma_meas/gamma_prog/gamma_sq (the jump integrand gamma
cut to [0,T]: jointly measurable in (omega,s,e), marked progressively measurable, finite marked energy);
jump_rep: for a.e. s in [0,T], a.s., (e |-> gamma(.,s,omega,e)) =nu-ae h(s, tupleAt(leftLim X,
leftLim Y, Z, U) s omega, ., Law(that tuple)).
Against my reading: my reading assumed PaperAdmissible was the tuple class S; it is not -- the tuple
class is PaperWeakTuple (and the S^2 bounds in SolutionS). PaperAdmissible is instead "the integrals
of (1.1) along Theta exist". I therefore compare it with what the paper takes for those integrals:
* Paper B §2.3 standing: "All coefficient evaluations along D_t are progressively measurable, and
  the jump coefficient is predictable as an L^2(nu)-valued process"; Appendix B.1: along Theta in S,
  under Assumptions 2.2-2.3, the coefficients lie in L^2(dt x dP) (h in L^2(dt x dP x nu)); §2.2:
  identities in Z, U and the law flows are dt-a.e.; companion paper (2.4): the Poisson integral is
  read through a P x E-measurable representative of h(t, Theta_t^-, ., mu_t^-).
* Lean: progressive (and joint) measurability and L^2 energy of b, sigma, f along Theta: these are
  exactly the paper's standing measurability plus the L^2 consequence; the L^2 requirement on b, f
  is stronger than mere integrability but holds under Assumptions 2.2-2.3, which every use assumes
  (PaperWeakTuple.exists_paperAdmissible proves existence of such gamma with all fields from
  Lipschitz + origin integrability + coefficient regularity).
* Jump coefficient: represented by gamma, marked progressively measurable (not predictable), equal to
  h at the predictable tuple (X_{s-}, Y_{s-}, Z_s, U_s) and its law mu_s^- for a.e. s, a.s., nu-a.e.
  Since the paper's integrand is predictable and agrees with gamma dt x dP x nu-a.e., the L^2
  compensated integrals coincide. Left limits via leftLimProc; law of the predictable tuple (not
  mu_s): matches the paper's (Theta_s^-, mu_s^-).
* Coefficient processes cut to [0,T] (indicator): harmless.
So the structure is a faithful encoding of "the integrands of (1.1) along Theta are admissible and
gamma represents h(s,Theta_s^-,.,mu_s^-)", with conditions the paper derives from its assumptions.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — PaperAdmissible is not the class S. It encodes "the integrals of (1.1) along Theta exist", which
the paper takes from its standing hypotheses (§2.3, Appendix B.1). Choices: (1) The drift and
driver processes must have finite L^2 energy, more than integrability. Under Assumptions 2.2-2.3
this holds for every tuple of the class (PaperWeakTuple.exists_paperAdmissible), and every use
assumes them. (2) The jump coefficient at the predictable tuple (X_{s-}, Y_{s-}, Z_s, U_s) and its
law is a separate jointly measurable, marked progressive function gamma, equal to h for a.e. s,
a.s., nu-a.e. It agrees with the paper's predictable integrand dt x dP x nu-a.e., so the L^2
Poisson integrals coincide. (3) All coefficient processes are cut to [0,T].
Disagreements with the author's review (shown 2026-10-19T03:52:02Z): A minor omission only. The review says gamma represents h(s, Theta_s^-, ., mu_s^-) but not that
gamma is only marked progressively measurable while the paper's jump integrand is predictable.
This is harmless because the two agree dt x dP x nu-a.e. (jump_rep), so the L^2 compensated
integrals coincide, but the review should state it. I agree with the rest, including that under
Assumptions 2.2-2.3 and coefficient regularity the conditions restrict nothing
(PaperWeakTuple.exists_paperAdmissible).
