### B:prop:lawbridge: Dissertation.PaperSpec.B.prop_lawbridge_no_quadratic
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba1c87af84e1fad1fcd (pl-fp-v1:c408087e29e7f8e25fdc4a310b3b6b1fa6a4259782ee16fa426ceb194247c3be)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:09:02Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:45:42Z):
Reading (locked before any Lean): prop_lawbridge_no_quadratic — last paragraph of the proof of
Proposition C.2 (appendices.tex:897-899).

Claim: the change of the squared functional is generically first order in the law error through
the residual cross-terms, so no absolute-difference bound |E_pi^plug(rho) - E_pi| <= C W(rho)^2
(O(W_2^2)) holds without cancellation. Clause: this holds for actual residuals (genuine E_pi,
E_pi^plug of a candidate in S_pi of a model satisfying C.1), already on one step (N = 1) with unit
Lipschitz constants (L_mu = 1, and L = 1).
Faithful statement: there exist a model satisfying Assumption C.1 with L_mu = 1 (and Lipschitz
constant 1), T, N = 1, and a candidate Theta^ in S_pi, such that for every constant C there is a
law flow rho with |E_pi^plug(rho) - E_pi| > C W(rho)^2 (equivalently: no C works for all rho);
ideally along rho with W(rho) -> 0 (so the failure is genuinely the O(W^2) rate, i.e. the ratio
|Delta E| / W^2 is unbounded as W -> 0). A counterexample using only large W would show something
weaker than "first order in the law error"; a counterexample whose quantities are not genuine
E_pi / E_pi^plug of a candidate would not be "actual residuals".
Comparison (verdict recorded 2026-10-19T03:57:46Z):
Comparison: prop_lawbridge_no_quadratic (AppCStatistics.lean:48-64).
- Form: on every standing basis (d = 1), for every K >= 0 there are coefficients C with JointBorel,
  Assumption 2.3 with L = 1, Assumption C.1 with L_mu = 1, the node Lipschitz bound with constant 1
  (unit Lipschitz constants), on ONE step (N = 1, T = 1), a candidate Theta in S_pi and a law flow
  (rho_0, rho) with 0 < W(rho) <= 1 and |Eplug(rho) - E| > K W(rho)^2. Eplug, E, W are the genuine
  functionals of Prop. C.2 for an actual candidate ("actual residuals").
- This is the negation of an absolute-difference bound |Eplug - E| <= K W^2 with a constant K that
  is independent of the model and of the candidate (at fixed unit constants and T = 1) — the type
  of constant Prop. C.2 has ("with a universal C"; K L_mu^2 (1+T)^2 = 4K here). That is the content
  of "no absolute-difference O(W_2^2) bound holds" in the proposition's context.
- Interpretation choice: the model/candidate may depend on K and W is only required to lie in
  (0, 1], so the statement does not by itself exhibit, for one fixed candidate, a ratio |Delta E|/W^2
  unbounded as W -> 0 (the "generically first order" explanation). The explanatory clause
  "generically first order" is not a formal claim; the formal claim (absence of the quadratic
  bound) is stated, with W restricted to (0, 1] so that the failure is not only at large law errors.
- Witness prop_lawbridge_no_quadratic_hypotheses: not needed for a sigma-closed existential (the
  statement itself constructs the instance).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choice: "no absolute-difference O(W_2^2) bound holds" is read as the negation of a
bound |Eplug - E| <= K W^2 with K independent of the model and the candidate (the universal-constant
form of Prop. C.2), at unit Lipschitz constants, T = 1 and one step: for every K some admissible
model, candidate and law flow with 0 < W <= 1 violate it. This is harmless as a formalisation of
the printed negative claim; it is weaker than a fixed-candidate statement "|Delta E|/W^2 -> infinity
as W -> 0", which the paper only describes informally ("generically first order").
Disagreements with the author's review (shown 2026-10-19T04:08:46Z): No substantive disagreement; we read the clause the same way (impossibility of a model- and
candidate-independent K, "generically" not formalised). I record it as "faithful with
representation choices" to make explicit that the model and candidate may depend on K and that
W is only bounded by 1 (not sent to 0 along one candidate), so the statement does not by itself
exhibit the first-order behaviour for a fixed candidate.
