### B:sec2:progressive: Dissertation.WellPosedness.Existence.CoeffRegular
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash d55f353de2cd99bf9dda27c57cbbc263 (pl-fp-v1:2823e5843a6c6d86617992bb86d50e9fdefd79a829edee23d4da35c67c985079)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:53:08Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.WellPosedness.Existence.CoeffRegular
Paper notion (B §2.3, body.tex:181-183, used by §2.4 body.tex:223): "As in [CWP], all five are
deterministic jointly Borel functions of their displayed arguments; randomness enters only through
the inputs." The predicate CoeffRegular (regularity of a coefficient system, used to derive the
progressive/predictable measurability of evaluations along tuples) must therefore be (at least
and at most what the paper assumes):
  b : [0,T] x H x P_2(H) -> R^n, sigma -> R^{n x d}, h -> L^2(nu;R^n), f -> R^m jointly Borel
  measurable w.r.t. B([0,T]) (x) B(H) (x) B(P_2(H)) (product sigma-algebra; H separable so this is
  Borel of the product), and g : R^n x P_2(R^n) -> R^m jointly Borel.
Faithful variants: (i) measurability on the product with time in R or R_{>=0} restricted to [0,T];
(ii) the jump coefficient taken jointly measurable in (t, theta, e, mu) instead of as an
L^2(nu)-valued map - for separable L^2(nu) these are related but not literally the same; the
L^2-valued Borel version is the paper's ("h(t,theta,mu)(e) = h(t,theta,e,mu)" is a representative).
Things that would be unfaithful: requiring more than joint Borel measurability (e.g. continuity,
Lipschitz) - that would be a hidden extra hypothesis in any proposition using it - unless the
proposition's paper claim itself assumes it; or requiring less (e.g. separate measurability, or
only measurability in theta for each fixed t), which would not support the paper's conclusions
- the clause using it (progressive measurability) needs joint measurability.
The sigma-algebra on P_2(H) must be the Borel one of W_2 (or the coinciding evaluation sigma-algebra).
Comparison (verdict recorded 2026-10-19T03:48:53Z):
# Comparison: def:Dissertation.WellPosedness.Existence.CoeffRegular (WPZero.lean:92-102)
Lean: CoeffRegular ℱ P T C := ∀ X Y Z U, ProgTuple ℱ P ν T X Y Z U → ∃ γ, CrossEval ℱ P T C X Y Z U γ.
My locked reading guessed that CoeffRegular is the joint Borel measurability of the coefficients.
It is not: joint Borel measurability is `JointBorel` (Spec/Assumptions.lean), and CoeffRegular is
its consequence — the measurability of the coefficient evaluations along tuples, i.e. the paper's
statement "all coefficient evaluations along D_t are progressively measurable, and the jump
coefficient is predictable" (B body.tex:223; CWP (2.5), 02-model-assumptions.tex:120-130). My
reading named this use ("used to derive the progressive/predictable measurability of evaluations
along tuples"); I compare against that notion.
- b, σ, f part: along every ProgTuple, the processes 1_{[0,T]}(s) ψ(s, Θ_s(ω), Law Θ_s) are jointly
  measurable and progressively measurable — CWP (2.5) first line, with (i) the tuple class
  ProgTuple, which contains every tuple of CWP Lemma A.1's class (on which (2.5) is stated), and
  (ii) the actual law flow lawP2 P Θ_s instead of Lemma A.1's Borel representative (a.e. equal; the
  actual flow is shown Borel, so it is an admissible representative).
- Jump part: ∃ γ jointly measurable and marked progressive with γ(s,ω,·) = h(s, Θ_s(ω), ·, Law Θ_s)
  in L²(ν) for a.e. s, a.s. — weaker than CWP (2.5)'s "(s,ω,e) ↦ h(s, Θ_{s-}, e, μ_s^-) predictable":
  it evaluates at Θ_s, μ_s and asks marked progressive measurability of a representative. For
  càdlàg tuples Θ_s = Θ_{s-} off countably many s per path and Law Θ_s = Law Θ_{s-} off countably
  many s, and a marked-progressive L²(dt⊗dP⊗ν) integrand has a predictable version (absolutely
  continuous compensator), so the two define the same compensated-Poisson integrands. The
  predictable statement itself is the separate proposition sec2_predictable_jump.
- It is not a hidden extra hypothesis: JointBorel T C → CoeffRegular ℱ P T C is proved
  (Acceptance.B.sec2_progressive), so wherever it is assumed it follows from the standing joint
  Borel measurability.
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. CoeffRegular is the paper's coefficient-evaluation measurability ((2.5) of CWP; B §2.4), not the
   joint Borel measurability itself (that is JointBorel, from which CoeffRegular is proved to follow,
   so as a hypothesis it adds nothing to the standing assumptions).
2. The tuples range over ProgTuple, which contains every tuple of CWP Lemma A.1's class (càdlàg
   adapted X, Y; predictable square-integrable Z, U), the class on which (2.5) is stated.
3. The law argument is the actual law flow lawP2 P Θ_s (Borel, hence an admissible choice of
   Lemma A.1's a.e.-unique representative).
4. The jump part asserts a jointly measurable marked-progressive L²(ν)-representative of
   h(s, Θ_s, ·, Law Θ_s) for a.e. s, a.s., rather than predictability at (Θ_{s-}, μ_s^-): for the
   paper's tuples these give the same L²(dt⊗dP⊗ν) class, hence the same compensated integrals; the
   predictable form is the separate claim sec2_predictable_jump.
5. Processes are on ℝ with the [0,T] indicator; joint measurability is asserted in addition
   (redundant with progressive measurability).
Disagreements with the author's review (shown 2026-10-19T03:53:00Z): Partial disagreement (on completeness of the review, not on the definition's acceptability). The
author describes CoeffRegular as "(2.5), the measurability of the coefficient evaluations along
tuples" without noting where it departs from CWP (2.5): (i) "progressive tuple" means the
ProgTuple class (right-continuous adapted X, Y; finite-energy Z, U), not every progressive tuple —
it contains CWP Lemma A.1's class, which is what makes it adequate; (ii) the law argument is the
actual law lawP2 P Θ_s (junk Dirac 0 where Θ_s ∉ L²), not Lemma A.1's Borel representative; (iii)
the jump half of (2.5) ("(s,ω,e) ↦ h(s, Θ_{s−}, e, μ⁻_s) predictable") is replaced by the weaker
existence of a jointly measurable, marked-progressive L²(ν)-representative of h(s, Θ_s, ·, Law Θ_s)
at a.e. s — same compensated integrands for the paper's tuples, with predictability stated
separately (sec2_predictable_jump). These should be recorded in the review.
