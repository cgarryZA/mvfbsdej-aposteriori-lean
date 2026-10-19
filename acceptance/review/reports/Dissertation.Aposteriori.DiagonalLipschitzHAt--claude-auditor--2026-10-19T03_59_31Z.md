### B:lem:freezing-error: Dissertation.Aposteriori.DiagonalLipschitzHAt
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 293bf8650a7ec95c02cc9f5383adb4d9 (pl-fp-v1:f19b731261916ce4abf4447c4460ac30414d61f52a7af93686187270547d6526)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:59:31Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:44:28Z):
# Reading: def DiagonalLipschitzHAt (used by Lemma B.1)

Paper notion. Assumption 2.3 (Lipschitz coefficients), restricted to the jump coefficient h and
to a single time t (the name "...At"): the Lipschitz inequality on the diagonal D_t of
Definition 2.1. In the lemma it is needed at the grid nodes t_i (Convention 3.1 / Remark 3.2:
under Ass 6.4 the dt-a.e. conditions extend to every t < T).

What the paper's notion is, at a fixed time t and constant L >= 0:
for every pair of square-integrable F_t-measurable H-valued tuples Theta, Theta'
(H = R^n x R^m x R^{mxd} x L^2(nu;R^m)), taken WITH THEIR OWN LAWS mu = Law(Theta),
mu' = Law(Theta') in P_2(H), almost surely
  || h(t,Theta,.,mu) - h(t,Theta',.,mu') ||_{L^2(nu;R^n)}
     <= L ( |dX| + |dY| + |dZ|_F + ||dU||_{L^2(nu)} + W_2(mu,mu') ).
Points to check in a Lean definition:
* the law argument is the law of the input tuple itself (diagonal), not an arbitrary measure
  (a pointwise condition for all (theta,mu),(theta',mu') is strictly stronger; it is a
  harmless strengthening only where the definition is used as a hypothesis that the intended
  instances still satisfy, and must then be recorded);
* inputs F_t-measurable (standing filtration), square integrable; inequality a.s.;
* the norm on the right is the sum of the four component norms (Frobenius for Z, L^2(nu) for U)
  plus W_2 (a Hilbert norm of the product, or max, differs by a dimension-free factor <= 2,
  absorbed in L -- a representation choice);
* W_2 is the 2-Wasserstein distance on P_2(H) with H's Hilbert metric; laws as Borel probability
  measures; junk values of Law (Measure.map of a non-measurable map = 0) must not be reachable,
  i.e. measurability of the inputs is required;
* the left side is the L^2(nu) norm of the difference of the two L^2(nu)-valued coefficients
  (h(t,theta,mu) read as an element of L^2(nu;R^n)).
Comparison (verdict recorded 2026-10-19T03:51:00Z):
# Comparison: DiagonalLipschitzHAt (Dissertation/Aposteriori/NodeHyps.lean:54-67)

My reading guessed from the name that the predicate might be the Lipschitz condition of h alone;
the Lean predicate is the full interior Lipschitz bound of Assumption 2.3 (all of b, σ, h, f) at
a fixed time t, the "H" referring to the Hilbert-norm W₂. The paper notion the definition stands
for is the interior condition of Ass 2.3 at a single time on the diagonal D_t (Convention 3.1 at
a node; Remark 3.2), which is what I described in the body of the reading. Item by item:
* inputs: `Θ Θ' : Ω → TupleH`, strongly ℱ_t-measurable, `MemLp _ 2 P` — the diagonal D_t of
  Def 2.1 (square-integrable ℱ_t-measurable H-valued tuples) ✓;
* laws: `lawP2 P Θ`, the law of the input itself (diagonal, not arbitrary measures) ✓; since the
  inputs are MemLp, `lawP2` is the true image measure (its Dirac-0 junk branch is unreachable) ✓;
* inequality a.s. (`∀ᵐ ω ∂P`) ✓; coefficients evaluated at the fixed time t ✓;
* left side: ‖δb‖ + ‖δσ‖ (Frobenius: EuclideanSpace on Fin n × Fin d) + ‖δh‖_{L²(ν;ℝⁿ)} + ‖δf‖ ✓;
* right side: L · (tupleNorm(Θ − Θ') + w2H(μ, μ')), tupleNorm = |δX| + |δY| + |δZ|_F + ‖δU‖ (sum
  of the four channel norms, as printed) and w2H the 2-Wasserstein distance for the Hilbert norm
  (|x|²+|y|²+|z|²+‖u‖²)^{1/2} of H (via toL2) ✓; TupleH carries Borel σ-algebras (L² channel:
  `lpMeasurableSpace = borel`) ✓.
* No requirement L ≥ 0 in the predicate; it is always used with the L of Assumption23 (L ≥ 0);
  harmless.
Matches the paper's Assumption 2.3 (interior) at time t exactly; with the a.e.-t quantifier it
is `LipInteriorAt` of the well-posedness spec (same body).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:59:26Z): none
