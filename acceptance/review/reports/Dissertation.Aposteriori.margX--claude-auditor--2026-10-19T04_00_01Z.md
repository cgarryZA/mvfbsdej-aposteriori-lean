### B:subsec:benchmark-protocol, B:subsec:fulllaw: Dissertation.Aposteriori.margX
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash eb0fb9e5f61442f7f576cd59122bb681 (pl-fp-v1:5469ed993759b0f080461ff40ce41aeed136fa5c6fe44c70a4d7e36d370bf100)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T04:00:01Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:39:18Z):
Reading for def:Dissertation.Aposteriori.margX (claims B:subsec:benchmark-protocol, state-law
specialisation; B:subsec:fulllaw, body.tex:189-191).

Paper notion: "The state-law case is recovered by restricting the interior law argument to
Law(X_s)". For a full-tuple law μ = Law(Θ) ∈ P_2(H), the state law is its X-marginal
μ^X := (π_X)_# μ ∈ P_2(R^n), with π_X(x, y, z, u) = x; in particular margX(Law Θ) = Law(X).
A faithful Lean definition: margX μ := pushforward of μ by the projection onto the X-component,
as an element of P_2(R^n) (the second moment stays finite since |π_X θ| <= |θ|_H). Edge
cases: the projection must be the first (X) component, measurable; the target must carry the
Euclidean structure of R^n used by W_2 on P_2(R^n); the result must be a genuine probability
measure (no junk). With W_2 on both sides, margX is 1-Lipschitz (W_2(μ^X, μ'^X) <= W_2(μ, μ'))
— not part of the definition but a consequence a faithful definition must allow.
Comparison (verdict recorded 2026-10-19T03:46:22Z):
Comparison for def:Dissertation.Aposteriori.margX (Aposteriori/StateLaw.lean:83-86).

Lean: margX μ := μ.map measurable_projXH norm_projXH_le, i.e. the P2 element with law
μ.law.map projXH (margX_law, rfl), projXH = ContinuousLinearMap.fst : TupleH = ℝⁿ × ℝᵐ × ℝ^{m×d} ×
L²(ν;ℝᵐ) → EuclideanSpace ℝ (Fin n), θ ↦ θ.1 (the X channel, Tuple HX HY HZY HUY = HX × HY × HZY × HUY).
Against my reading:
- X-marginal (π_X)_# μ: ✔ (projection onto the first = forward channel).
- Target P₂(ℝⁿ) with the Euclidean structure (EuclideanSpace) used by W₂ on P₂(ℝⁿ): ✔.
- Genuine probability measure with finite second moment: P2.map of a measurable, norm-non-increasing
  map (no junk: Measure.map of a measurable map). ✔
- Consequences available in the file: W₂(μ^X, μ'^X) ≤ w2H(μ, μ') (Hilbert-norm W₂) and
  (Law Θ)^X = Law X (margX_lawP2). ✔
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:58:22Z): none
