### B:conv:nodewise, B:ssec:nonlinear-mean: Dissertation.Aposteriori.nonlinMeanDriver
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash cf2b65ca114df297405474fe9567e774 (pl-fp-v1:0986dbe028b675227c16d78adcbc61f6f5a5831441d9f47ee7fb36b5d0d7d42b)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:27Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:39Z):
Reading of def:Dissertation.Aposteriori.nonlinMeanDriver
Paper notion: the nonlinear mean-dependent driver of §8.2.2, either the full driver
f(t,theta,mu) = x + 0.2 m(mu) + lam tanh(m(mu)/0.5) or the added law term
phi_lam(mu) = lam tanh(m(mu)/0.5) (equivalently as a function of the scalar mean m:
m -> lam tanh(m/0.5)). m(mu) = mean of the X-marginal of mu.
A faithful Lean definition is one of these (whichever role it plays): if it is the added term as a
real function of the mean, it must be m |-> lam * tanh(m / 0.5) (= lam tanh(2m)); if it is the
full driver, x + 0.2 m + lam tanh(m/0.5). Independent of t, y, z, u.
Comparison (verdict recorded 2026-10-19T03:40:48Z):
Comparison: def:Dissertation.Aposteriori.nonlinMeanDriver (Aposteriori/NonlinearMean.lean:88-91)

Lean: nonlinMeanDriver lam x = EuclideanSpace.single 0 (lam * tanh(x 0 / (1/2))), a map ℝ¹ → ℝ¹.
My reading: if the definition is the added term as a function of the mean, it must be
m ↦ lam tanh(m/0.5). It is exactly that, with ℝ¹ represented as EuclideanSpace ℝ (Fin 1)
(x 0 the coordinate, single 0 the embedding back). It is applied to the state mean m_X(μ) by
addMeanDriver (unit addMeanDriver), so f = base f + lam tanh(m/0.5). No junk values (total smooth
function). 1/2 = 0.5.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:13Z): none
