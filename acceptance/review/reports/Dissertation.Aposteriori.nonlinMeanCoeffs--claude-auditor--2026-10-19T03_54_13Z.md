### B:conv:nodewise, B:ssec:nonlinear-mean: Dissertation.Aposteriori.nonlinMeanCoeffs
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 76b675b654ee63b45137a5df25ca70ee (pl-fp-v1:3c7c5312e4686181da4a8610fafa9a0f52e75fe688783ae8fff08ca7add10cd4)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:13Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:39Z):
Reading of def:Dissertation.Aposteriori.nonlinMeanCoeffs
Paper notion: the §8.2.2 nonlinear-mean benchmark coefficients for strength lam:
  b = 0.2 m - y, sigma = 0.5 - z, h = 0.5 - u, f = x + 0.2 m + lam tanh(m/0.5), g = x + 0.2 m,
m = E[X] = mean of the X-marginal of the law argument; scalar, G = 1, unit-rate single mark.
A faithful Lean definition: the base coefficients (benchMeanCoeffs) with the driver f augmented by
lam tanh(m(mu)/0.5), everything else unchanged; lam a real parameter (paper uses lam in {0,1}).
The law term must read the mean of the X-component of the law (not e.g. the mean of Y or of the
whole tuple), and tanh(m/0.5) = tanh(2m).
Comparison (verdict recorded 2026-10-19T03:40:40Z):
Comparison: def:Dissertation.Aposteriori.nonlinMeanCoeffs (Aposteriori/NonlinearMean.lean:147-156)

Lean: benchMeanCoeffs ν 1 (1/5) (1/5) (1/5) 1 1 (σ₀ = 1/2) (h₀ = Lp.const 2 ν (1/2))
(nonlinMeanDriver lam), over any finite ν, Coeffs ν 1 1 1 (n = m = d = 1).
Unfolding (see unit benchMeanCoeffs): with G = 1 (kerPerpProj 1 = id, GX 1 = id):
  b = (1/5) m_X(μ) − y = 0.2 m − y ✓
  σ = 1/2 − z ✓
  h = 1/2 − u (pointwise in the mark, in L²(ν)) ✓
  f = x + (1/5) m_X(μ) + lam tanh(m_X(μ)/(1/2)) ✓ (nonlinMeanDriver lam x = single 0
      (lam * tanh(x 0 / (1/2))), applied to m_X(μ), the state mean)
  g(x, ρ) = x + (1/5) 𝔟(ρ) ✓ (𝔟 = barycentre = mean of the terminal law)
m_X(μ) is the X-channel of the mean of the law (E[X] on the diagonal) — as required. lam is a free
real parameter (paper uses {0,1}).
Representation choices: the mark measure is any finite ν (paper: unit-rate single mark; the
instance is the unit Dirac), with h₀ the constant 1/2 profile (at a single mark, the number 0.5);
the time argument is unused (time-independent). X₀ ~ N(0.75, 1) and T = 1 are not part of the
coefficients (they enter the statements that use them).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (i) The mark measure ν is any finite measure (the paper's unit-rate single mark is ν = δ_{e₀}),
with the jump profile h₀ the constant function 1/2 in L²(ν), which at a single mark is the
printed 0.5; (ii) lam is any real (the paper uses lam ∈ {0,1}); (iii) the coefficients take an
unused time argument (time-independent, as printed). The b, σ, h, f, g maps are exactly the
printed ones with m the X-channel of the mean of the law.
Disagreements with the author's review (shown 2026-10-19T03:54:00Z): none
