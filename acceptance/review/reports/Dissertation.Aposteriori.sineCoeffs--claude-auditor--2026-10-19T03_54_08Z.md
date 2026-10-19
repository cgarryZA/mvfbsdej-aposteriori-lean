### B:ass:offdiag, B:conv:nodewise, B:ssec:sine: Dissertation.Aposteriori.sineCoeffs
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 947d118c47ac6a4a4a413d319fa7026d (pl-fp-v1:1cbed4739ba774d7bc21406d3b1473d27cfca52fe374c810849e13d742e8ed56)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:08Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: def:Dissertation.Aposteriori.sineCoeffs
Paper notion (body.tex:1323-1335, §8.1.3): the sine-terminal benchmark's coefficient system,
scalar n = m = d = 1, single jump mark (nu(E) = 1 by the protocol; or a general finite nu with a
constant jump coefficient):
  b(t, theta, mu) = 0,  sigma(t, theta, mu) = sigma0,  h(t, theta, mu) = h0 (constant in e),
  f(t, theta, mu) = beta2 x,  g(x, rho) = a x + eps sin(k x),
all law-free and time-free (hence nodewise conditions of Convention 3.1 hold at every t; and
Assumption C.1 holds trivially with any L_mu >= 0, the coefficients being law-free). The forward
equation is decoupled: X_{i+1} = X_i + sigma0 dW_i + h0 dNt_i. Parameters a, eps, k, beta2, sigma0, h0
(paper: a - eps k = 0.4, beta2 = 0.5, sigma0 = h0 = 0.5 per protocol); a parametric definition is
faithful. If the Lean is d-dimensional, sigma must be sigma0 times a unit Brownian direction
(brownianUnit) so that sigma dW = sigma0 dW^{(1)}. The jump coefficient h0 as an element of
L^2(nu;R): the constant function h0 (requires nu finite for it to be in L^2; single mark).
Edge cases: g must be exactly a x + eps sin(k x) (not a x + eps sin x, not a cosine); f exactly
beta2 x with the scheme's sign convention (dY = -f tau + ...); no law dependence anywhere; b = 0.
Comparison (verdict recorded 2026-10-19T03:51:53Z):
# Comparison: def:Dissertation.Aposteriori.sineCoeffs (BenchmarkSine.lean:36-43)
Lean: Coeffs ν 1 1 1 with b = 0, σ = σ₀ (∈ ℝ^{1×1}), h = h₀ (∈ L²(ν;ℝ)), f t θ _ = β₂ • θ.1,
g x _ = a x + ε (sin(k x₀)).
- My reading: b = 0, σ = σ₀, h = h₀ constant, f = β₂x, g = ax + ε sin(kx), law- and time-free, scalar,
  d = 1. Matches exactly, with the jump floor a general h₀ ∈ L²(ν;ℝ) (the printed single-mark
  constant h₀ is an instance: the constant class on a finite ν) and σ₀ a 1×1 matrix.
- Law-free and time-free (sineCoeffs_law_eq), so the uses in Assumption C.1 (any L_μ) and
  Convention 3.1 (nodewise = everywhere) are as in the paper.
- Sign convention of f matches the scheme dY = −f τ + … (the Lean's scheme uses the same driver).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. The jump coefficient h₀ is an arbitrary element of L²(ν;ℝ) (constant in time, tuple and law)
   rather than the printed constant on a single mark; the single-mark benchmark (ν = mass ν(E) on
   one point, h₀ = 0.5) is the instance. Monotonicity and the closed forms are stated for this
   general profile.
2. σ₀ is a 1×1 matrix (d = 1), the paper's scalar σ₀.
Disagreements with the author's review (shown 2026-10-19T03:54:01Z): No disagreement on the meaning. Precision: the printed system has a single mark and a scalar
jump size h₀ (h₀ΔÑᵢ); the Lean's h₀ is an arbitrary element of L²(ν;ℝ), so ∫h₀ dÑ over the cell —
a general jump profile of which the printed one is the instance. Harmless, but "this is the
printed system" should say so.
