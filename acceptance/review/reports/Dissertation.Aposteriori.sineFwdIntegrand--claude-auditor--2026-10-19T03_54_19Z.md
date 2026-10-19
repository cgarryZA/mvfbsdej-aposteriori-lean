### B:ssec:sine: Dissertation.Aposteriori.sineFwdIntegrand
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 405e6b2eda38f4f69e4edf59f76c2277 (pl-fp-v1:0bd81b8e4af4a8c1be28daac17f38528cbdac21b9c5e32ecdae4746753b059fc)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:19Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
# Reading: def:Dissertation.Aposteriori.sineFwdIntegrand
Paper notion (body.tex:1323-1347): the forward one-step increment of the sine benchmark,
X_{i+1} - X_i = sigma0 dW_i + h0 dNt_i, whose characteristic function is the one-step factor
phi = E exp(i k (sigma0 dW_i + h0 dNt_i)). "Forward integrand" must be the integrand(s) of that
forward step: the Brownian integrand sigma0 (times the unit Brownian direction, if d-dimensional)
and the jump integrand h0 (constant in e), equivalently the forward coefficient pair
(sigma, h) = (sigma0, h0) evaluated anywhere (law-free, constant), or the increment
sigma0 dW + h0 dNt itself. Faithful iff it is exactly these (no drift: b = 0) with the same
sigma0, h0 as the coefficients (sineCoeffs) - so that the forward equation of the scheme and the
characteristic factor used for the exact solution refer to the same increment. If it is the
jump-integrand map e |-> h0 used inside the Levy exponent int (e^{i k h(e)} - 1 - i k h(e)) nu(de),
it must be the constant h0.
Comparison (verdict recorded 2026-10-19T03:51:53Z):
# Comparison: def:Dissertation.Aposteriori.sineFwdIntegrand (BenchmarkSineCell.lean:94-97)
Lean: integrandCoordEquiv ν (Fin 1) (Fin 1) (toLp 2 (σ₀, h₀)) 0 : LevyL2Integrand 1 ν, i.e. the pair
(σ₀(0,0), lpCoord 0 h₀) ∈ ℝ¹ ⊕₂ L²(ν) (sineFwdIntegrand_fst/snd).
- My reading: the forward integrands (σ, h) = (σ₀, h₀) of the step X_{i+1} − X_i = σ₀ΔW + h₀ΔÑ, no
  drift; the same σ₀, h₀ as sineCoeffs, so that the cell map is the forward increment and its
  characteristic function is φ. Matches: levyCellMap of it is σ₀ΔWᵢ + ∫h₀ dÑ, and sineStepChar uses
  the same σ₀(0,0) and lpCoord 0 h₀.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:14Z): none
