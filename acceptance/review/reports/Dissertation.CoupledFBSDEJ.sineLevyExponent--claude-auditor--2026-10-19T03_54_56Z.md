### B:ssec:sine: Dissertation.CoupledFBSDEJ.sineLevyExponent
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 9a52a1e327a70b179745b4d09781f2ea (pl-fp-v1:71a23a83c79bf3e1be766f50dad67d806f6b56ae785c411a777cd315f42d9096)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:56Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:42Z):
# Reading: def:Dissertation.CoupledFBSDEJ.sineLevyExponent
Paper notion (body.tex:1342-1345): the one-step characteristic factor phi = E e^{i k(sigma0 dW + h0 dNt)}
equals exp(tau psi(k)), with the Levy exponent of the forward increment (per unit time)
  psi(k) = -sigma0^2 k^2 / 2 + int_E (e^{i k h0(e)} - 1 - i k h0(e)) nu(de)
(single mark of mass lambda: -sigma0^2 k^2/2 + lambda (e^{i k h0} - 1 - i k h0)). Psi_i = phi^{N-i}
= exp((T - t_i) psi(k)). A faithful sineLevyExponent must be this complex number (as a function of
k, sigma0, h0, nu or lambda), with the compensator term (the -i k h0 part; the measure is
compensated) and the Gaussian term -sigma0^2 k^2/2 exactly. Edge cases: the integral must be the
Bochner/complex integral of the Levy-Khintchine integrand; for infinite nu with h0 constant it would
not be integrable (the benchmark has nu(E) = 1).
Comparison (verdict recorded 2026-10-19T03:51:54Z):
# Comparison: def:Dissertation.CoupledFBSDEJ.sineLevyExponent (SineTailConstants.lean:53-56)
Lean: ψ(u) = −u²σ₀²/2 + ∫ (e^{iu h(e)} − 1 − iu h(e)) ν(de) (via levyCharIntegrand), complex.
- My reading: ψ(k) = −σ₀²k²/2 + ∫(e^{ikh₀(e)} − 1 − ikh₀(e)) ν(de), compensator term and Gaussian term
  exact, Bochner integral of the Lévy–Khintchine integrand. Matches.
- Edge: for an h with non-integrable integrand the Bochner integral would be the junk 0; the only
  use (sineStepChar) passes h = h₀ ∈ L²(ν), for which |e^{ix} − 1 − ix| ≤ x²/2 makes it integrable.
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:54:49Z): No disagreement. Minor addition: for an arbitrary h : E → ℝ the Bochner integral is the junk value 0
when the Lévy–Khintchine integrand is not ν-integrable; the only use passes h = h₀ ∈ L²(ν), where
|e^{ix} − 1 − ix| ≤ x²/2 makes it integrable, so the exponent is the true ψ there.
