### B:rem:nodewise: Dissertation.Aposteriori.Spec.benchYAbsYCoeffs
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f53bd74cbaa9f10ecf36b34bdd3e99e0 (pl-fp-v1:e0897d1c656ad5c963925974ab806d532bdee0cbec59b71f31539b4ae22e329c)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:26Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
# Reading: def:Dissertation.Aposteriori.Spec.benchYAbsYCoeffs
Paper notion (Remark 3.2, last paragraph, body.tex:396-406; benchmark of §8.1.1, body.tex:1170-1180):
"Take the linear benchmark of Section 8.1.1 with m=n=d=1 and G=1 ... and replace b at the single
time T/2 by b(T/2,theta,mu)+y|y|."
The scalar linear benchmark with G=1 (so G^+G = 1, G^T = 1) has coefficients
  b(t,theta,mu) = abar * m_X(mu) - beta1 * y,
  sigma(t,theta,mu) = sigma0 - beta1 * z,
  h(t,theta,mu)(e) = h0 - beta1 * u(e)     (h0 constant; single mark, or constant profile),
  f(t,theta,mu) = beta2 * x + cbar * m_X(mu),
  g(x,rho) = x + Gbar * m(rho),
where m_X(mu) is the mean of the X-marginal of mu and m(rho) the mean of rho (state-law
specialisation: the mean field enters only through E X). Parameters abar, cbar, Gbar, beta1, beta2,
sigma0, h0 (reported values abar=cbar=Gbar=0.2, beta in {1,2,0.3}, sigma0=h0=0.5, T=1, nu(E)=1;
the remark uses "the linear benchmark" generically, so a parametric definition is faithful,
as is one at the reported values, provided the remark's computation goes through).
benchYAbsYCoeffs must be these coefficients with b replaced at t = T/2 only:
  b'(t,theta,mu) = b(t,theta,mu) + [t = T/2] * y|y|,  sigma,h,f,g unchanged,
so that at the deterministic inputs (0,r,0,0),(0,-r,0,0) with Dirac laws db = 2r^2 - 2 beta1 r.
Edge cases: the mean m_X(mu) on P_2(H) must be the true first moment of the X-marginal (for
Dirac laws at x=0 it is 0); the time T/2 must be the one with T the horizon (T=1 in the benchmark
gives 1/2); the perturbation must be y|y| (not y^2) and on b only; at every other t the coefficients
equal the benchmark's.
Comparison (verdict recorded 2026-10-19T03:40:02Z):
# Comparison: def:Dissertation.Aposteriori.Spec.benchYAbsYCoeffs (Rem32YAbsY.lean:71-78)
Lean: (benchCoeffs ν (1 : Matrix (Fin 1) (Fin 1) ℝ) abar cbar Gbar β₁ β₂ σ₀ h₀).perturb
(yAbsYPerturbAt T), on Coeffs ν 1 1 d.
- benchCoeffs (Benchmark.lean:164) with G = 1: kerPerpProj 1 = id (kerPerpProj_one), adjoints of
  GX 1, GZ 1, GU 1 are identities, so b = ā·m_X(μ) − β₁ y, σ = σ₀ − β₁ z, h = h₀ − β₁ u,
  f = β₂ x + c̄ m_X(μ), g(x,ρ) = x + Ḡ 𝔟(ρ), with m_X(μ) = (∫ θ dμ).1 (tupleMean, the Bochner mean
  of the law on H, whose X-channel is the X-mean) and 𝔟 the barycentre. Matches §8.1.1 at
  m = n = 1, G = 1.
- yAbsYPerturbAt T: b-perturbation `if t = T/2 then toLp (fun _ => y·|y|) else 0`, others 0;
  Coeffs.perturb adds the interior fields and keeps the baseline g. So the result is the benchmark
  with b(T/2,θ,μ) + y|y| at t = T/2 only, and the benchmark elsewhere (theorem
  benchYAbsYCoeffs_of_ne). Matches my reading: y|y| (not y²), on b only, law-free, single time T/2.
- Check of the remark's computation: at t = T/2, inputs (0, r, 0, 0) and (0, −r, 0, 0) with Dirac
  laws: m_X = 0 for both, δb = (−β₁r + r²) − (β₁r − r²) = 2r² − 2β₁r. Consistent.
- Representation choices: parameters are general (T, ā, c̄, Ḡ, β₁, β₂ free; the remark says "the
  linear benchmark" generically); σ₀ ∈ ℝ^{1×d} and h₀ ∈ L²(ν;ℝ) general floors instead of the
  printed scalar σ₀ (d = 1) and constant h₀ on a single mark — the scalar case is the instance
  d = 1 with h₀ the constant class; these floors do not enter the remark's computation. The mean
  is a Bochner integral, which would be the junk value 0 only for a law under which id is not
  integrable — impossible for a P2 law on the separable H of the setting (σ-finite, countably
  generated ν, as the propositions using it assume).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — 1. Parameters T, ā, c̄, Ḡ, β₁, β₂ are free arguments (the remark uses "the linear benchmark"
   generically; the reported values are an instance).
2. σ₀ ∈ ℝ^{1×d} and h₀ ∈ L²(ν;ℝ) are general diffusion/jump floors; the printed benchmark (d = 1,
   single mark, constant h₀) is the instance d = 1, h₀ = constant class. The floors play no role in
   the remark's y|y| computation (σ, h differences do not involve them).
3. The X-mean of the law is the X-channel of the Bochner mean of μ on H; for P2 laws on the separable
   tuple space of the setting it is the true mean (Dirac laws at x = 0 give 0, as the remark needs).
Disagreements with the author's review (shown 2026-10-19T03:52:19Z): No disagreement on the meaning. The author's entry does not mention that σ₀ ∈ ℝ^{1×d} and
h₀ ∈ L²(ν;ℝ) are general floors (the printed benchmark has scalar σ₀ with d = 1 and a constant h₀
on a single mark) or that the X-mean is the X-channel of the Bochner mean of the law; both are
harmless (they do not enter the y|y| computation, and the mean is the true mean for P2 laws on the
separable tuple space), which is why I recorded "faithful with representation choices".
