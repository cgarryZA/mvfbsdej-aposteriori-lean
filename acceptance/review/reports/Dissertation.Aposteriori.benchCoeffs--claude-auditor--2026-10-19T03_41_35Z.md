### B:ass:offdiag, B:conv:nodewise, B:discussion, B:prop:benchreg, B:rem:benchreg-inf, B:rem:direct-benchmark-mono, B:rem:exact-effectivity, B:rem:finiteinf, B:rem:joint-admiss, B:rem:nodewise, B:rem:zfeedback, B:sec8:Mmode, B:sec8:fine-reference, B:sec8:riccati-ref, B:ssec:contmark, B:ssec:infmark, B:ssec:matched, B:ssec:nigmark, B:ssec:nonlinear-mean, B:ssec:rank, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.Aposteriori.benchCoeffs
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash eb09909362514ec854422a773006fcba (pl-fp-v1:7a77dc73c0cf8680c2f3728c988dc91a32cd817f065b72a1f5e046e69546b849)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:41:35Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:28:52Z):
Reading of def:Dissertation.Aposteriori.benchCoeffs.

Paper notion: the coefficients of the monotone linear benchmark of §8.1.1
(B:subsec:benchmark-protocol, body.tex ~l.1172), used by Assumption C.1's sentence "Every
benchmark coefficient is globally Lipschitz in its measure argument", Remark F.(joint
admissibility), the benchmark propositions (B:prop:benchreg, B:rem:exact-effectivity), etc.:
  b(t,theta,mu)    = abar * G^+G * E X  - beta1 G^T y            in R^n
  sigma(t,theta,mu)= sigma0 - beta1 G^T z                         in R^{n x d}
  h(t,theta,mu)(e) = h0 - beta1 G^T u(e)                          in L2(nu;R^n)
  f(t,theta,mu)    = beta2 G x + cbar G E X                        in R^m
  g(x,rho)         = G x + Gbar G E_rho                            in R^m
with theta = (x,y,z,u) in H = R^n x R^m x R^{m x d} x L2(nu;R^m); "E X" is the mean of the
X-marginal of the full-tuple law mu (state-law specialisation: the mean field enters only
through the state mean), E_rho the mean of rho in P2(R^n); G in R^{m x n}, G^+ the
Moore-Penrose pseudoinverse (G^+G the orthogonal projector onto (ker G)^perp); scalars
abar, cbar, Gbar; beta1, beta2 >= 0; sigma0 in R^{n x d}; h0 in R^n constant in the mark
("single jump mark", nu(E)=1 in the reported settings; the continuous-mark variants use
h0 chi(e)). Coefficients are time-independent and deterministic.

What a faithful Lean definition must be:
- exactly these five maps (signs: minus beta1 G^T in b,sigma,h; plus beta2 G x and plus
  cbar G E X in f; g = G x + Gbar G mean), with G^+G the true orthogonal projector onto
  (ker G)^perp in Euclidean geometry (not some other idempotent), G^T the Euclidean adjoint;
- the mean taken of the X-marginal of mu (integral of the x-coordinate), for mu in P2 the
  integral is genuine; junk values only off P2;
- h as an L2(nu;R^n)-valued map: h0 - beta1 G^T u, where the constant h0 must be a genuine
  element of L2(nu;R^n) (requires nu finite, or h0 given as an L2 element / profile);
  if the Lean coerces a constant function into Lp, check what happens when nu(E)=infinity
  (junk 0 would silently change h);
- no time dependence; parameters free (any G, abar, cbar, Gbar, beta's, sigma0, h0) is a
  harmless generalisation provided the reported parameter values are instances.
- Vectors in Euclidean geometry (EuclideanSpace / Frobenius), so Lipschitz/monotonicity
  statements refer to the paper's norms.
Comparison (verdict recorded 2026-10-19T03:32:58Z):
Comparison for def:Dissertation.Aposteriori.benchCoeffs
(Dissertation/Aposteriori/Benchmark.lean:159-169).

Lean: Coeffs ν n m d with
  b _ θ μ = abar • kerPerpProj G (tupleMean μ).1 - β₁ • (GX G)† θ.2.1
  σ _ θ _ = σ₀ - β₁ • (GZ G)† θ.2.2.1
  h _ θ _ = h₀ - β₁ • (GU G ν)† θ.2.2.2
  f _ θ μ = β₂ • GX G θ.1 + cbar • GX G (tupleMean μ).1
  g x ρ   = GX G x + Gbar • GX G (barycentre ρ)
GX G = toEuclideanLin G (x ↦ Gx, Euclidean), adjoint_GX proves (GX G)† = GX Gᵀ;
GZ G = toEuclideanLin (G ⊗ I_d) on EuclideanSpace (Fin n × Fin d) (Frobenius), so GZ G σ = Gσ
and (GZ G)† = GZ Gᵀ (z ↦ Gᵀz); GU G ν = (GX G).compLpL (mark-wise G on L²(ν;ℝⁿ)), adjoint
mark-wise Gᵀ (adjoint_GU, coeFn_adjoint_GU). kerPerpProj G = orthogonal projection onto
(ker G)ᗮ in EuclideanSpace (see that unit). tupleMean μ = ∫ θ dμ.law on TupleH, so its first
component is the X-marginal mean m_X(μ); barycentre ρ = ∫ x dρ.

Against my reading:
- b = abar G⁺G E X - beta1 Gᵀ y: matches (sign, projector, adjoint, x-mean).
- sigma = sigma0 - beta1 Gᵀ z: matches; z in R^{m x d} represented as
  EuclideanSpace ℝ (Fin m × Fin d) (Frobenius norm), Gᵀz the matrix product.
- h = h0 - beta1 Gᵀ u(e): matches; h0 is taken directly as an element of L²(ν;ℝⁿ), so no
  junk coercion of a constant into Lp arises (the pitfall in my reading is avoided); the
  single-mark constant h0 (ν(E) = 1) and the profile h0·χ(e) of the continuous-mark variants
  are both instances.
- f = beta2 G x + cbar G E X: matches.
- g(x,rho) = G x + Gbar G E_rho: matches.
- Time-independent: the time argument is ignored. Matches.
- Parameters G, abar, cbar, Gbar, beta1, beta2, sigma0, h0 free: harmless generality (the
  reported settings are instances; the paper's constraints, beta's >= 0, full rank G, are
  hypotheses of the statements using the coefficients).

Representation choices (harmless):
1. R^{n x d} and R^{m x d} as EuclideanSpace ℝ (Fin _ × Fin d): Frobenius norm and inner
   product, as the paper's |.|_F.
2. h0 as a general L²(ν;ℝⁿ) element rather than a constant vector: covers the printed
   constant (finite ν) and the profile variants; avoids junk.
3. The law argument is a P2 law on TupleH (full-tuple law); the benchmark reads only its
   X-marginal mean through the Bochner mean of the identity. For laws in P2 on the paper's
   separable H (countably generated E, sigma-finite ν) this is the genuine mean. Off that
   setting (non-separable L²(ν)) the Bochner mean could be junk; outside the paper's
   standing setting.
4. TupleH carries the max-of-channels norm rather than the Hilbert l2 product norm; the mean
   and the coefficient values do not depend on that choice (it affects W2-based statements,
   not this definition).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — Representation choices: (1) matrix channels as EuclideanSpace ℝ (Fin _ × Fin d), which is the
Frobenius structure of the paper; (2) the jump floor h0 is a general element of L²(ν;ℝⁿ)
(printed constant single-mark h0 and the profile h0·χ are instances; no junk coercion);
(3) the law enters as a P2 law on the full tuple space, of which only the X-marginal mean
(Bochner mean) is read, the genuine mean on the paper's separable H; (4) the time argument
is ignored (time-independent coefficients, as printed). None changes the coefficient values
on the paper's setting.
Disagreements with the author's review (shown 2026-10-19T03:41:26Z): No disagreement on the substance (entry-by-entry match). Minor: the author's review records no
representation choices; I record them: h₀ is a general element of L²(ν;ℝⁿ) rather than the
printed constant single-mark h₀ (the printed case, ν(E) = 1, and the profile variants are
instances, and no junk coercion arises), and the law enters as a P₂ law on the full tuple space
of which only the X-marginal Bochner mean is read (genuine on the paper's separable H). Hence
"faithful with representation choices" rather than plain faithful; no effect on meaning.
