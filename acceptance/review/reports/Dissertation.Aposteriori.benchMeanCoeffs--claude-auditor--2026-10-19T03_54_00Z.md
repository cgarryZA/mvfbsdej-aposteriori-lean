### B:conv:nodewise, B:ssec:nonlinear-mean: Dissertation.Aposteriori.benchMeanCoeffs
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash 46b5a38ffd8495fc29382f6182029842 (pl-fp-v1:ff5dfdbe59e71d43d2efff25b42f956f31bbdd1a67f4d8c5d0afe08eada6f2f5)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:54:00Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:39Z):
Reading of def:Dissertation.Aposteriori.benchMeanCoeffs
Paper notion: the base (lam = 0) coefficients of the nonlinear-mean scalar benchmark (§8.2.2),
which are the §8.1.1 linear benchmark at G = 1, n = m = d = 1, beta1 = beta2 = 1,
sigma0 = h0 = 0.5, abar = cbar = Gbar = 0.2, single mark of unit intensity:
  b(t, theta, mu) = 0.2 m(mu) - y,   sigma = 0.5 - z,   h(e) = 0.5 - u(e),
  f(t, theta, mu) = x + 0.2 m(mu),   g(x, rho) = x + 0.2 m(rho),
with theta = (x, y, z, u), m(mu) = the mean of the X-marginal of mu (for g, the mean of rho on R^n).
Time-independent, deterministic, Borel.
A faithful Lean definition: a coefficient record whose b, sigma, h, f, g are exactly these maps
(m computed as the integral of the first coordinate against the law, or against the X-marginal);
junk value of the mean for a non-integrable law is irrelevant on P2. If the record is generic in
dimension, it must reduce to these at the scalar instance. Mark space: a single mark, nu = unit
mass (h(e) for the one mark). If the Lean writes h = 0.5 - u as a function of the mark with
u evaluated at that mark, fine. Variants (e.g. parameters abar etc. left free) are acceptable only
if the instance used is 0.2.
Comparison (verdict recorded 2026-10-19T03:40:26Z):
Comparison: def:Dissertation.Aposteriori.benchMeanCoeffs (Aposteriori/BenchmarkMean.lean:61-67)

Lean: benchMeanCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀ φ := (benchCoeffs ν G ā c̄ Ḡ β₁ β₂ σ₀ h₀).addMeanDriver φ,
with benchCoeffs (Benchmark.lean:164): b = ā G⁺G m_X(μ) − β₁ Gᵀ y (G⁺G = kerPerpProj G, the
orthogonal projector onto (ker G)^⊥), σ = σ₀ − β₁ Gᵀ z (GZ G = G ⊗ I_d, adjoint Gᵀ ⊗ I_d, z as an
m×d array with Euclidean = Frobenius norm), h = h₀ − β₁ Gᵀ u (pointwise in the mark, in L²(ν)),
f = β₂ G x + c̄ G m_X(μ), g(x, ρ) = G x + Ḡ G 𝔟(ρ); m_X(μ) = (tupleMean μ).1 = X-component of
∫ θ μ(dθ); 𝔟(ρ) = ∫ x ρ(dx). addMeanDriver φ adds φ(m_X(μ)) to f only.

Against my reading: I expected the λ = 0 base of §8.2.2 at fixed constants. The Lean is the
parametric §8.1.1 linear benchmark (all of b, σ, h, f, g exactly as printed in body.tex 1172-1176)
plus a driver term φ in the state mean; the §8.2.2 objects arise as instances:
nonlinMeanCoeffs ν lam = benchMeanCoeffs ν 1 (1/5) (1/5) (1/5) 1 1 (σ₀ = 1/2) (h₀ = const 1/2)
(nonlinMeanDriver lam), and φ = 0 gives the base (§8.2.2 with lam = 0, equal to benchCoeffs up to
"+ 0"). With G = 1: b = 0.2 m − y, σ = 0.5 − z, h = 0.5 − u, f = x + 0.2 m + φ(m), g = x + 0.2 𝔟(ρ). ✓
Representation choices: (i) generality in dimensions, parameters and φ (the paper's instance is the
one used downstream); (ii) the jump coefficient as an element of L²(ν; ℝⁿ) with h₀ ∈ L²(ν)
(single mark: constant 1/2), matching the paper's h(t,θ,μ) ∈ L²(ν;ℝⁿ); (iii) coefficients take a
time argument they ignore (time-independent, as the paper says); (iv) the mean is the Bochner
integral of the identity on H against μ (junk 0 only for a non-integrable law, impossible on P₂
when L²(ν) is separable, i.e. the paper's countably generated σ-finite marks).
Verdict: faithful with representation choices.
Witness: —
Verdict: faithful with representation choices — (i) The definition is the parametric §8.1.1 linear benchmark plus a driver term φ(m_X(μ)); the
§8.2.2 coefficients are its instance G = 1, ā = c̄ = Ḡ = 1/5, β₁ = β₂ = 1, σ₀ = h₀ = 1/2,
φ = lam·tanh(·/0.5) (nonlinMeanCoeffs), and φ = 0 gives the base — harmless generality.
(ii) h is an L²(ν; ℝⁿ)-valued map with h₀ ∈ L²(ν), as in the paper's h ∈ L²(ν;ℝⁿ).
(iii) The coefficients carry an unused time argument (time-independent, as printed).
(iv) The state mean is the X-channel of the Bochner mean of μ on H, equal to E[X] for μ = Law(Θ)
(tupleMean_lawP2); the junk value for non-integrable laws cannot occur on P₂ in the paper's
setting (separable L²(ν)).
Disagreements with the author's review (shown 2026-10-19T03:53:52Z): none
