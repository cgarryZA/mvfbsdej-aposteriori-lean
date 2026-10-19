### B:rem:direct-benchmark-mono, B:subsec:benchmark-protocol, B:tab:certcard: Dissertation.PaperSpec.B.tab_certcard_scalar
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba18f4616cfe6004efc (pl-fp-v1:aab439acceec230cd28462478f7dbe6141f8ef6afd1025016493d469038e7fea)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:52:54Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: spec:Dissertation.PaperSpec.B.tab_certcard_scalar
Clause: "the scalar rows: each setting beta in {1, 2, 0.3} with couplings 0.2 satisfies Assumption
2.5 with alpha = 1 and the dissipation floor beta + (1 - sqrt 2)/10 of Remarks D.2 and D.4".
Sources: Table 10 (appendices.tex:1039-1056), Remark D.2 (direct-benchmark-mono, 1102-1127),
Remark D.4 (joint-admiss, 1158-1205), §8.1.1 (body.tex:1170-1196).

Instance (scalar rows of Table 10): n=m=d=1, G=1 (c_G=1, G^+G=1), T=1, sigma0=h0=0.5, nu(E)=1
(single mark), beta1=beta2=beta with beta in {1, 2, 0.3}, abar=cbar=Gbar=0.2. Coefficients
  b = abar E X - beta Y,  sigma = sigma0 - beta Z,  h(e) = h0 - beta U(e),
  f = beta X + cbar E X,  g(x,rho) = x + Gbar m(rho),
with the mean field through the X-mean of the law argument (E X = m_X(mu) on diagonal inputs).
Dissipation matrix [[beta + cbar, -abar sqrt(c_G)/2], [-abar sqrt(c_G)/2, beta]] =
[[beta+0.2, -0.1], [-0.1, beta]]; eigenvalues beta + 0.1 +- 0.1 sqrt 2, so
lambda_min = beta + (1 - sqrt 2)/10 (0.9586, 1.9586, 0.2586; printed two-decimal floors 0.95,
1.95, 0.25). Remark D.4: hat beta_i = min{beta_i, lambda_min} = lambda_min.

A faithful statement must contain, for EACH beta in {1, 2, 0.3} (all three, not one):
 the benchmark coefficients above satisfy Assumption 2.5 with constants
   alpha = 1, beta1 = beta2 = beta + (1 - sqrt 2)/10, i.e.
 (terminal) for all X_T, X'_T in L^2(Omega, F_T; R) with induced laws:
      E <dg_T, G dX_T> >= 1 * E |G dX_T|^2;
 (interior) for dt-a.e. t in [0,T] (every t is stronger and fine) and all diagonal pairs
   (Theta, Law Theta), (Theta', Law Theta') with Theta, Theta' in L^2(Omega, F_t; H):
      E[<db, G^T dY> + <dsigma, G^T dZ>_F + <-df, G dX> + int <dh(e), G^T dU(e)> nu(de)]
        <= -lambda_min E[|G^T dY|^2 + |G^T dZ|^2 + ||G^T dU||^2] - lambda_min E|G dX|^2;
 (constants) alpha, beta1, beta2 >= 0, alpha+beta1 > 0, beta1+beta2 > 0 (m = n: no rank extras).
Setting: the standing filtered space carrying W and N (or any filtered probability space -
broader and fine, since the inequality is a property of the coefficients over all diagonal
inputs); F_t-measurability of the inputs; laws being the inputs' own laws (diagonal). The
interior inequality is in expectation (not pointwise: with mean-field terms it is false
pointwise). sigma0, h0, T, nu(E) do not enter the monotonicity; a statement that is parametric
in them (or in nu) is broader and contains the printed rows by instantiation.
Constants: all explicit; no existential. No hidden hypotheses beyond the setting.
The rank row (m<n, m=n, m>n) is not part of this clause.
Paper claims this at the revision: yes, the floors are stated via Remark D.2 (computed
eigenvalue floors) and the hat-betas via Remark D.4; the exact value beta + (1-sqrt 2)/10 is the
lambda_min of D.2's matrix, of which the printed 0.95/1.95/0.25 are lower bounds. A statement
using the exact lambda_min is the (slightly stronger) claim the remarks justify.
Comparison (verdict recorded 2026-10-19T03:41:20Z):
# Comparison: spec:Dissertation.PaperSpec.B.tab_certcard_scalar (AppDCertificates.lean:31-44)
Lean: ∀ Ω, ℱ (any ℝ-indexed filtration), P probability, mark space (E, ν) σ-finite and countably
generated, T β, σ₀ ∈ ℝ^{1×1}, h₀ ∈ L²(ν;ℝ), 0 < T → (β = 1 ∨ β = 2 ∨ β = 3/10) →
let lam := β + (1 − √2)/10;  0 < lam ∧ benchLambdaMin 1 (1/5) (1/5) β β = lam ∧
Assumption25 ℱ P T 1 1 lam lam (benchCoeffs ν 1 (1/5) (1/5) (1/5) β β σ₀ h₀).
Item by item vs. my reading:
- Instance: benchCoeffs with G = 1 (n = m = d = 1), ā = c̄ = Ḡ = 1/5, β₁ = β₂ = β: b = ā m_X(μ) − β y,
  σ = σ₀ − β z, h = h₀ − β u, f = β x + c̄ m_X(μ), g = x + Ḡ 𝔟(ρ) (Benchmark.lean:164; kerPerpProj 1 =
  id). Matches the scalar rows. All three β (disjunction hypothesis, universally quantified): yes.
- Assumption25 (Spec/Assumptions.lean): terminal: ∀ X_T, X'_T strongly ℱ_T-measurable and L²:
  pairing integrable ∧ E⟨δg, GδX⟩ ≥ α E|GδX|² with α = 1 — matches; interior: for a.e. t ∈ [0,T]
  Mono27At: ∀ diagonal pairs (Θ strongly ℱ_t-measurable, L², μ = lawP2 P Θ, its own law) the
  pairing27 is integrable and its expectation ≤ −lam E[|GᵀδY|² + |GᵀδZ|² + ‖GᵀδU‖²] − lam E|GδX|²
  — matches (expectation form, diagonal, a.e. t); constants: Constants 1 1 1 lam lam (nonneg,
  α+β₁>0, β₁+β₂>0, rank clauses vacuous for n = m) — matches. The integrability conjuncts are part
  of the conclusion (they make it stronger; the paper's expectations presuppose them).
- Floor: lam = β + (1 − √2)/10 = λ_min of [[β+0.2, −0.1],[−0.1, β]] (lambdaMin2 with
  q = −ā√c_G/2, c_G = sMin(1)⁻² = 1): the second conjunct ties lam to D.2's matrix, the first states
  positivity. Used as both β̂₁ and β̂₂ as in Remark D.4 (min{β, λ_min} = λ_min). Matches.
- Mean field: m_X(μ) = X-channel of the Bochner mean of μ; for μ = lawP2 P Θ with Θ ∈ L² this is
  E X (separable H since ν σ-finite, countably generated). Matches "E X".
- Setting is broader than the table: the table fixes T = 1, σ₀ = h₀ = 0.5, ν(E) = 1 (single mark) on
  the standing basis; the Lean quantifies over every T > 0, σ₀, h₀ ∈ L²(ν), σ-finite countably
  generated ν, and every filtered probability space. These parameters do not enter Assumption 2.5,
  and the printed rows are the instance below.
- Witness tab_certcard_scalar_hypotheses: 0 < 1 ∧ (1 = 1 ∨ …): T = 1, β = 1 — an intended instance.
- The paper claims it: Table 10 "Assumption 2.5: yes" read with D.2's floors and D.4's constants;
  the exact λ_min (whose two-decimal floors 0.95/1.95/0.25 are printed) is what D.2/D.4 give.
Verdict: broader (in the inessential table parameters), containing the printed rows exactly.
Witness: —
Verdict: broader — The proposition quantifies over every filtered probability space (Ω, ℱ, P), every σ-finite countably
generated mark space (E, ν), every horizon T > 0 and every diffusion/jump floor σ₀ ∈ ℝ^{1×1},
h₀ ∈ L²(ν;ℝ). The printed scalar rows of Table 10 are the instance: (Ω, ℱ, P) the standing
Brownian–Poisson basis, E a single mark with ν = Dirac mass of total mass ν(E) = 1, T = 1,
σ₀ = 0.5 (as the 1×1 vector), h₀ = the constant class 0.5 in L²(ν;ℝ), and β ∈ {1, 2, 0.3}
with ā = c̄ = Ḡ = 0.2; the conclusion is then Assumption 2.5 with α = 1 and
β₁ = β₂ = β + (1 − √2)/10, the λ_min of Remark D.2's matrix, which is positive.
Disagreements with the author's review (shown 2026-10-19T03:52:46Z): Agreement on the content (instance, exact floor λ_min = β + (1 − √2)/10 used as β̂₁ = β̂₂ per
Remark D.4, α = 1, the printed 0.95/1.95/0.25 being two-decimal lower bounds). One disagreement
of classification: the author's verdict is "faithful", but the proposition is universally
quantified over parameters the table fixes — every horizon T > 0 (table: T = 1), every diffusion
and jump floor σ₀ ∈ ℝ^{1×1}, h₀ ∈ L²(ν;ℝ) (table: σ₀ = h₀ = 0.5), every σ-finite countably
generated mark space (table: one mark, ν(E) = 1) and every filtered probability space. These do not
enter Assumption 2.5, and the printed rows are the instance (standing basis, single mark of mass
1, T = 1, σ₀ = h₀ = 0.5); I recorded "broader" with that instantiation. The review should state it.
