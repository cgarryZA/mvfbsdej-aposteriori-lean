### B:ssec:sine: Dissertation.PaperSpec.B.sec8_sine_monotonicity
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba10d7d59c7e1c2f8b1 (pl-fp-v1:23ec7b66be25e07a82b97e0abf620d8a6e7e9a4e795a24e73ba68f37ebaa0850)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:53:45Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
# Reading: spec:Dissertation.PaperSpec.B.sec8_sine_monotonicity
Clause: "§8.1.3: the positive terminal slope gives alpha = a - eps k, beta1 = 0."
Paper (body.tex:1316-1336): sine-terminal benchmark, scalar n = m = d = 1 (G = 1 implicitly: the
square case, m = n), single jump mark (protocol of Table 1: nu(E) = 1, sigma0 = h0 = 0.5, T = 1):
  X_{i+1} = X_i + sigma0 dW_i + h0 dNtilde_i   (b = 0, sigma = sigma0, h = h0, constant, decoupled),
  f(x) = beta2 x,   g(x) = a x + eps sin(k x)  (law-free).
"Since g'(x) = a + eps k cos(kx) >= a - eps k = 0.4 > 0, the terminal monotonicity condition holds
with alpha = 0.4. We take beta1 = 0 and beta2 = 0.5, so the benchmark lies in the square-case
beta1 = 0 branch of Assumption 2.5."
A faithful statement must contain:
 Setting: scalar sine coefficients as above (b=0, sigma=sigma0, h=h0, f=beta2 x, g = a x + eps sin kx),
 over the standing basis (or any filtered probability space: broader and fine).
 Hypotheses: a - eps k > 0 ("positive terminal slope"), and the sign condition eps k >= 0 implicit
 in "g' >= a - eps k" (e.g. eps >= 0, k >= 0; the printed bound a + eps k cos(kx) >= a - eps k needs
 eps k >= 0, otherwise the minimum of g' is a - |eps k|); beta2 > 0 (0.5 in the paper; needed for
 beta1 + beta2 > 0). A statement for arbitrary a, eps, k with a - |eps k| > 0, or at the paper's
 numbers alpha = 0.4, beta2 = 0.5, is acceptable if it contains the printed instance.
 Conclusion: Assumption 2.5 holds with alpha = a - eps k, beta1 = 0, beta2 (= the generator
 slope):
  (terminal) for all X_T, X'_T in L^2(F_T): E[(g(X_T) - g(X'_T)) (X_T - X'_T)] >= (a - eps k) E|X_T - X'_T|^2
  (interior) for a.e. (or every) t and all diagonal pairs: E[<db,dY> + <dsigma,dZ> + <-df,dX>
    + int <dh, dU> nu] <= -0 * E[...] - beta2 E|dX|^2  (here an equality: -beta2 E|dX|^2);
  (constants) alpha, beta1, beta2 >= 0, alpha + beta1 > 0, beta1 + beta2 > 0 (m = n: no extras).
 The clause names only alpha = a - eps k and beta1 = 0; a statement that gives the full
 Assumption 2.5 with these and beta2 is the faithful one; a statement giving only the terminal
 inequality with alpha = a - eps k plus "beta1 = 0 is admissible" (interior with beta1 = 0) is also
 the clause. Missing the terminal inequality, or using alpha different from a - eps k, would be
 mismatched/narrower.
 Witness: a, eps, k with a - eps k = 0.4 > 0, eps, k > 0 (e.g. a = 0.5, eps = 0.1, k = 1), beta2 = 0.5.
Paper claims this at the revision: yes (body.tex:1329-1335).
Comparison (verdict recorded 2026-10-19T03:49:49Z):
# Comparison: spec:Dissertation.PaperSpec.B.sec8_sine_monotonicity (Sec8Sine.lean:29-39)
Lean: ∀ Ω ℱ P (any filtered probability space), (E, ν) σ-finite countably generated, T β₂ a ε k,
σ₀ ∈ ℝ^{1×1}, h₀ ∈ L²(ν;ℝ), 0 ≤ ε → 0 ≤ k → 0 < a − εk → 0 < β₂ →
(∀ x, a − εk ≤ a + εk cos(kx)) ∧ Assumption25 ℱ P T 1 (a − εk) 0 β₂ (sineCoeffs ν β₂ a ε k σ₀ h₀).
Item by item vs. my reading:
- Coefficients: sineCoeffs (BenchmarkSine.lean:38): b = 0, σ = σ₀, h = h₀, f = β₂ x,
  g(x, ρ) = a x + ε sin(k x), law- and time-free, n = m = d = 1, G = 1. Matches §8.1.3 (with general
  floors σ₀, h₀; the printed single-mark constant h₀ is an instance).
- Hypotheses: positive terminal slope 0 < a − εk ✓; the sign condition I identified (εk ≥ 0) is
  imposed as ε ≥ 0, k ≥ 0 — no loss, since ε sin(kx) = (−ε) sin(−kx), so ε, k < 0 is the same g as
  −ε, −k > 0 with the same a − εk; β₂ > 0 ✓ (needed for β₁ + β₂ > 0).
- Conclusion: the printed slope bound g' = a + εk cos(kx) ≥ a − εk (first conjunct) and
  Assumption 2.5 with α = a − εk, β₁ = 0, β₂: terminal E⟨δg, δX⟩ ≥ (a − εk) E|δX|² for all
  ℱ_T-measurable L² pairs (with integrability), interior (2.7) for a.e. t ∈ [0,T] along diagonal
  pairs with β₁ = 0, and Constants 1 1 (a−εk) 0 β₂ (α > 0, β₁ = 0, β₂ > 0: the square-case β₁ = 0
  branch). Matches; the full Assumption 2.5 is the faithful form named in my reading.
- Constants explicit; the paper's numbers α = 0.4, β₂ = 0.5 are an instance.
- Setting broader than printed: any filtered probability space, any σ-finite countably generated
  ν, any σ₀, h₀ and any T (the protocol has T = 1, σ₀ = h₀ = 0.5, single mark ν(E) = 1); these
  do not enter the monotonicity.
- Witness sec8_sine_monotonicity_hypotheses: a = 1, ε = 3/10, k = 2, β₂ = 1/2 (α = 2/5 = 0.4, the
  printed value) — an intended instance.
- Paper claims it at the revision: yes (body.tex:1329-1335).
Verdict: broader (in the inessential setting parameters), containing the printed claim.
Witness: —
Verdict: broader — The proposition quantifies over every filtered probability space, every σ-finite countably
generated mark space (E, ν), every horizon T and every diffusion/jump floor σ₀ ∈ ℝ^{1×1},
h₀ ∈ L²(ν;ℝ), and over all a, ε, k ≥ 0 with a − εk > 0 and β₂ > 0. The printed claim of §8.1.3 is
the instance: the standing Brownian–Poisson basis, a single mark with ν(E) = 1, T = 1,
σ₀ = h₀ = 0.5 (protocol of Table 1; h₀ the constant class), β₂ = 0.5 and the experiment's
a, ε, k with a − εk = 0.4 (the witness uses a = 1, ε = 0.3, k = 2): then g' ≥ a − εk and
Assumption 2.5 holds with α = a − εk = 0.4, β₁ = 0, β₂ = 0.5. The sign hypotheses ε, k ≥ 0 lose no
case, since ε sin(kx) = (−ε) sin(−kx).
Disagreements with the author's review (shown 2026-10-19T03:53:37Z): Agreement on the content. Two remarks: (1) classification — the proposition is stated for every
filtered probability space, horizon, σ-finite countably generated ν and floors σ₀, h₀ ∈ L²(ν), of
which the printed benchmark (standing basis, single mark ν(E) = 1, T = 1, σ₀ = h₀ = 0.5) is an
instance; the author's correspondence says "on every filtered probability space and horizon" yet
calls it "faithful"; I recorded "broader" with that instantiation. (2) The author justifies ε, k ≥ 0
only by "covers the experiments' values"; the stronger reason is that no case of the printed claim
is lost: εk ≥ 0 is needed for the printed bound, and ε, k < 0 gives the same g as −ε, −k > 0
because ε sin(kx) = (−ε) sin(−kx).
