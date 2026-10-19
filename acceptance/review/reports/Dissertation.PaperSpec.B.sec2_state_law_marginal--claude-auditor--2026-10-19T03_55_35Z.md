### B:subsec:fulllaw, B:subsec:benchmark-protocol: Dissertation.PaperSpec.B.sec2_state_law_marginal
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash ed839d34f480cba179d129a6f9548279 (pl-fp-v1:d74623df6af6b1ff6e9a49741ccc3d10f5abd7e50c48ea6d1620c55221676d64)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:55:35Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:40Z):
Reading of spec:Dissertation.PaperSpec.B.sec2_state_law_marginal
Clause: "§2: the X marginal is nonexpansive, takes tuple laws to state laws, and preserves origins."
Paper (body.tex 189-191): "The state-law case is recovered by restricting the interior law
argument to Law(X_s); every result below then holds with the Wasserstein terms defined on
P2(R^n)." Also §8.1.1: the benchmark is the state-law specialisation. The device is the X-marginal
map pi_X : P2(H) -> P2(R^n), mu |-> (theta |-> x)_# mu, so a state-law coefficient
psi_SL(t, theta, rho) becomes the full-tuple coefficient psi(t, theta, mu) = psi_SL(t, theta, pi_X mu).

A faithful formal statement must contain three facts about pi_X (H = R^n x R^m x R^{m x d} x
L2(nu;R^m) with its Hilbert norm):
(1) Nonexpansive: W2(pi_X mu, pi_X mu') <= W2(mu, mu') for all mu, mu' in P2(H) (and pi_X maps P2(H)
    into P2(R^n)). This is what lets state-law Lipschitz/monotonicity constants carry over.
(2) Tuple laws to state laws: for every random tuple Theta = (X, Y, Z, U) (measurable, square-
    integrable), pi_X(Law(Theta)) = Law(X).
(3) Origins: pi_X(delta_0) = delta_0 (Dirac at the origin of H maps to Dirac at 0 in R^n), so the
    origin values in Assumption 2.2 / the growth weight W2(mu, delta_0) correspond
    (W2(pi_X mu, delta_0) <= W2(mu, delta_0) follows from (1)+(3)).
- W2 must be the genuine 2-Wasserstein distance on each space (with the Hilbert norm on H); laws
  are probability measures with finite second moment. Junk values of W2 for non-P2 measures are
  irrelevant if the statement is restricted to P2.
Comparison (verdict recorded 2026-10-19T03:44:46Z):
Comparison: spec:Dissertation.PaperSpec.B.sec2_state_law_marginal (PaperSpec/B/Sec2StateLaw.lean:31-39)

Lean: for every probability space, σ-finite countably generated marks, dimensions:
(1) ∀ μ μ' ∈ P₂(H), w2P (margX μ) (margX μ') ≤ w2H μ μ' — W₂ on P₂(ℝⁿ) (Euclidean) against the
    paper's Hilbert-norm W₂ on P₂(H) (w2H = W₂ of the pushforwards by toL2). ✓ (nonexpansive; margX
    lands in P2 by construction: μ.map projXH with the norm bound.)
(2) ∀ Θ : Ω → H with Θ ∈ L², margX (Law Θ) = Law (Θ.1) = Law X. ✓ (tuple laws to state laws)
(3) margX δ₀ = δ₀. ✓ (origins)
margX μ = image of μ under the continuous linear projection θ ↦ x (StateLaw.lean:85). W₂ is the
genuine coupling infimum (Law/Wasserstein.lean; the toReal junk only for infinite cost, impossible
on P₂). Setting = §2.1 marks.
Witness: the hypotheses are only the setting (and Θ ∈ L² inside a universally quantified clause).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:55:31Z): none
