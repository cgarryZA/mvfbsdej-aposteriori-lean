### B:subsec:fulllaw: Dissertation.Aposteriori.ofStateLaw
Pins: manuscript B None; project aef1fdb507dda6128e39160558876b7ed3c857b6; hash f04dbd3e135f1d55f88f088bfe58f873 (pl-fp-v1:7c7cb5b6a244b2d1803feae0febdad02b5984fa354254109b4417fda5a2fdbfa)
Reviewer: claude-auditor (model, claude, self-declared); 2026-10-19T03:56:30Z; same model family as the author: yes
Phase 1 specification (locked 2026-10-19T03:37:41Z):
Reading of def:Dissertation.Aposteriori.ofStateLaw
Paper notion (§2.3): "the state-law case is recovered by restricting the interior law argument to
Law(X_s)". Given state-law coefficients psi_SL(t, theta, rho), rho in P2(R^n), the corresponding
full-tuple coefficients are psi(t, theta, mu) := psi_SL(t, theta, pi_X mu) with pi_X mu the
X-marginal (pushforward by theta |-> x), for psi in {b, sigma, h, f}; g already takes a state law
and is unchanged. Evaluated along a tuple Theta with Law(Theta), this gives psi_SL(t, Theta,
Law(X)).
A faithful Lean definition: the coefficient record with b, sigma, h, f obtained by precomposing
the law argument with the X-marginal map (Measure.map of the first projection), g unchanged (or g
precomposed trivially). Junk: Measure.map of a non-measurable function is 0 — the projection is
measurable, so fine. Any additional data (measurability) must be carried consistently.
Comparison (verdict recorded 2026-10-19T03:46:22Z):
Comparison: def:Dissertation.Aposteriori.ofStateLaw (Aposteriori/StateLaw.lean:139-153)

Lean: ofStateLaw b̃ σ̃ h̃ f̃ g : Coeffs with ψ(t, θ, μ) = ψ̃(t, θ, margX μ) for ψ ∈ {b, σ, h, f} and
terminal function g unchanged; margX μ = image of μ under θ ↦ x (in P₂(ℝⁿ)).
Against my reading: exactly "restrict the interior law argument to Law(X)": on the diagonal
μ = Law(Θ), margX μ = Law(X) (sec2_state_law_marginal, part 2). g untouched. Measurable projection,
so no Measure.map junk. The [SigmaFinite ν] [CountablyGenerated E] instance arguments are the
paper's mark setting (needed for the measurable structure on H).
Verdict: faithful.
Witness: —
Verdict: faithful
Disagreements with the author's review (shown 2026-10-19T03:56:24Z): none
